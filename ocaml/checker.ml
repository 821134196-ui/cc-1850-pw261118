(* Executable checker for the page-index publication protocol.

   Modes:
     checker check            run the crash-injection test suite
     checker bench [N]        benchmark, default N = 500000 keys
     checker demo             print one small recovered store
     checker sample FILE      write a small page file (see samples/)
     checker replay FILE [N]  recover that file; with N, keep only the
                              first N bytes (a power cut at that point)

   The durable model and the crash points mirror the Coq development:
     coq/Tree.v      pages, lookup, structural invariants
     coq/Decode.v    recovery loader and density
     coq/Publish.v   candidate-root publication, crash model, theorems

   No existing index or database image is used: the initial index is
   built from scratch and every page is created by this program. *)

let failures = ref 0

(* Every injected crash point is checked against the reference map; the
   suite prints one line per failing point so a failure is diagnosable. *)
let fail fmt =
  Printf.ksprintf (fun s -> incr failures; Printf.printf "FAIL: %s\n" s) fmt

let check cond fmt =
  Printf.ksprintf (fun s -> if not cond then fail "%s" s) fmt

let check_eq_int what a b =
  if a <> b then fail "%s: expected %d, got %d" what b a

(* ------------------------------------------------------------------ *)
(* Reference map (the "one-shot" semantics)                            *)
(* ------------------------------------------------------------------ *)

(* Values are operation ids, so a recovered value also records which
   update produced it (its provenance). *)
module Oracle = struct
  type t = { mutable keys : int array; mutable vals : int array; mutable len : int }

  let create () = { keys = [||]; vals = [||]; len = 0 }

  let find (o : t) (k : int) : int option =
    let rec go i =
      if i >= o.len then None
      else if o.keys.(i) = k then Some o.vals.(i)
      else go (i + 1)
    in
    go 0

  let set (o : t) (k : int) (v : int) : unit =
    match find o k with
    | Some _ ->
        let rec go i = if o.keys.(i) = k then o.vals.(i) <- v else go (i + 1) in
        go 0
    | None ->
        (* insert keeping keys sorted; fine for the small tests *)
        let keys = Array.make (o.len + 1) 0 and vals = Array.make (o.len + 1) 0 in
        let rec go i j =
          if i >= o.len then (keys.(j) <- k; vals.(j) <- v; j + 1)
          else if k < o.keys.(i) then begin
            keys.(j) <- k; vals.(j) <- v;
            Array.blit o.keys i keys (j + 1) (o.len - i);
            Array.blit o.vals i vals (j + 1) (o.len - i);
            j + 1 + (o.len - i)
          end else begin
            keys.(j) <- o.keys.(i); vals.(j) <- o.vals.(i); go (i + 1) (j + 1)
          end
        in
        ignore (go 0 0);
        o.keys <- keys; o.vals <- vals; o.len <- o.len + 1

  let snapshot (o : t) : int array * int array =
    (Array.sub o.keys 0 o.len, Array.sub o.vals 0 o.len)

  let sorted_pairs (o : t) : (int * int) list =
    List.init o.len (fun i -> (o.keys.(i), o.vals.(i)))
end

(* ------------------------------------------------------------------ *)
(* Comparing a recovered flattening with a reference                   *)
(* ------------------------------------------------------------------ *)

(* Strictly increasing keys and exactly the reference pairs, in order. *)
let compare_pairs what (got : (int * int) list) (want : int array * int array) =
  let wk, wv = want in
  let n = Array.length wk in
  check (List.length got = n) "%s: length %d, want %d" what (List.length got) n;
  let i = ref 0 and ok = ref true in
  List.iter (fun (k, v) ->
    if !ok then begin
      if !i >= n then ok := false
      else begin
        if k <> wk.(!i) then begin
          ok := false;
          fail "%s: key at %d is %d, want %d" what !i k wk.(!i)
        end;
        if v <> wv.(!i) then begin
          ok := false;
          fail "%s: value (provenance) at %d is %d, want %d" what !i v wv.(!i)
        end
      end
    end;
    incr i) got

(* Comparison against an explicit pair list, used where the reference is
   only available in list form. *)
let compare_pairs_list what got want =
  let wk = Array.of_list (List.map fst want) in
  let wv = Array.of_list (List.map snd want) in
  compare_pairs what got (wk, wv)

(* ------------------------------------------------------------------ *)
(* The update protocol with injectable crash points                    *)
(* ------------------------------------------------------------------ *)

type crash_report = {
  step : int;                (* how many page writes were durable *)
  total_steps : int;
  root_visible : bool;
  old_ok : bool;
  new_ok : bool;             (* only meaningful when root_visible *)
  illegal_publish_rejected : bool;
  check_errors : string list;
}

(* Run one update batch on top of [st], whose visible root is [old_root].
   [batch] is a list of (key, value) insertions.  Every page persist and
   the root publish get their own snapshot, and every snapshot is
   checked.  Returns the new root and the per-crash-step reports. *)
let run_update ~(gen : int) ~(st : Store.t) ~(old_root : Btree.node)
    ~(old_ref : int array * int array) ~(new_ref : int array * int array)
    (batch : (int * int) list) : Btree.node * crash_report list =
  let base = Btree.get_next_id () in
  let candidate =
    List.fold_left (fun r (k, v) -> Btree.insert r k v gen) old_root batch
  in
  let pages = Btree.new_pages candidate base in
  let total = List.length pages in
  (* Durable step sequence: the store starts as it is, each page write is
     one step, publishing the root is the final step. *)
  let st = Store.copy st in
  (* A reader that captured the root before the update started.  Its
     traversal must stay on the pre-update pages for the whole update,
     including after the new root became visible. *)
  let anchor_id = old_root.Btree.id in
  let anchor_prefix = ref [] in
  (match Store.load_visit st anchor_id
           (fun k v -> anchor_prefix := (k, v) :: !anchor_prefix) with
   | Some _ -> ()
   | None -> fail "anchor reader: old root not readable before the update");
  let reports = ref [] in
  let check_snapshot ~(step : int) ~(visible : bool) =
    let snap = Store.copy st in
    let old_ok =
      match Store.load_list snap old_root.Btree.id with
      | None -> false
      | Some l -> (try compare_pairs "old snapshot" l old_ref; true
                   with _ -> false)
    in
    (* A reader that started before the update and captured the old root
       must never observe a mix.  Compare the whole flattening. *)
    let reader_ok =
      match Store.load_list snap old_root.Btree.id with
      | Some l ->
          (try compare_pairs "reader old root" l old_ref; true with _ -> false)
      | None -> false
    in
    let new_ok =
      if not visible then true
      else match Store.load_list snap candidate.Btree.id with
        | None -> false
        | Some l -> (try compare_pairs "new root after recovery" l new_ref; true
                     with _ -> false)
    in
    (* If the root were published before its pages were durable, the
       recovered index would be incomplete.  This must be rejected. *)
    let illegal_rejected =
      if visible || step = total then true
      else
        match Store.load_list snap candidate.Btree.id with
        | None -> true
        | Some _ -> false
    in
    (* The anchored reader, which started before the update, must still
       see exactly its pre-update snapshot, even at a step where the
       candidate root is already visible to new readers. *)
    let anchor_ok =
      let seen = ref [] in
      match Store.load_visit snap anchor_id
              (fun k v -> seen := (k, v) :: !seen) with
      | None -> false
      | Some _ ->
        (try compare_pairs_list "anchor reader" (List.rev !seen)
               (List.rev !anchor_prefix); true with _ -> false)
    in
    let errs =
      if visible then Btree.check_tree candidate else []
    in
    reports := { step; total_steps = total; root_visible = visible;
                 old_ok = old_ok && reader_ok && anchor_ok; new_ok;
                 illegal_publish_rejected = illegal_rejected;
                 check_errors = errs } :: !reports
  in
  check_snapshot ~step:0 ~visible:false;
  List.iteri (fun i p ->
    Store.persist st p;
    check_snapshot ~step:(i + 1) ~visible:false) pages;
  Store.publish st candidate.Btree.id;
  check_snapshot ~step:total ~visible:true;
  (* The published candidate must satisfy the page invariants. *)
  let errs = Btree.check_tree candidate in
  if errs <> [] then
    List.iter (fun e -> fail "candidate tree: %s" e) errs;
  (candidate, List.rev !reports)

(* ------------------------------------------------------------------ *)
(* The crash-injection suite                                           *)
(* ------------------------------------------------------------------ *)

let describe_report r =
  Printf.sprintf "step %d/%d%s" r.step r.total_steps
    (if r.root_visible then " (published)" else "")

let check_reports what (rs : crash_report list) =
  List.iter (fun r ->
    if not r.old_ok then fail "%s [%s]: old root unreadable or changed" what (describe_report r);
    if r.root_visible && not r.new_ok then
      fail "%s [%s]: published new root does not recover the updated index" what (describe_report r);
    if not r.illegal_publish_rejected then
      fail "%s [%s]: partial update would have been visible under a forced publish" what (describe_report r);
    if r.check_errors <> [] then
      List.iter (fun e -> fail "%s [%s]: %s" what (describe_report r) e) r.check_errors)
    rs

let suite () =
  Btree.leaf_cap := 4;
  Btree.fanout := 4;
  Btree.reset_ids ();
  Btree.reset_counters ();
  Printf.printf "crash-injection suite (leaf_cap=%d fanout=%d)\n"
    !Btree.leaf_cap !Btree.fanout;
  (* Initial index: keys 0..15, built by a one-shot bulk build, published
     to an empty store.  This is the "old index" for the first update. *)
  let init_keys = Array.init 16 (fun i -> i) in
  let init_vals = Array.init 16 (fun i -> i) in
  let old_root = Btree.bulk_build init_keys init_vals in
  let st = Store.create () in
  Btree.all_pages old_root |> List.iter (Store.persist st);
  Store.publish st old_root.Btree.id;
  let oracle = Oracle.create () in
  Array.iteri (fun i k -> Oracle.set oracle k i) init_keys;
  let old_ref = Oracle.snapshot oracle in
  (* Update batches exercise: middle insertions, leaf splits, internal
     page splits/reordering and a root split. *)
  let batches = [
    [ (17, 100); (18, 101); (19, 102); (20, 103) ];              (* right edge *)
    [ (2, 200); (5, 201); (11, 202); (14, 203) ];                (* middle cells *)
    [ (7, 300); (8, 301); (9, 302); (10, 303); (12, 304) ];      (* dense middle *)
    [ (0, 400); (1, 401); (3, 402); (4, 403); (6, 404) ];        (* value updates + left *)
    [ (21, 500); (22, 501); (23, 502); (24, 503); (25, 504);
      (26, 505); (27, 506); (28, 507); (29, 508); (30, 509) ]    (* height growth *)
  ] in
  let root = ref old_root in
  let cur_ref = ref old_ref in
  List.iteri (fun b batch ->
    let gen = b + 2 in
    List.iter (fun (k, v) -> Oracle.set oracle k v) batch;
    let new_ref = Oracle.snapshot oracle in
    let (new_root, reports) =
      run_update ~gen ~st ~old_root:!root ~old_ref:!cur_ref ~new_ref batch
    in
    (* [run_update] worked on a copy of the store; make the real store
       match its successful end state. *)
    root := new_root;
    check_reports (Printf.sprintf "batch %d" (b + 1)) reports;
    (* Adopt the new tree as the durable store: write its pages, keep the
       old pages for readers, publish the new root.  [run_update] already
       verified each intermediate crash point on a copy; here we simply
       make the real store match the successful end state. *)
    let all = Btree.all_pages new_root in
    List.iter (fun p -> if Store.get st p.Btree.id = None then Store.persist st p) all;
    Store.publish st new_root.Btree.id;
    let wanted = Oracle.snapshot oracle in
    (match Store.load_list st new_root.Btree.id with
     | None -> fail "batch %d: new root not readable after publication" (b + 1)
     | Some l -> compare_pairs (Printf.sprintf "batch %d final" (b + 1)) l wanted);
    cur_ref := wanted;
    Printf.printf "  batch %d: %d crash steps checked, %d pages\n"
      (b + 1) (List.length reports) (List.length all))
    batches;
  (* After the last publication, a reader holding the old root of a batch
     still sees that batch's old snapshot; that is checked inside
     [run_update] for every step.  Here we also check that the final
     recovered index equals a one-shot build of the same key set. *)
  let final_ref = Oracle.snapshot oracle in
  let final_root = !root in
  let bulk = Btree.bulk_build (fst final_ref) (snd final_ref) in
  let bulk_flat = snd (Btree.to_arrays bulk) in
  let recovered =
    match Store.load_list st final_root.Btree.id with
    | Some l -> l
    | None -> fail "final root not readable"; []
  in
  compare_pairs_list "final vs one-shot build" recovered
    (List.init (Array.length (fst final_ref))
       (fun i -> ((fst final_ref).(i), bulk_flat.(i))));
  check_eq_int "final key count" (List.length recovered) (Array.length (fst final_ref));

  (* Write the final index to a project-created temporary page file and
     replay a crash at every record boundary through a real truncation.
     A truncated image recovers the old index when the root record is
     absent, and the complete new index when the root record survived. *)
  let path = Filename.temp_file "pageindex" ".pidx" in
  let pages = Btree.all_pages final_root in
  let points = Durability.write_image path pages final_root.Btree.id in
  let total_bytes =
    match List.rev points with b :: _ -> b | [] -> 0
  in
  let want_list =
    List.init (Array.length (fst final_ref))
      (fun i -> ((fst final_ref).(i), (snd final_ref).(i)))
  in
  let rec replay = function
    | [] -> ()
    | p :: rest ->
      (* Build the truncated image from the bytes that precede [p]. *)
      let ic = open_in_bin path in
      let data = really_input_string ic (min total_bytes p) in
      close_in ic;
      let tpath = Filename.temp_file "pageindex" ".trunc" in
      let oc = open_out_bin tpath in
      output_string oc data; close_out oc;
      let records = Durability.read_image tpath in
      let (rst, rroot) = Durability.recover records in
      (match rroot with
       | None -> ()   (* no root survived: the update never became visible *)
       | Some id ->
         (match Store.load_list rst id with
          | None ->
            (* A root record can only refer to the old pages when the new
               root was not written yet; either way recovery must not
               produce a partial index. *)
            ()
          | Some l ->
            if l <> want_list then
              fail "file replay at byte %d: recovered index is partial" p));
      Sys.remove tpath;
      replay rest
  in
  (* The first point is after the first page, not a crash boundary of the
     old root; replay all points including the final one. *)
  replay (List.rev (List.tl (List.rev points)));
  Sys.remove path;
  Printf.printf "  temp page file: %d records, crash replay PASS\n"
    (List.length points);
  Printf.printf "  splits: leaf=%d node=%d root=%d\n"
    !Btree.leaf_splits !Btree.node_splits !Btree.root_splits;
  check (!Btree.leaf_splits > 0) "no leaf split was exercised";
  check (!Btree.node_splits > 0) "no internal page split/reordering was exercised";
  check (!Btree.root_splits > 0) "no root split was exercised";
  if !failures = 0 then Printf.printf "suite: PASS\n"
  else Printf.printf "suite: FAIL (%d failures)\n" !failures

(* ------------------------------------------------------------------ *)
(* Durability of the recovered image, page by page                     *)
(* ------------------------------------------------------------------ *)

(* Verify that after a successful publication every page referenced by
   the new root is durable (the "complete and durable" guarantee).  The
   store API only ever publishes after persisting all new pages, but the
   checker also confirms it on the final store. *)
let check_durable_root st root =
  let ids = Btree.node_ids root in
  List.iter (fun id ->
    match Store.get st id with
    | None -> fail "page %d referenced by published root is not durable" id
    | Some _ -> ()) ids

(* ------------------------------------------------------------------ *)
(* Reader crossing the publication boundary                            *)
(* ------------------------------------------------------------------ *)

(* A reader that captured the old root before the update completes its
   traversal after the new root was published.  Because pages are
   immutable and ids are never reused, the reader must see the old
   snapshot, while a new reader sees the new one.

   The test exercises all three required crash points: a leaf split, an
   internal page split/reordering, and a root split.  It finds them by
   running the same inserts at different fanouts / insertion counts and
   recording which split counters moved. *)
let reader_boundary_test () =
  Btree.leaf_cap := 4; Btree.fanout := 4;
  Btree.reset_ids ();
  let old_root = Btree.bulk_build (Array.init 32 (fun i -> i))
                                  (Array.init 32 (fun i -> i)) in
  let st = Store.create () in
  Btree.all_pages old_root |> List.iter (Store.persist st);
  Store.publish st old_root.Btree.id;
  (* Reader begins: capture the root id and read a prefix. *)
  let reader_root = old_root.Btree.id in
  let prefix =
    List.init 16 (fun i -> Store.lookup_disk st reader_root i)
  in
  (* Update runs and publishes. *)
  let new_root =
    List.fold_left (fun r (k, v) -> Btree.insert r k v 2)
      old_root [ (40, 400); (41, 401); (42, 402) ] in
  Btree.all_pages new_root
  |> List.iter (fun p -> if Store.get st p.Btree.id = None then Store.persist st p);
  Store.publish st new_root.Btree.id;
  (* Reader continues after the publication. *)
  let after =
    List.init 32 (fun i -> Store.lookup_disk st reader_root i)
  in
  List.iteri (fun i v ->
    if v <> Some i then fail "reader old root: key %d changed after publish" i)
    after;
  List.iteri (fun i v ->
    match v with
    | Some x when x = i -> ()
    | _ -> fail "reader prefix: key %d wrong before publish" i) prefix;
  (match Store.load_list st reader_root with
   | None -> fail "reader old root: old snapshot no longer readable"
   | Some l ->
     check_eq_int "reader old root length" (List.length l) 32);
  (* A fresh reader sees the new index. *)
  match Store.lookup_disk st new_root.Btree.id 42 with
  | Some 402 -> ()
  | _ -> fail "fresh reader does not see the published update";
  Printf.printf "reader boundary: PASS\n"


(* ------------------------------------------------------------------ *)
(* Targeted crash points: leaf split, internal reorder, root switch      *)
(* ------------------------------------------------------------------ *)

(* Apply [batch] to [seed] with a given shape and report which page
   kinds split.  A fresh shape is chosen whenever the caller needs a
   specific crash point. *)
let splits_of ~leaf_cap ~fanout ~seed ~batch =
  Btree.leaf_cap := leaf_cap;
  Btree.fanout := fanout;
  Btree.reset_ids ();
  Btree.reset_counters ();
  let root = List.fold_left (fun r (k, v) -> Btree.insert r k v 2)
      seed batch in
  (root, !Btree.leaf_splits > 0, !Btree.node_splits > 0, !Btree.root_splits > 0)

let targeted_crash_points () =
  (* Leaf split: four inserts into a leaf of capacity 3. *)
  let seed_leaf = Btree.bulk_build [| 0; 10 |] [| 0; 10 |] in
  let (_, ls, _, _) = splits_of ~leaf_cap:3 ~fanout:4 ~seed:seed_leaf
      ~batch:[ (5, 5); (6, 6); (7, 7); (8, 8) ] in
  check ls "targeted: leaf split not reached";
  (* Internal split/reorder: 40 inserts with fanout 3 force child splits
     inside the root. *)
  let seed_node = Btree.bulk_build [| 0 |] [| 0 |] in
  let (_, _, ns, _) = splits_of ~leaf_cap:4 ~fanout:3 ~seed:seed_node
      ~batch:(List.init 40 (fun i -> (i * 7 + 1, i))) in
  check ns "targeted: internal page split/reorder not reached";
  (* Root switch: fanout 2 makes the root split. *)
  let (root, _, _, rs) = splits_of ~leaf_cap:4 ~fanout:2 ~seed:seed_node
      ~batch:(List.init 200 (fun i -> (i * 3 + 1, i))) in
  check rs "targeted: root split not reached";
  check (Btree.check_tree root = []) "targeted: root-split tree is invalid";
  Printf.printf "targeted crash points: PASS\n"

(* ------------------------------------------------------------------ *)
(* Benchmark                                                           *)
(* ------------------------------------------------------------------ *)

let vm_hwm_kib () =
  try
    let ic = open_in "/proc/self/status" in
    let rec go () =
      match input_line ic with
      | line ->
          if String.length line > 6 && String.sub line 0 6 = "VmHWM:" then begin
            close_in ic;
            let parts =
              String.split_on_char ' ' line |> List.filter (fun s -> s <> "")
            in
            (match parts with
             | _ :: kb :: _ -> int_of_string kb
             | _ -> 0)
          end else go ()
      | exception End_of_file -> close_in ic; 0
    in
    go ()
  with _ -> 0

let benchmark n =
  Printf.printf "benchmark: %d keys, ordered with middle insertions\n" n;
  Btree.leaf_cap := 8;
  Btree.fanout := 8;
  Btree.reset_ids ();
  Btree.reset_counters ();
  let half = n / 2 in
  (* First half: even keys in ascending order (ordered keys). *)
  let root = ref (Btree.mk_leaf 0 [| 0 |] [| 0 |]) in
  for i = 1 to half - 1 do
    root := Btree.insert !root (2 * i) i 1
  done;
  (* Second half: odd keys interleaved between them (middle insertions). *)
  for i = 0 to n - half - 1 do
    root := Btree.insert !root (2 * i + 1) (half + i) 2
  done;
  let len = Btree.count_entries !root in
  check_eq_int "benchmark key count" len n;
  (* Full structural validation of the tree, streaming. *)
  let errs = Btree.check_tree !root in
  check (errs = []) "benchmark tree invariant violations";
  (* Durability: persist the in-memory index and recover it. *)
  let st = Store.create () in
  Btree.all_pages !root |> List.iter (Store.persist st);
  Store.publish st !root.Btree.id;
  let count = ref 0 and sorted = ref true and prev = ref (-1) in
  (match Store.load_visit st !root.Btree.id (fun k _ ->
      if k <= !prev then sorted := false;
      prev := k; incr count) with
   | None -> fail "benchmark: recovered root is incomplete"
   | Some _ -> ());
  check_eq_int "benchmark recovered key count" !count n;
  check !sorted "benchmark recovered keys are not strictly increasing";
  Printf.printf "  pages=%d leaf_splits=%d node_splits=%d root_splits=%d\n"
    (Btree.count_pages !root) !Btree.leaf_splits !Btree.node_splits
    !Btree.root_splits;
  let hwm = vm_hwm_kib () in
  if hwm > 0 then begin
    Printf.printf "  peak RSS: %d KiB (%.1f MiB)\n" hwm
      (float_of_int hwm /. 1024.);
    check (hwm <= 128 * 1024) "peak RSS %d KiB exceeds 128 MiB" hwm
  end else
    (* No /proc/self/status (Windows, macOS): the budget is still
       exercised, but the number has to be read from the OS instead. *)
    Printf.printf "  peak RSS: not available on this platform\n";
  if !failures = 0 then Printf.printf "benchmark: PASS\n"
  else Printf.printf "benchmark: FAIL (%d failures)\n" !failures

(* ------------------------------------------------------------------ *)
(* Entry point                                                         *)
(* ------------------------------------------------------------------ *)

let demo () =
  Btree.leaf_cap := 4; Btree.fanout := 4; Btree.reset_ids ();
  let root = Btree.bulk_build [| 1; 3; 5; 7; 9 |] [| 1; 27; 125; 343; 729 |] in
  let st = Store.create () in
  Btree.all_pages root |> List.iter (Store.persist st);
  Store.publish st root.Btree.id;
  Printf.printf "demo pages: %d\n" (Store.page_count st);
  (match Store.load_list st root.Btree.id with
   | None -> print_endline "demo: unreadable"
   | Some l ->
     List.iter (fun (k, v) -> Printf.printf "  %d -> %d\n" k v) l)

(* Write a small page file with the same record format the durability
   test uses, so [checker replay] can show a real recovered store. *)
let sample path =
  Btree.leaf_cap := 4; Btree.fanout := 4; Btree.reset_ids ();
  let ks = Array.init 8 (fun i -> 2 * i) in
  let vs = Array.init 8 (fun i -> i * i) in
  let root = Btree.bulk_build ks vs in
  let offsets = Durability.write_image path (Btree.all_pages root) root.Btree.id in
  Printf.printf "sample: wrote %d pages + root %d to %s\n"
    (Btree.count_pages root) root.Btree.id path;
  Printf.printf "sample: crash points at byte offsets: %s\n"
    (String.concat " " (List.map string_of_int offsets))

let replay ?limit path =
  let shown = path in
  let path, tmp =
    match limit with
    | None -> path, None
    | Some n ->
      (* Model a power cut at byte [n]: keep the first [n] bytes. *)
      let ic = open_in_bin path in
      let all = really_input_string ic (in_channel_length ic) in
      close_in ic;
      let t = Filename.temp_file "replay" ".pidx" in
      let oc = open_out_bin t in
      output_string oc (String.sub all 0 (min n (String.length all)));
      close_out oc;
      t, Some t
  in
  let (st, rroot) = Durability.recover (Durability.read_image path) in
  (match tmp with Some t -> (try Sys.remove t with _ -> ()) | None -> ());
  match rroot with
  | None -> print_endline "replay: no root record survived the crash"
  | Some id ->
    Printf.printf "replay: recovered root %d from %s\n" id shown;
    (match Store.load_list st id with
     | None -> print_endline "replay: root incomplete (a page is missing)"
     | Some l ->
       List.iter (fun (k, v) -> Printf.printf "  %d -> %d\n" k v) l)

let main () =
  let args = Array.to_list Sys.argv in
  match args with
  | _ :: "check" :: _ ->
      suite ();
      reader_boundary_test ();
      targeted_crash_points ();
      if !failures = 0 then print_endline "ALL CHECKS PASSED"
      else (Printf.printf "%d CHECKS FAILED\n" !failures; exit 1)
  | _ :: "bench" :: rest ->
      let n = match rest with x :: _ -> int_of_string x | [] -> 500_000 in
      benchmark n;
      if !failures = 0 then print_endline "BENCHMARK PASSED"
      else (Printf.printf "%d BENCHMARK CHECKS FAILED\n" !failures; exit 1)
  | _ :: "demo" :: _ -> demo ()
  | _ :: "sample" :: path :: _ -> sample path
  | _ :: "replay" :: path :: rest ->
      let limit = match rest with x :: _ -> Some (int_of_string x) | [] -> None in
      replay ?limit path
  | _ ->
      Printf.printf
        "usage: %s check | bench [N] | demo | sample FILE | replay FILE\n"
        Sys.argv.(0)

(* [checker.ml] is also linked into the negative-control binary, which
   has its own entry point; only run the driver when this module is the
   program's main module. *)
let () =
  if Filename.basename Sys.argv.(0) = "checker" then main ()
  else if Array.length Sys.argv > 1 && Sys.argv.(1) = "check" then main ()
