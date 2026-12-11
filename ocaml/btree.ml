(* Persistent (copy-on-write) B+ tree used by the crash-injection checker.

   Pages are immutable after construction and carry a monotonically
   increasing id and the commit generation that created them.  A publish
   only flips a root record; old roots keep pointing at old pages, which
   are never mutated or reused.  That is what makes readers holding an
   old root immune to pages written by a later, uncommitted update.

   Pages store keys and values in flat integer arrays rather than boxed
   pairs: at 500k keys the boxing overhead would dominate the memory
   budget. *)

type node = {
  id : int;
  ver : int;                                     (* commit generation *)
  kind : kind;
}

and kind =
  | Leaf of leaf
  | Node of children

and leaf = {
  keys : int array;                              (* strictly sorted *)
  vals : int array;
}

and children = {
  seps : int array;                              (* first key of each child *)
  ids  : int array;                              (* child page id *)
  kids : node array;                             (* child pages *)
}

(* ------------------------------------------------------------------ *)
(* Allocation                                                          *)
(* ------------------------------------------------------------------ *)

let next_id = ref 0

let fresh () =
  let i = !next_id in
  incr next_id;
  i

let reset_ids () = next_id := 0
let get_next_id () = !next_id
let set_next_id n = next_id := n

(* ------------------------------------------------------------------ *)
(* Tuning                                                              *)
(* ------------------------------------------------------------------ *)

let leaf_cap = ref 8
let fanout = ref 8

let leaf_splits = ref 0
let node_splits = ref 0
let root_splits = ref 0

let reset_counters () =
  leaf_splits := 0; node_splits := 0; root_splits := 0

(* ------------------------------------------------------------------ *)
(* Constructors and accessors                                          *)
(* ------------------------------------------------------------------ *)

let mk_leaf ver keys vals = { id = fresh (); ver; kind = Leaf { keys; vals } }

let mk_node ver seps ids kids =
  { id = fresh (); ver; kind = Node { seps; ids; kids } }

let leaf_len (n : node) =
  match n.kind with Leaf l -> Array.length l.keys | Node _ -> 0

let child_count (n : node) =
  match n.kind with Node c -> Array.length c.kids | Leaf _ -> 0

let first_key (n : node) : int option =
  match n.kind with
  | Leaf l -> if Array.length l.keys = 0 then None else Some l.keys.(0)
  | Node c -> if Array.length c.seps = 0 then None else Some c.seps.(0)

let first_key_exn n =
  match first_key n with Some k -> k | None -> invalid_arg "empty node"

(* ------------------------------------------------------------------ *)
(* Leaf insertion                                                      *)
(* ------------------------------------------------------------------ *)

(* Insert or replace [k] in a sorted key array.  Returns the new key and
   value arrays; when the key already exists the arrays are copies of
   the input with the value replaced. *)
let assoc_put (l : leaf) (k : int) (v : int) : leaf =
  let n = Array.length l.keys in
  let keys = Array.make (n + 1) 0 in
  let vals = Array.make (n + 1) 0 in
  let rec go i j =
    if i >= n then begin
      keys.(j) <- k; vals.(j) <- v; j + 1
    end else
      let k' = l.keys.(i) in
      if k' = k then begin
        keys.(j) <- k; vals.(j) <- v;
        Array.blit l.keys (i + 1) keys (j + 1) (n - i - 1);
        Array.blit l.vals (i + 1) vals (j + 1) (n - i - 1);
        j + 1 + (n - i - 1)
      end else if k < k' then begin
        keys.(j) <- k; vals.(j) <- v;
        Array.blit l.keys i keys (j + 1) (n - i);
        Array.blit l.vals i vals (j + 1) (n - i);
        j + 1 + (n - i)
      end else begin
        keys.(j) <- k'; vals.(j) <- l.vals.(i);
        go (i + 1) (j + 1)
      end
  in
  let used = go 0 0 in
  if used = n then
    { keys = Array.sub keys 0 n; vals = Array.sub vals 0 n }
  else { keys; vals }

let split_leaf (l : leaf) =
  let n = Array.length l.keys in
  let m = n / 2 in
  ({ keys = Array.sub l.keys 0 m; vals = Array.sub l.vals 0 m },
   { keys = Array.sub l.keys m (n - m); vals = Array.sub l.vals m (n - m) })

(* ------------------------------------------------------------------ *)
(* Child selection                                                     *)
(* ------------------------------------------------------------------ *)

(* The child whose key range contains [k]: the last index whose separator
   is <= k, or 0 when k is below every separator. *)
let choose (c : children) (k : int) : int =
  let n = Array.length c.seps in
  let rec go i =
    if i + 1 >= n then i
    else if c.seps.(i + 1) <= k then go (i + 1) else i
  in
  go 0

(* ------------------------------------------------------------------ *)
(* Insertion with path copying                                         *)
(* ------------------------------------------------------------------ *)

type ins_result =
  | NoSplit of node
  | Split of node * node

let rec ins (n : node) (k : int) (v : int) (ver : int) : ins_result =
  match n.kind with
  | Leaf l ->
      let l' = assoc_put l k v in
      if Array.length l'.keys <= !leaf_cap then
        NoSplit (mk_leaf ver l'.keys l'.vals)
      else begin
        incr leaf_splits;
        let (a, b) = split_leaf l' in
        Split (mk_leaf ver a.keys a.vals, mk_leaf ver b.keys b.vals)
      end
  | Node c ->
      let i = choose c k in
      begin match ins c.kids.(i) k v ver with
      | NoSplit c' ->
          let seps = Array.copy c.seps and ids = Array.copy c.ids
          and kids = Array.copy c.kids in
          seps.(i) <- first_key_exn c';
          ids.(i) <- c'.id;
          kids.(i) <- c';
          NoSplit (mk_node ver seps ids kids)
      | Split (cl, cr) ->
          let nch = Array.length c.kids in
          let seps = Array.make (nch + 1) 0
          and ids = Array.make (nch + 1) 0
          and kids = Array.make (nch + 1) c.kids.(0) in
          Array.blit c.seps 0 seps 0 i;
          Array.blit c.ids 0 ids 0 i;
          Array.blit c.kids 0 kids 0 i;
          seps.(i) <- first_key_exn cl;
          seps.(i + 1) <- first_key_exn cr;
          ids.(i) <- cl.id;
          ids.(i + 1) <- cr.id;
          kids.(i) <- cl;
          kids.(i + 1) <- cr;
          Array.blit c.seps (i + 1) seps (i + 2) (nch - i - 1);
          Array.blit c.ids (i + 1) ids (i + 2) (nch - i - 1);
          Array.blit c.kids (i + 1) kids (i + 2) (nch - i - 1);
          if nch + 1 <= !fanout then NoSplit (mk_node ver seps ids kids)
          else begin
            incr node_splits;
            let m = (nch + 1) / 2 in
            let k1 = Array.sub kids 0 m and k2 = Array.sub kids m (nch + 1 - m) in
            Split (mk_node ver (Array.sub seps 0 m) (Array.sub ids 0 m) k1,
                   mk_node ver (Array.sub seps m (nch + 1 - m))
                               (Array.sub ids m (nch + 1 - m)) k2)
          end
      end

let insert (root : node) (k : int) (v : int) (ver : int) : node =
  match ins root k v ver with
  | NoSplit r -> r
  | Split (l, r) ->
      incr root_splits;
      mk_node ver [| first_key_exn l; first_key_exn r |]
                  [| l.id; r.id |] [| l; r |]

(* ------------------------------------------------------------------ *)
(* Point lookup                                                        *)
(* ------------------------------------------------------------------ *)

let rec lookup (n : node) (k : int) : int option =
  match n.kind with
  | Leaf l ->
      let rec go i =
        if i >= Array.length l.keys then None
        else let k' = l.keys.(i) in
          if k' = k then Some l.vals.(i)
          else if k' > k then None
          else go (i + 1)
      in
      go 0
  | Node c -> lookup c.kids.(choose c k) k

(* ------------------------------------------------------------------ *)
(* Traversal                                                           *)
(* ------------------------------------------------------------------ *)

let rec iter_in_order (f : int -> int -> unit) (n : node) : unit =
  match n.kind with
  | Leaf l -> Array.iteri (fun i k -> f k l.vals.(i)) l.keys
  | Node c -> Array.iter (fun ch -> iter_in_order f ch) c.kids

let count_entries (n : node) : int =
  let rec go n acc =
    match n.kind with
    | Leaf l -> acc + Array.length l.keys
    | Node c -> Array.fold_left (fun acc ch -> go ch acc) acc c.kids
  in
  go n 0

(* Flattening to a list; convenient for small trees and tests. *)
let to_list (n : node) : (int * int) list =
  let acc = ref [] in
  iter_in_order (fun k v -> acc := (k, v) :: !acc) n;
  List.rev !acc

(* Flattening into fresh arrays, in key order. *)
let to_arrays (n : node) : int array * int array =
  let len = count_entries n in
  let keys = Array.make len 0 and vals = Array.make len 0 in
  let i = ref 0 in
  iter_in_order (fun k v -> keys.(!i) <- k; vals.(!i) <- v; incr i) n;
  assert (!i = len);
  (keys, vals)

(* ------------------------------------------------------------------ *)
(* One-shot (bulk) builder used as the reference order/source          *)
(* ------------------------------------------------------------------ *)

let rec group_level (level : node list) : node =
  match level with
  | [] -> invalid_arg "empty level"
  | [x] -> x
  | _ ->
      let rec chunks acc cur curlen = function
        | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
        | x :: rest ->
            let cur = x :: cur and curlen = curlen + 1 in
            if curlen = !fanout then chunks (List.rev cur :: acc) [] 0 rest
            else chunks acc cur curlen rest
      in
      let groups = chunks [] [] 0 level in
      let mk children =
        let arr = Array.of_list children in
        let seps = Array.map first_key_exn arr in
        let ids = Array.map (fun c -> c.id) arr in
        mk_node 0 seps ids arr
      in
      group_level (List.map mk groups)

let bulk_build (keys : int array) (vals : int array) : node =
  let n = Array.length keys in
  if n = 0 then mk_leaf 0 [||] [||]
  else
    let rec chunks i acc =
      if i >= n then List.rev acc
      else
        let len = min !leaf_cap (n - i) in
        chunks (i + len)
          (mk_leaf 0 (Array.sub keys i len) (Array.sub vals i len) :: acc)
    in
    group_level (chunks 0 [])

(* ------------------------------------------------------------------ *)
(* Structural checker                                                  *)
(* ------------------------------------------------------------------ *)

let node_ids (n : node) : int list =
  let rec go n acc =
    match n.kind with
    | Leaf _ -> n.id :: acc
    | Node c ->
        let acc = Array.fold_left (fun acc ch -> go ch acc) acc c.kids in
        n.id :: acc
  in
  go n []

let all_pages (root : node) : node list =
  let acc = ref [] in
  let rec go n =
    acc := n :: !acc;
    match n.kind with Leaf _ -> () | Node c -> Array.iter go c.kids
  in
  go root;
  List.rev !acc

(* Pages allocated at or after [base], children before parents: a writer
   can persist a page before any page that references it. *)
let new_pages (root : node) (base : int) : node list =
  let acc = ref [] in
  let rec go n =
    (match n.kind with Leaf _ -> () | Node c -> Array.iter go c.kids);
    if n.id >= base then acc := n :: !acc
  in
  go root;
  !acc

let count_pages (root : node) : int = List.length (all_pages root)

(* Returns a list of human-readable violations of the page invariants. *)
let check_tree (root : node) : string list =
  let errs = ref [] in
  let add fmt = Printf.ksprintf (fun s -> errs := s :: !errs) fmt in
  let seen = Hashtbl.create 64 in
  let rec go depth n =
    if Hashtbl.mem seen n.id then add "page id %d visited twice" n.id
    else Hashtbl.add seen n.id ();
    begin match n.kind with
    | Leaf l ->
        let len = Array.length l.keys in
        if len > !leaf_cap then add "leaf %d over capacity (%d)" n.id len;
        if Array.length l.vals <> len then add "leaf %d key/value length mismatch" n.id;
        for i = 1 to len - 1 do
          if not (l.keys.(i - 1) < l.keys.(i)) then
            add "leaf %d keys not strictly sorted at %d" n.id i
        done
    | Node c ->
        let nc = Array.length c.kids in
        if nc > !fanout then add "node %d over fanout (%d)" n.id nc;
        if nc = 0 then add "node %d has no children" n.id;
        if Array.length c.seps <> nc || Array.length c.ids <> nc then
          add "node %d array length mismatch" n.id;
        for i = 0 to nc - 1 do
          let ch = c.kids.(i) in
          if ch.id <> c.ids.(i) then add "node %d child %d id mismatch" n.id i;
          begin match first_key ch with
          | None -> add "empty child %d of node %d" ch.id n.id
          | Some fk ->
              if fk <> c.seps.(i) then
                add "sep mismatch at node %d child %d (%d vs %d)" n.id i c.seps.(i) fk
          end;
          if i > 0 && not (c.seps.(i - 1) < c.seps.(i)) then
            add "node %d separators not increasing at %d" n.id i;
          (if i > 0 then begin
             let prev = c.kids.(i - 1) in
             let sep = c.seps.(i) in
             (* every key of the previous child must be < sep *)
             let bad = ref false in
             iter_in_order (fun k _ -> if k >= sep then bad := true) prev;
             if !bad then add "key crosses separator %d in node %d" sep n.id
           end);
          go (depth + 1) ch
        done
    end
  in
  let depths = ref [] in
  let rec walk d n =
    match n.kind with
    | Leaf _ -> depths := d :: !depths
    | Node c -> Array.iter (fun ch -> walk (d + 1) ch) c.kids
  in
  go 0 root;
  walk 0 root;
  begin match !depths with
  | [] -> ()
  | d0 :: rest -> if List.exists (fun d -> d <> d0) rest then add "leaves at different depths"
  end;
  (* globally sorted flattening *)
  let prev = ref None in
  iter_in_order (fun k _ ->
    match !prev with
    | Some k0 -> if not (k0 < k) then add "flattened keys not strictly sorted near %d" k
    | None -> ();
    prev := Some k) root;
  List.rev !errs

(* ------------------------------------------------------------------ *)
(* Durable image                                                       *)
(* ------------------------------------------------------------------ *)

type disk_kind =
  | DLeaf of int array * int array        (* keys, values *)
  | DNode of int array * int array        (* separators, child ids *)

type disk_node = { dver : int; dkind : disk_kind }

(* The durable image of a page.  Leaf arrays are shared with the live
   page: pages are immutable after construction, so the image cannot be
   changed by a later update.  An internal page keeps only the arrays
   recovery needs; the child trees are reached through the store. *)
let to_disk (n : node) : disk_node =
  match n.kind with
  | Leaf l -> { dver = n.ver; dkind = DLeaf (l.keys, l.vals) }
  | Node c -> { dver = n.ver; dkind = DNode (c.seps, c.ids) }

(* ------------------------------------------------------------------ *)
(* Selection of a subset, used by the update protocol                  *)
(* ------------------------------------------------------------------ *)

(* Ids of the pages that the candidate root references and that were
   allocated at or after [base]: the pages the update must make durable,
   children first. *)
let new_page_ids (root : node) (base : int) : int list =
  List.map (fun n -> n.id) (new_pages root base)

(* Same, but usable as a root-relative page set: [all_pages] visits every
   page in the tree, so membership is exact. *)
(* Whether every page id in [ids] is reachable from [root]. *)
let references_all (root : node) (ids : int list) : bool =
  let present = Hashtbl.create 64 in
  List.iter (fun n -> Hashtbl.replace present n.id ()) (all_pages root);
  List.for_all (fun i -> Hashtbl.mem present i) ids

(* Generation numbers of all pages reachable from [root]; a page written
   by a later update never carries an older generation. *)
let generations (root : node) : int list =
  List.map (fun n -> n.ver) (all_pages root)

(* Largest page id reachable from [root]. *)
let max_id (root : node) : int =
  List.fold_left max 0 (node_ids root)
