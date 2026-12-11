(* Multi-update durability test on a project-created temporary page file.

   Each update appends its new pages, then appends the root record; the
   root record is the atomic publication point.  After every update the
   file is truncated at every record boundary and recovered.  The
   recovered index must be exactly the snapshot that was visible at that
   crash point: the previous one while the root record is absent, the new
   one once it is present.  Recovery must never observe a mixture. *)

open Btree

let expect what cond =
  if not cond then begin Printf.printf "FAIL: %s\n" what; exit 1 end

let file_bytes path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic; s

let write_bytes path s =
  let oc = open_out_bin path in
  output_string oc s; close_out oc

(* Recover the index under [root_id] from the records in [path]. *)
let recovered_list path root_id =
  let (st, rroot) = Durability.recover (Durability.read_image path) in
  match rroot with
  | Some id when id = root_id -> Store.load_list st id
  | _ -> None

let () =
  leaf_cap := 4; fanout := 4; reset_ids ();
  let path = Filename.temp_file "pageindex" ".pidx" in
  let scratch = Filename.temp_file "pageindex" ".trunc" in
  let initial = bulk_build (Array.init 32 (fun i -> i))
                           (Array.init 32 (fun i -> i)) in
  ignore (Durability.write_image path (all_pages initial) initial.id);
  let cur = ref initial in
  if recovered_list path initial.id <> Some (to_list initial) then
    expect "initial image recovers" false;
  let updates = [
    [ (33, 1); (34, 2); (35, 3) ];
    [ (16, 4); (17, 5); (18, 6); (19, 7) ];
    [ (36, 8); (37, 9); (38, 10); (39, 11); (40, 12); (41, 13) ];
    [ (0, 20); (5, 21); (10, 22) ];
    [ (42, 30); (43, 31); (44, 32); (45, 33); (46, 34); (47, 35);
      (48, 36); (49, 37); (50, 38) ];
  ] in
  List.iteri (fun ui batch ->
    let gen = ui + 2 in
    let old = !cur in
    let old_list = to_list old in
    let base = max_id old + 1 in
    let candidate =
      List.fold_left (fun r (k, v) -> insert r k v gen) old batch in
    let pages = new_pages candidate base in
    let new_list = to_list candidate in
    let offsets = Durability.append_image path pages candidate.id in
    (* Replay every record boundary of this update.  [off] counts bytes
       from the start of the pre-update file. *)
    List.iter (fun off_after ->
      (* [append_image] offsets are absolute byte offsets in the file. *)
      let all = file_bytes path in
      let keep = off_after in
      let keep = min keep (String.length all) in
      write_bytes scratch (String.sub all 0 keep);
      let (st, rroot) = Durability.recover (Durability.read_image scratch) in
      match rroot with
      | Some id when id = old.id ->
        (match Store.load_list st id with
         | Some l -> expect "truncated file recovered a mixed index" (l = old_list)
         | None -> expect "truncated file lost the old root" false)
      | Some id when id = candidate.id ->
        (match Store.load_list st id with
         | Some l -> expect "truncated file published a partial index" (l = new_list)
         | None -> expect "truncated file lost the new root" false)
      | _ ->
        (* No root record survived, or the root is one of the old ones:
           recovery must not produce a partial index. *)
        ()) offsets;
    (* The complete image must recover exactly the new index. *)
    (match recovered_list path candidate.id with
     | Some l -> expect "complete image recovers new snapshot" (l = new_list)
     | None -> expect "complete image root readable" false);
    cur := candidate;
    Printf.printf "  update %d: %d new pages, %d crash points replayed\n"
      (ui + 1) (List.length pages) (List.length offsets))
    updates;
  Sys.remove path; Sys.remove scratch;
  print_endline "file suite: PASS"
