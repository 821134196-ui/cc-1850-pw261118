(* Verify that the compiled checker really detects broken protocols.

   The suite in checker.ml passes; this file deliberately breaks the
   store and requires the checks to fail, so a green suite is not just a
   check that never fires. *)

let expect_failure what thunk =
  let before = !Checker.failures in
  thunk ();
  if !Checker.failures = before then begin
    Printf.printf "FAIL: %s was not detected\n" what;
    exit 1
  end else begin
    Printf.printf "  detected: %s\n" what;
    Checker.failures := before
  end

let () =
  Btree.leaf_cap := 4; Btree.fanout := 4; Btree.reset_ids ();
  (* Reference index: keys 0..7. *)
  let root = Btree.bulk_build (Array.init 8 (fun i -> i))
                              (Array.init 8 (fun i -> i)) in
  let st = Store.create () in
  Btree.all_pages root |> List.iter (Store.persist st);
  Store.publish st root.Btree.id;
  let want = Btree.to_arrays root in
  (* 1. A store missing a page referenced by the root must not decode. *)
  let ids = Btree.node_ids root in
  let victim = List.nth ids (List.length ids / 2) in
  let broken = Store.copy st in
  Store.drop broken victim;
  expect_failure "missing page is detected"
    (fun () -> Checker.compare_pairs "broken store"
        (match Store.load_list broken root.Btree.id with Some l -> l | None -> [])
        want);
  (* 2. A store whose value was tampered with must not compare equal. *)
  let tampered = Store.copy st in
  let victim_leaf =
    List.find_map (fun id ->
      match Store.get tampered id with
      | Some ({ Btree.dkind = Btree.DLeaf _; _ } as p) -> Some (id, p)
      | _ -> None) ids
  in
  (match victim_leaf with
   | Some (id, { Btree.dkind = Btree.DLeaf (keys, vals); _ }) ->
       let vals = Array.copy vals in
       vals.(0) <- vals.(0) + 1000;
       Store.put tampered id { Btree.dver = 0; Btree.dkind = Btree.DLeaf (keys, vals) }
   | _ -> failwith "vercheck: no leaf to tamper with");
  expect_failure "tampered value is detected"
    (fun () -> Checker.compare_pairs "tampered store"
        (match Store.load_list tampered root.Btree.id with Some l -> l | None -> [])
        want);
  (* 3. Publishing a root before its pages are durable must be detected:
     the recovered flattening is different from the reference. *)
  let grown =
    List.fold_left (fun r i -> Btree.insert r (100 + i) (100 + i) 2)
      root [ 0; 1; 2; 3; 4; 5 ] in
  let partial = Store.copy st in
  (match Btree.new_pages grown 0 with
   | p :: _ -> Store.persist partial p
   | [] -> ());
  Store.publish partial grown.Btree.id;
  expect_failure "incomplete publication is detected"
    (fun () -> Checker.compare_pairs "early publication"
        (match Store.load_list partial grown.Btree.id with Some l -> l | None -> [])
        (Btree.to_arrays grown));
  print_endline "vercheck: PASS"
