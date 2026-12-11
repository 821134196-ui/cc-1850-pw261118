(* Differential test of the extracted recovery loader.

   [coq/decode_ext.ml] is Coq's extraction of [decode], the
   recovery loader proved correct in coq/Decode.v.  The checker has its
   own loader in store.ml.  This test runs both on the same small store
   and requires identical results.

   The extracted code uses unary natural numbers, so the comparison uses
   tiny inputs only; the production paths use machine integers. *)

open Decode_ext

let to_nat (n : int) : nat =
  let rec go n acc = if n <= 0 then acc else go (n - 1) (S acc) in
  go n O

let of_nat (n : nat) : int =
  let rec go n acc = match n with O -> acc | S p -> go p (acc + 1) in
  go n 0

let of_pair (p : (nat, nat) prod) : int * int =
  match p with Pair (a, b) -> (of_nat a, of_nat b)

let initial_store : store = Nil

let cons x xs = Cons (x, xs)

let rec of_list (l : 'a list) : 'a Stdlib.List.t =
  match l with Nil -> [] | Cons (x, xs) -> x :: of_list xs

let to_pairs (l : (nat, nat) prod list) : (int * int) Stdlib.List.t =
  List.map of_pair (of_list l)

(* Build a checker store from the same page bodies.  Children are
   allocated by the store itself; ids are fixed so the two loaders see
   the same graph. *)
let checker_store (pages : (int * pbody) Stdlib.List.t) : Store.t =
  let st = Store.create () in
  Stdlib.List.iter (fun (id, b) ->
    let image =
      match b with
      | BLeaf kvs ->
          let ps = Stdlib.List.map of_pair (of_list kvs) in
          Store.mk_disk_leaf
            (Array.of_list (Stdlib.List.map fst ps))
            (Array.of_list (Stdlib.List.map snd ps))
      | BNode cs ->
          let ps = Stdlib.List.map of_pair (of_list cs) in
          Store.mk_disk_node
            (Array.of_list (Stdlib.List.map fst ps))
            (Array.of_list (Stdlib.List.map snd ps))
    in
    Store.put st id image) pages;
  st

let nat_pairs (ps : (int * int) Stdlib.List.t) : (nat, nat) prod list =
  Stdlib.List.fold_right
    (fun (a, b) acc -> Cons (Pair (to_nat a, to_nat b), acc)) ps Nil

let nat_pages (pages : (int * pbody) Stdlib.List.t) : store =
  Stdlib.List.fold_right
    (fun (id, b) acc -> Cons (Pair (to_nat id, b), acc)) pages Nil

let () =
  let pages : (int * pbody) Stdlib.List.t =
    [ (10, BNode (nat_pairs [ (1, 1); (7, 2) ]));
      (1, BLeaf (nat_pairs [ (1, 1); (3, 27); (5, 125) ]));
      (2, BLeaf (nat_pairs [ (7, 343); (9, 729) ])) ]
  in
  let ext_store = nat_pages pages in
  let expected : (int * int) Stdlib.List.t =
    [ (1, 1); (3, 27); (5, 125); (7, 343); (9, 729) ] in
  (* 1. The extracted loader. *)
  let ext_flat =
    match decode (to_nat 8) ext_store (to_nat 10) with
    | None -> print_endline "FAIL: extracted decode returned None"; exit 1
    | Some t -> to_pairs (to_list t)
  in
  if ext_flat <> expected then begin
    print_endline "FAIL: extracted decode disagrees with the specification";
    exit 1
  end;
  (* 2. The checker's loader on the same graph. *)
  let st = checker_store pages in
  (match Store.load_list st 10 with
   | None -> print_endline "FAIL: checker loader returned None"; exit 1
   | Some l ->
     if l <> expected then begin
       print_endline "FAIL: checker loader disagrees with the specification";
       exit 1
     end);
  (* 3. Deleting a leaf makes both loaders fail. *)
  let truncated = Stdlib.List.filter (fun (id, _) -> id <> 2) pages in
  let ext_trunc = nat_pages truncated in
  (match decode (to_nat 8) ext_trunc (to_nat 10) with
   | None -> ()
   | Some _ -> print_endline "FAIL: extracted decode ignored a missing page"; exit 1);
  let st2 = checker_store truncated in
  (match Store.load_list st2 10 with
   | None -> ()
   | Some _ -> print_endline "FAIL: checker loader ignored a missing page"; exit 1);
  (* 4. Point lookups through both. *)
  Stdlib.List.iter (fun (k, v) ->
    (match decode_lookup (to_nat 8) ext_store (to_nat 10) (to_nat k) with
     | Some w when of_nat w = v -> ()
     | _ -> Printf.printf "FAIL: extracted lookup %d\n" k; exit 1);
    match Store.lookup_disk st 10 k with
    | Some w when w = v -> ()
    | _ -> Printf.printf "FAIL: checker lookup %d\n" k; exit 1) expected;
  print_endline "extract: PASS"
