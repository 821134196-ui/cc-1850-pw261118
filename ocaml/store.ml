(* Durable page store with power-failure injection.

   This mirrors the Coq specification in [coq/Publish.v]:

     - the store maps page ids to durable page images,
     - an update computes a candidate tree; its new pages are persisted
       child-first and only then is the new root published,
     - a crash is a prefix of the persisted writes plus a flag saying
       whether the root switch had become visible,
     - recovery decodes the store from a root id, failing if any
       referenced page is missing.

   Persisting a page and publishing the root are separate steps, so the
   driver can cut the update between any two of them. *)

type page = Btree.disk_node

type t = {
  pages : (int, page) Hashtbl.t;
  mutable root : int option;
}

let create () = { pages = Hashtbl.create 1024; root = None }

(* A snapshot of the store, used to model a crash at a given step. *)
let copy (s : t) : t =
  { pages = Hashtbl.copy s.pages; root = s.root }

let persist (s : t) (n : Btree.node) : unit =
  if Hashtbl.mem s.pages n.id then
    invalid_arg (Printf.sprintf "page %d persisted twice" n.id);
  Hashtbl.replace s.pages n.id (Btree.to_disk n)

(* The root switch is a single atomic store of the root record.  It may
   replace an older root; the protocol that matters is *when* it happens
   (only after every page it references is durable), and the crash model
   captures that ordering. *)
let publish (s : t) (root_id : int) : unit =
  s.root <- Some root_id

let get (s : t) (id : int) : page option = Hashtbl.find_opt s.pages id

(* Direct page insertion, for tests that build a store image by hand. *)
let put (s : t) (id : int) (p : page) : unit = Hashtbl.replace s.pages id p

let mk_disk_leaf keys vals : page =
  { Btree.dver = 0; Btree.dkind = Btree.DLeaf (keys, vals) }

(* Remove a page, used by the negative-control tests to model lost
   writes. *)
let drop (s : t) (id : int) : unit = Hashtbl.remove s.pages id

let mk_disk_node seps ids : page =
  { Btree.dver = 0; Btree.dkind = Btree.DNode (seps, ids) }

let root_exn (s : t) : int =
  match s.root with Some r -> r | None -> invalid_arg "no root"

let page_count (s : t) : int = Hashtbl.length s.pages

(* Drop pages that are no longer reachable, keeping only [ids].  The
   benchmark calls this after a publication when no reader holds the
   previous root any more; the checker never needs it. *)
let retain (s : t) (ids : int list) : unit =
  let keep = Hashtbl.create (max 16 (List.length ids)) in
  List.iter (fun i -> Hashtbl.replace keep i ()) ids;
  let doomed = ref [] in
  Hashtbl.iter (fun id _ -> if not (Hashtbl.mem keep id) then doomed := id :: !doomed)
    s.pages;
  List.iter (Hashtbl.remove s.pages) !doomed

(* Retain exactly the pages reachable from [root] (a live tree), which
   the caller has just published. *)
let retain_tree (s : t) (root : Btree.node) : unit =
  let rec go n acc =
    match n.Btree.kind with
    | Btree.Leaf _ -> n.Btree.id :: acc
    | Btree.Node c -> Array.fold_left (fun acc ch -> go ch acc) (n.Btree.id :: acc) c.Btree.kids
  in
  retain s (go root [])

(* ------------------------------------------------------------------ *)
(* Recovery loader                                                     *)
(* ------------------------------------------------------------------ *)

(* [decode st fuel id] reconstructs the in-order flattening at [id] from
   durable images only.  It mirrors [decode] in coq/Decode.v: one unit
   of fuel per visited page, [None] as soon as a referenced page is
   missing.  A visitor is threaded through the traversal so the caller
   can consume the result without materialising a list. *)

let decode_visit (s : t) (fuel : int) (id : int)
    (visit : int -> int -> unit) : int list option =
  let rec go fuel id =
    if fuel <= 0 then None
    else
      match Hashtbl.find_opt s.pages id with
      | None -> None
      | Some { Btree.dkind = Btree.DLeaf (keys, vals); _ } ->
          Array.iteri (fun i k -> visit k vals.(i)) keys;
          Some [id]
      | Some { Btree.dkind = Btree.DNode (seps, ids); _ } ->
          let n = Array.length ids in
          let rec walk fuel acc i =
            if i >= n then Some (List.rev acc)
            else if fuel <= 0 then None
            else
              match go fuel ids.(i) with
              | None -> None
              | Some sub -> walk (fuel - 1) (List.rev_append sub acc) (i + 1)
          in
          (match walk (fuel - 1) [id] 0 with
           | None -> None
           | Some all -> Some (List.rev all))
  in
  go fuel id

(* Visit every durable key/value pair under [root_id], in key order.
   Returns [None] if some referenced page is missing. *)
let load_visit (s : t) (root_id : int) (visit : int -> int -> unit) : int list option =
  decode_visit s 1000 root_id visit

(* The recovered flattening as a list; for small trees and tests. *)
let load_list (s : t) (root_id : int) : (int * int) list option =
  let acc = ref [] in
  match load_visit s root_id (fun k v -> acc := (k, v) :: !acc) with
  | None -> None
  | Some _ -> Some (List.rev !acc)

(* Point lookup through durable images only. *)
let lookup_disk (s : t) (root_id : int) (k : int) : int option =
  let rec go fuel id =
    if fuel <= 0 then None
    else
      match Hashtbl.find_opt s.pages id with
      | None -> None
      | Some { Btree.dkind = Btree.DLeaf (keys, vals); _ } ->
          let rec search i =
            if i >= Array.length keys then None
            else if keys.(i) = k then Some vals.(i)
            else if keys.(i) > k then None
            else search (i + 1)
          in
          search 0
      | Some { Btree.dkind = Btree.DNode (seps, ids); _ } ->
          let n = Array.length seps in
          if n = 0 then None
          else
            let rec pick i =
              if i + 1 >= n then i
              else if seps.(i + 1) <= k then pick (i + 1) else i
            in
            go (fuel - 1) ids.(pick 0)
  in
  go 1000 root_id
