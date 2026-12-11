(* Durability experiment on a project-created temporary page file.

   The store model in store.ml is in memory.  This module writes the same
   page images to a temporary file owned by the checker (never an
   existing index or database image), in the same order, with the root
   record appended last, and can truncate the file at any recorded crash
   point to model power failure.

   File format (all integers little-endian 64-bit):
     magic "PIDX", then a sequence of records:
       0x01 ROOT  <root id>
       0x02 LEAF  <id> <gen> <n> <k0> <v0> ... <k(n-1)> <v(n-1)>
       0x03 NODE  <id> <gen> <n> <sep0> <id0> ... <sep(n-1)> <id(n-1)>

   A crash is a truncation at a record boundary or in the middle of a
   record; recovery ignores a trailing partial record, exactly like a
   torn write. *)

let magic = "PIDX"

type record =
  | RRoot of int
  | RLeaf of int * int * (int * int) array
  | RNode of int * int * (int * int) array

let write_ints buf (xs : int list) =
  List.iter (fun x ->
    let b = Bytes.create 8 in
    for i = 0 to 7 do
      Bytes.set b i (Char.chr ((x lsr (8 * i)) land 0xff))
    done;
    Buffer.add_bytes buf b) xs

let record_bytes (r : record) : string =
  let buf = Buffer.create 64 in
  (match r with
   | RRoot id -> write_ints buf [ 1; id ]
   | RLeaf (id, gen, a) ->
       write_ints buf (2 :: id :: gen :: Array.length a :: []);
       Array.iter (fun (k, v) -> write_ints buf [ k; v ]) a
   | RNode (id, gen, a) ->
       write_ints buf (3 :: id :: gen :: Array.length a :: []);
       Array.iter (fun (s, c) -> write_ints buf [ s; c ]) a);
  Buffer.to_bytes buf |> Bytes.to_string

let page_record (gen : int) (n : Btree.node) : record =
  match n.Btree.kind with
  | Btree.Leaf l ->
      RLeaf (n.Btree.id, gen,
             Array.init (Array.length l.Btree.keys)
               (fun i -> (l.Btree.keys.(i), l.Btree.vals.(i))))
  | Btree.Node c ->
      RNode (n.Btree.id, gen,
             Array.init (Array.length c.Btree.seps)
               (fun i -> (c.Btree.seps.(i), c.Btree.ids.(i))))

(* Write [pages] then the root record to [path]; return the byte offsets
   just after each record, which are the crash points. *)
let write_image (path : string) (pages : Btree.node list) (root_id : int) : int list =
  let oc = open_out_bin path in
  output_string oc magic;
  let off = ref (String.length magic) in
  let points = ref [] in
  let emit r =
    let s = record_bytes r in
    output_string oc s;
    off := !off + String.length s;
    points := !off :: !points
  in
  List.iter (fun p -> emit (page_record p.Btree.ver p)) pages;
  emit (RRoot root_id);
  close_out oc;
  List.rev !points

(* Append [pages] and a root record to an existing image; returns the
   byte offsets just after each appended record. *)
let append_image (path : string) (pages : Btree.node list) (root_id : int) : int list =
  let oc = open_out_gen [ Open_wronly; Open_append; Open_binary ] 0o600 path in
  let off = ref (in_channel_length (open_in_bin path)) in
  (try close_in (open_in_bin path) with _ -> ());
  let points = ref [] in
  let emit r =
    let s = record_bytes r in
    output_string oc s;
    off := !off + String.length s;
    points := !off :: !points
  in
  List.iter (fun p -> emit (page_record p.Btree.ver p)) pages;
  emit (RRoot root_id);
  close_out oc;
  List.rev !points

(* Read whole records from a possibly truncated image.  A trailing
   partial record is ignored, and so is anything after a torn record. *)
let read_image (path : string) : record list =
  let ic = open_in_bin path in
  let len = in_channel_length ic in
  let data = really_input_string ic len in
  close_in ic;
  let pos = ref 0 in
  let get64 () =
    if !pos + 8 > String.length data then None
    else begin
      let x = ref 0 in
      for i = 7 downto 0 do
        x := (!x lsl 8) lor Char.code data.[!pos + i]
      done;
      pos := !pos + 8;
      Some !x
    end
  in
  let rec get_n n acc =
    if n = 0 then Some (List.rev acc)
    else match get64 () with None -> None | Some x -> get_n (n - 1) (x :: acc)
  in
  let rec go acc =
    if !pos >= String.length data then List.rev acc
    else
      match get64 () with
      | None -> List.rev acc
      | Some tag ->
        match tag with
        | 1 ->
          (match get64 () with
           | None -> List.rev acc
           | Some id -> go (RRoot id :: acc))
        | 2 | 3 ->
          (match get_n 3 [] with
           | None -> List.rev acc
           | Some [ id; gen; n ] ->
             (match get_n (2 * n) [] with
              | None -> List.rev acc
              | Some xs ->
                let pairs = Array.of_list
                    (List.init n (fun i -> (List.nth xs (2 * i),
                                            List.nth xs (2 * i + 1)))) in
                let r = if tag = 2 then RLeaf (id, gen, pairs)
                        else RNode (id, gen, pairs) in
                go (r :: acc))
           | Some _ -> List.rev acc)
        | _ -> List.rev acc
  in
  if String.sub data 0 (min 4 (String.length data)) <> magic then []
  else begin pos := 4; go [] end

(* Rebuild a store image from what survived a crash. *)
let recover (records : record list) : Store.t * int option =
  let st = Store.create () in
  let root = ref None in
  List.iter (function
    | RRoot id -> root := Some id
    | RLeaf (id, _, a) ->
        Store.put st id
          (Store.mk_disk_leaf
             (Array.map fst a) (Array.map snd a))
    | RNode (id, _, a) ->
        Store.put st id
          (Store.mk_disk_node
             (Array.map fst a) (Array.map snd a)))
    records;
  (st, !root)
