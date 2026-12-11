Require Import Coq.extraction.Extraction.
Require Import Lib Tree Decode Publish.

(** * Extraction entry point

    The recovery loader is executable code: [decode] walks the durable
    page store from a root id and reconstructs the tree.  We extract it
    (together with [sfind] and the flattening [to_list]) to OCaml so the
    hand-written checker in [ocaml/] can be differentially tested against
    the Coq model on small stores.

    Natural numbers extract to the unary [nat] type; that is fine here
    because the differential test only uses tiny stores.  The checker's
    production paths use machine integers. *)

Extraction Language OCaml.

Extraction "decode_ext.ml" sfind
  decode decf to_list forest_list lookup recovered_lookup.

(** A lookup specialised to the durable store, so the extracted program
    can answer point queries directly.  It is [recovered_lookup] applied
    to the decoded tree. *)

Definition decode_lookup (fuel : nat) (st : store) (id : nat) (k : nat)
  : option nat :=
  match decode fuel st id with
  | None => None
  | Some t => recovered_lookup t k
  end.

Extraction Language OCaml.
Extraction "decode_ext.ml" sfind decode decf to_list forest_list
  lookup recovered_lookup decode_lookup.
