Require Import Coq.extraction.Extraction.
Require Import Coq.Lists.List.
Import ListNotations.
Require Import Lib Tree Decode.

(** Concrete smoke test of the extracted loader.

    The store below is a two-level tree: root 10 -> leaves 1 and 2.
    Leaf 1 holds keys 1,3,5; leaf 2 holds keys 7,9.  Decoding with enough
    fuel yields the concatenated key list in order; deleting leaf 2 from
    the store makes decoding fail, which is the recovery behaviour the
    checker relies on. *)

Definition demo_store : store :=
  [(10, BNode [(1,1); (7,2)]);
   (1, BLeaf [(1,1); (3,27); (5,125)]);
   (2, BLeaf [(7,343); (9,729)])].

Definition demo_ok : decode 8 demo_store 10 =
  Some (Node (FCons 1 (Leaf [(1,1); (3,27); (5,125)])
                     (FCons 7 (Leaf [(7,343); (9,729)]) FNil))).
Proof. reflexivity. Qed.

Definition demo_flat : to_list (Node (FCons 1 (Leaf [(1,1); (3,27); (5,125)])
                     (FCons 7 (Leaf [(7,343); (9,729)]) FNil)))
  = [(1,1); (3,27); (5,125); (7,343); (9,729)].
Proof. reflexivity. Qed.

Definition demo_missing : decode 8 [(10, BNode [(1,1); (7,2)]);
   (1, BLeaf [(1,1); (3,27)])] 10 = None.
Proof. reflexivity. Qed.

(** The extracted program computes the same store, so the OCaml checker
    and the Coq model can be compared on this input. *)

Extraction Language OCaml.
Extraction "demo_ext.ml" demo_store demo_ok.
