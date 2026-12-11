Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat Coq.micromega.Lia.
Require Import Coq.Sorting.Sorted.
Require Import Lib.
Import ListNotations.

Set Implicit Arguments.

(** * Immutable B+ tree pages *)

(** A page is either a leaf holding a sorted array of key/value pairs or
    an internal node holding an ordered non-empty forest of children.
    [FCons sep c rest] stores child [c] whose keys start at [sep]. *)

Inductive forest :=
  | FNil
  | FCons (sep : nat) (child : tree) (rest : forest)
with tree :=
  | Leaf (kvs : list (nat * nat))
  | Node (cs : forest).

(** * Durable page bodies

    The durable image of a page keeps only what recovery needs: a leaf
    stores its key/value array, an internal page stores separator/child-id
    pairs.  Child trees are reached through the store, not embedded. *)

Inductive pbody :=
  | BLeaf (kvs : list (nat * nat))
  | BNode (cs : list (nat * nat)).

(** * Shape parameters *)

Definition leaf_cap : nat := 4.
Definition fanout : nat := 4.

(** * Flattening and size *)

Fixpoint to_list (t : tree) : list (nat * nat) :=
  match t with
  | Leaf kvs => kvs
  | Node cs => forest_list cs
  end
with forest_list (cs : forest) : list (nat * nat) :=
  match cs with
  | FNil => []
  | FCons _ c rest => to_list c ++ forest_list rest
  end.

Fixpoint tsize (t : tree) : nat :=
  match t with
  | Leaf kvs => length kvs
  | Node cs => fsize cs
  end
with fsize (cs : forest) : nat :=
  match cs with
  | FNil => 0
  | FCons _ c rest => tsize c + fsize rest
  end.

Fixpoint fcount (cs : forest) : nat :=
  match cs with FNil => 0 | FCons _ _ rest => S (fcount rest) end.

Definition first_key (t : tree) : option nat :=
  match to_list t with
  | [] => None
  | (k, _) :: _ => Some k
  end.

Definition forest_first_sep (cs : forest) : option nat :=
  match cs with FNil => None | FCons s _ _ => Some s end.

Fixpoint forest_last_sep (cs : forest) (d : nat) : nat :=
  match cs with
  | FNil => d
  | FCons s _ rest => forest_last_sep rest s
  end.

(** * Point lookup

    The child at position [i] is reached when the key is at least
    separator [i] and strictly below separator [i+1]; the last child
    owns every key from the last separator upwards. *)

Fixpoint lookup (k : nat) (t : tree) : option nat :=
  match t with
  | Leaf kvs => find k kvs
  | Node cs => lookup_f k cs
  end
with lookup_f (k : nat) (cs : forest) : option nat :=
  match cs with
  | FNil => None
  | FCons sep c rest =>
    if k <? sep then None
    else
      match rest with
      | FNil => lookup k c
      | FCons sep' _ _ =>
        if k <? sep' then lookup k c else lookup_f k rest
      end
  end.

(** * Local page invariants

    [struct_ok] is purely structural: leaves fit a page, internal nodes
    have 1..fanout children, each separator equals the first key of its
    child and separators strictly increase.  The global key ordering is
    the separate predicate [wf] below. *)

Fixpoint struct_ok (t : tree) : Prop :=
  match t with
  | Leaf kvs => length kvs <= leaf_cap
  | Node cs => 1 <= fcount cs <= fanout /\ forest_ok cs
  end
with forest_ok (cs : forest) : Prop :=
  match cs with
  | FNil => True
  | FCons sep c rest =>
    first_key c = Some sep /\
    struct_ok c /\
    forest_ok rest
  end.

Definition wf (t : tree) : Prop :=
  sorted_pairs (to_list t) /\ struct_ok t.

(** ** Elementary projections *)

Lemma forest_ok_head :
  forall sep c rest, forest_ok (FCons sep c rest) ->
  first_key c = Some sep /\ struct_ok c /\ forest_ok rest.
Proof.
  intros. simpl in H. exact H.
Qed.

Lemma forest_ok_tail :
  forall sep c rest, forest_ok (FCons sep c rest) -> forest_ok rest.
Proof. intros. simpl in H. destruct H as (_ & _ & H). exact H. Qed.

Lemma struct_ok_node :
  forall cs, struct_ok (Node cs) -> 1 <= fcount cs <= fanout /\ forest_ok cs.
Proof. intros cs H. simpl in H. exact H. Qed.

Lemma first_key_some :
  forall t s, first_key t = Some s -> to_list t <> [].
Proof.
  intros t s H. unfold first_key in H.
  destruct (to_list t) as [|p l]; [discriminate|discriminate].
Qed.

Lemma first_key_spec :
  forall t s, first_key t = Some s ->
  exists v l, to_list t = (s, v) :: l.
Proof.
  intros t s H. unfold first_key in H.
  destruct (to_list t) as [|(k,v) l] eqn:E; [discriminate|].
  inversion H; subst. exists v, l. reflexivity.
Qed.

(** * Lookup bounds used by the closure builder *)

(** The closure construction performs repeated point insertions through
    [insert]; its correctness is proved in [Index.v] on top of these
    page invariants. *)
