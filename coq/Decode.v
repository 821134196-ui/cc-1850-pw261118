Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
        Coq.micromega.Lia.
Require Import Coq.Sorting.Sorted.
Require Import Lib Tree.
Import ListNotations.

(** * Durable page images

    A crash test observes the page store, which maps page ids to page
    bodies.  An internal body stores, for each child, the separator and
    the child's page id.  A [store] may be incomplete: any page write may
    be lost in a crash.  [decode] is the recovery loader: it follows page
    ids from a root id and reconstructs the tree, failing ([None]) as soon
    as a referenced page is absent.  It is fuel bounded, and the fuel is
    consumed on every step down the tree, so a cyclic store also fails. *)

Definition store := list (nat * pbody).

(** Page lookup in the store (the generic [find] of [Lib] is specialised
    to key/value pairs, so the store gets its own lookup). *)

Fixpoint sfind (id : nat) (st : store) {struct st} : option pbody :=
  match st with
  | [] => None
  | (id', b) :: rest => if id =? id' then Some b else sfind id rest
  end.

(** [decode] reads the store through a parameter; keeping it explicit
    would force [decf] to thread it through a non-structural argument,
    so the store is passed as a section variable and closed into a
    definition below. *)

(** Decoding threads a single fuel through both the tree descent and the
    child-list walk: every recursive call consumes one unit.  This keeps
    the two functions structurally recursive on [fuel] alone. *)

(** Decoding threads a single fuel through both the tree descent and the
    child-list walk: [decode (S f)] spends one unit per page and gives its
    children budget [f]; [decf] walks a child list at a fixed budget and
    spends one unit per child.  Every page visited therefore needs at
    least one unit of fuel, and a cyclic store runs out of fuel. *)

Fixpoint decode (fuel : nat) (st : store) (id : nat) {struct fuel} : option tree :=
  match fuel with
  | O => None
  | S f =>
    match sfind id st with
    | None => None
    | Some b =>
      match b with
      | BLeaf kvs => Some (Leaf kvs)
      | BNode cs =>
        match decf f st cs with
        | Some cs' => Some (Node cs')
        | None => None
        end
      end
    end
  end
with decf (fuel : nat) (st : store) (cs : list (nat * nat)) {struct fuel} : option forest :=
  match fuel with
  | O => match cs with [] => Some FNil | _ => None end
  | S f =>
    match cs with
    | [] => Some FNil
    | (sep, cid) :: rest =>
      match decode f st cid with
      | None => None
      | Some c =>
        match decf f st rest with
        | None => None
        | Some rest' => Some (FCons sep c rest')
        end
      end
    end
  end.

(** A store is [dense] on every page reachable from [root] within [fuel]
    steps: all referenced ids are present. *)

Section Dense.
Variable st : store.

(** [dense fuel st id] mirrors the decoder exactly: every page reachable
    from [id] within the budget is present, and the budget structure
    matches the one [decode] consumes.  In particular a node visited with
    budget [S f] must have all children present with budget [f], and a
    child list visited with budget [0] must be empty. *)

Fixpoint dense (fuel : nat) (id : nat) {struct fuel} : Prop :=
  match fuel with
  | O => False
  | S f =>
    exists b, sfind id st = Some b /\
    match b with
    | BLeaf _ => True
    | BNode cs => dense_f f cs
    end
  end
with dense_f (fuel : nat) (cs : list (nat * nat)) {struct fuel} : Prop :=
  match fuel with
  | O => cs = []
  | S f =>
    match cs with
    | [] => True
    | (_, cid) :: rest => dense f cid /\ dense_f f rest
    end
  end.

End Dense.

(** ** Dense stores decode successfully *)

(** [dense] and the decoder agree step for step, so a dense store always
    yields a tree.  The proof is a joint induction on the fuel: both
    recursive calls made at budget [S f] use budget [f] only. *)

Lemma dense_decode_aux :
  forall fuel st,
    (forall id, dense st fuel id ->
               exists t, decode fuel st id = Some t) /\
    (forall cs, dense_f st fuel cs ->
               exists cs', decf fuel st cs = Some cs').
Proof.
  intros fuel. induction fuel as [|f IH]; intros st.
  - split.
    + intros id Hd. simpl in Hd. destruct Hd.
    + intros cs Hd. simpl in Hd. subst cs. exists FNil. reflexivity.
  - destruct (IH st) as [IHd IHf]. split.
    + intros id Hd. simpl in Hd. destruct Hd as (b & Hb & Hc).
      simpl. rewrite Hb. destruct b as [kvs|cs].
      * exists (Leaf kvs). reflexivity.
      * destruct (IHf cs Hc) as (cs' & E).
        rewrite E. exists (Node cs'). reflexivity.
    + intros cs Hd. simpl in Hd. destruct cs as [|(sep,cid) rest].
      * exists FNil. reflexivity.
      * simpl in Hd. destruct Hd as [Hdc Hdr].
        destruct (IHd cid Hdc) as (c & Ec).
        destruct (IHf rest Hdr) as (r & Er).
        simpl. rewrite Ec, Er. exists (FCons sep c r). reflexivity.
Qed.

Lemma dense_decode :
  forall fuel st id, dense st fuel id ->
  exists t, decode fuel st id = Some t.
Proof.
  intros fuel st id Hd. apply (proj1 (dense_decode_aux fuel st) id Hd).
Qed.

(** Equivalently: whenever the decoder fails, the store was not dense. *)

Lemma decode_none_not_dense :
  forall fuel st id, decode fuel st id = None -> ~ dense st fuel id.
Proof.
  intros fuel st id Hfd Hd.
  destruct (dense_decode fuel st id Hd) as (t & Ht). rewrite Hfd in Ht.
  discriminate.
Qed.

(** ** Reading the recovered index

    [lookup] below is exactly the lookup of [Tree.v], and it is defined on
    the reconstructed tree rather than on the store.  Recovery followed by
    a point lookup therefore matches the specification's lookup
    semantics; [Publish.v] connects the recovered tree to the published
    candidate. *)

(** A decode that visits more fuel never fails if the shorter one
    succeeded.  The two functions are proved together, since each step of
    one calls the other at the same budget. *)

Lemma decode_fuel_mono_aux :
  forall fuel0,
    (forall st id t, decode fuel0 st id = Some t ->
       forall g, fuel0 <= g -> decode g st id = Some t) /\
    (forall st cs r, decf fuel0 st cs = Some r ->
       forall g, fuel0 <= g -> decf g st cs = Some r).
Proof.
  induction fuel0 as [|f IH].
  - split.
    + intros st id t H g Hg. cbn [decode] in H. discriminate H.
    + intros st cs r H g Hg.
      destruct cs as [|(sep,cid) rest]; cbn [decf] in H.
      * inversion H; subst. destruct g; cbn [decf]; reflexivity.
      * discriminate H.
  - destruct IH as [IHd IHf]. split.
    + intros st id t H g Hg.
      destruct g as [|g']; [lia|].
      cbn [decode] in H |- *.
      destruct (sfind id st) as [b|] eqn:E; [|discriminate H].
      destruct b as [kvs|cs].
      * inversion H; subst. reflexivity.
      * destruct (decf f st cs) as [cs'|] eqn:E2; [|discriminate H].
        assert (Hdec : decf g' st cs = Some cs')
          by (apply IHf; [exact E2|lia]).
        rewrite Hdec. inversion H. reflexivity.
    + intros st cs r H g Hg.
      destruct g as [|g']; [lia|].
      destruct cs as [|(sep,cid) rest]; cbn [decf] in H.
      * inversion H; subst. cbn [decf]. reflexivity.
      * cbn [decf] in H |- *.
        destruct (decode f st cid) as [c|] eqn:E3; [|discriminate H].
        destruct (decf f st rest) as [r0|] eqn:E4; [|discriminate H].
        inversion H; subst.
        assert (E3' : decode g' st cid = Some c) by (apply IHd; [exact E3|lia]).
        assert (E4' : decf g' st rest = Some r0) by (apply IHf; [exact E4|lia]).
        rewrite E3', E4'. reflexivity.
Qed.

Lemma decode_fuel_mono :
  forall fuel0 st id t, decode fuel0 st id = Some t ->
  forall g, fuel0 <= g -> decode g st id = Some t.
Proof.
  intros fuel0 st id t H g Hg.
  exact (proj1 (decode_fuel_mono_aux fuel0) st id t H g Hg).
Qed.

(** A store with strictly more fuel decodes the same tree. *)

Corollary decode_fuel_eq :
  forall fuel st id t, decode fuel st id = Some t ->
  forall g, fuel <= g -> decode g st id = Some t.
Proof.
  intros fuel0 st id t H g Hg.
  exact (decode_fuel_mono fuel0 st id t H g Hg).
Qed.

(** ** Recovered lookup *)

(** A point lookup in the recovered tree.  [recovered_lookup] is just
    [Tree.lookup], so the specification's lookup semantics apply to the
    recovered index unchanged. *)
Definition recovered_lookup (t : tree) (k : nat) : option nat :=
  lookup k t.

(** Reading one key after recovery: the tree obtained by decoding the
    store answers exactly as [lookup] on that tree. *)
Lemma recovered_lookup_spec :
  forall fuel st id t k,
    decode fuel st id = Some t ->
    recovered_lookup t k = lookup k t.
Proof. reflexivity. Qed.
