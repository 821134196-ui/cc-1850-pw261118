Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
        Coq.micromega.Lia.
Require Import Coq.Sorting.Sorted.
Require Import Lib Tree Decode.
Import ListNotations.

(** * Candidate-root publication and crash recovery

    This file models the publication strategy used by the executable
    checker: page-at-a-time writes followed by a single atomic root
    switch (no write-ahead log).

    Vocabulary:
      - [st0]      the durable store before the update (the old index),
      - [old_root] the old root id,
      - [writes]   the pages the update appends to the store, in the
                   order in which the storage layer makes them durable,
      - [new_root] the candidate root id, published last.

    The model covers copy-on-write sharing: the candidate root's closure
    may reference both freshly written pages ([writes]) and pages that
    were already durable ([st0]).  The freshness hypothesis says a page
    id is written at most once; it is what rules out a new page ever
    shadowing or overwriting an old one. *)

Definition write_seq := list (nat * pbody).

(** ** How a write sequence lands in the store *)

Definition apply_writes (st : store) (ws : write_seq) : store := st ++ ws.

Lemma sfind_app :
  forall id st1 st2,
    sfind id (st1 ++ st2) =
    match sfind id st1 with
    | Some b => Some b
    | None => sfind id st2
    end.
Proof.
  intros id st1. induction st1 as [|(id', b') rest IH]; intros st2.
  - reflexivity.
  - simpl. destruct (id =? id') eqn:E.
    + reflexivity.
    + apply IH.
Qed.

(** A store [st2] extends [st1] when every page readable in [st1] is
    readable in [st2] with the same body. *)

Definition extends (st1 st2 : store) : Prop :=
  forall id b, sfind id st1 = Some b -> sfind id st2 = Some b.

Lemma extends_refl : forall st, extends st st.
Proof. intros st id b H. exact H. Qed.

Lemma extends_trans :
  forall st1 st2 st3, extends st1 st2 -> extends st2 st3 -> extends st1 st3.
Proof. intros st1 st2 st3 H12 H23 id b H. apply H23. apply H12. exact H. Qed.

Lemma extends_app_l : forall st ws, extends st (st ++ ws).
Proof.
  intros st ws id b H. rewrite sfind_app. rewrite H. reflexivity.
Qed.

Lemma extends_firstn : forall st ws n, extends st (st ++ firstn n ws).
Proof. intros. apply extends_app_l. Qed.

(** ** Lookup transfer and decoding *)

(** Density only inspects the bodies at ids it reaches; if two stores
    agree on the body of every id the first one can resolve, they agree
    on decodability. *)

Lemma dense_lookup_transfer :
  forall fuel stA stB,
    (forall id b, sfind id stA = Some b -> sfind id stB = Some b) ->
    (forall id, dense stA fuel id -> dense stB fuel id) /\
    (forall cs, dense_f stA fuel cs -> dense_f stB fuel cs).
Proof.
  intros fuel. induction fuel as [|f IH]; intros stA stB Hagree.
  - split.
    + intros id Hd. exact Hd.
    + intros cs Hd. exact Hd.
  - destruct (IH stA stB Hagree) as [IHd IHf]. split.
    + intros id Hd. cbn [dense] in Hd. cbn [dense].
      destruct Hd as (b & Hb & Hc).
      exists b. split; [apply Hagree; exact Hb|].
      destruct b as [kvs|cs]; [exact I|].
      apply IHf. exact Hc.
    + intros cs Hd. cbn [dense_f] in Hd. cbn [dense_f].
      destruct cs as [|(sep,cid) rest].
      * exact I.
      * destruct Hd as [Hdc Hdr]. split.
        -- apply IHd. exact Hdc.
        -- apply IHf. exact Hdr.
Qed.

(** The decoder result is preserved by any store extension. *)

(** The value of [decode] at successor budget is a case analysis on the
    body found at the root id; this equation is convenient for rewriting
    without ever unfolding the whole decoder. *)

Lemma decode_S :
  forall f st id r,
  decode (S f) st id = r <->
  match sfind id st with
  | None => r = None
  | Some (BLeaf kvs) => r = Some (Leaf kvs)
  | Some (BNode cs) =>
      match decf f st cs with
      | Some cs' => r = Some (Node cs')
      | None => r = None
      end
  end.
Proof.
  intros f st id r. cbn [decode].
  destruct (sfind id st) as [b|].
  - destruct b as [kvs|cs].
    + cbn [decode]. cbn. split; intros H; symmetry; exact H.
    + cbn [decode]. cbn. destruct (decf f st cs); split; intros H; symmetry; exact H.
  - cbn [decode]. cbn. split; intros H; symmetry; exact H.
Qed.

Lemma decf_S_cons :
  forall f st sep cid rest r,
  decf (S f) st ((sep, cid) :: rest) = r <->
  match decode f st cid with
  | None => r = None
  | Some c =>
    match decf f st rest with
    | None => r = None
    | Some rest' => r = Some (FCons sep c rest')
    end
  end.
Proof.
  intros f st sep cid rest r. cbn [decf].
  destruct (decode f st cid) as [c|].
  - destruct (decf f st rest) as [rr|].
    + cbn. split; intros H; symmetry; exact H.
    + cbn. split; intros H; symmetry; exact H.
  - cbn. split; intros H; symmetry; exact H.
Qed.

Lemma decode_extends_aux :
  forall fuel st1,
    (forall id t, decode fuel st1 id = Some t ->
      forall st2, extends st1 st2 -> decode fuel st2 id = Some t) /\
    (forall cs r, decf fuel st1 cs = Some r ->
      forall st2, extends st1 st2 -> decf fuel st2 cs = Some r).
Proof.
  intros fuel. induction fuel as [|f IH]; intros st1.
  - split.
    + intros id t H st2 Hext. cbn [decode] in H. discriminate H.
    + intros cs r H st2 Hext. destruct cs as [|(sep,cid) rest].
      * cbn [decf] in H. inversion H. cbn [decf]. reflexivity.
      * cbn [decf] in H. discriminate H.
  - destruct (IH st1) as [IHd IHf]. split.
    + intros id t H st2 Hext.
      assert (HS := decode_S f st1 id (Some t)).
      destruct (sfind id st1) as [b|] eqn:E.
      * assert (Hb : sfind id st2 = Some b) by (apply Hext; exact E).
        destruct b as [kvs|cs].
        -- cbn [decode]. rewrite Hb.
           apply (proj1 HS) in H. cbn in H. symmetry. exact H.
        -- destruct (decf f st1 cs) as [cs'|] eqn:E2.
           ++ assert (E2' : decf f st2 cs = Some cs') by (apply IHf; assumption).
              cbn [decode]. rewrite Hb, E2'.
              apply (proj1 HS) in H. cbn in H. symmetry. exact H.
           ++ cbn [decode]. exfalso.
              apply (proj1 HS) in H. cbn in H. discriminate H.
      * cbn [decode]. exfalso.
        apply (proj1 HS) in H. cbn in H. discriminate H.
    + intros cs r H st2 Hext. destruct cs as [|(sep,cid) rest].
      * cbn [decf] in H. inversion H. cbn [decf]. reflexivity.
      * assert (HS := decf_S_cons f st1 sep cid rest (Some r)).
        destruct (decode f st1 cid) as [c|] eqn:E.
        -- destruct (decf f st1 rest) as [r'|] eqn:E2.
           ++ assert (Ec : decode f st2 cid = Some c) by (apply IHd; assumption).
              assert (Er : decf f st2 rest = Some r') by (apply IHf; assumption).
              cbn [decf]. rewrite Ec, Er.
              apply (proj1 HS) in H. cbn in H. symmetry. exact H.
           ++ cbn [decf]. exfalso.
              apply (proj1 HS) in H. cbn in H. discriminate H.
        -- cbn [decf]. exfalso.
           apply (proj1 HS) in H. cbn in H. discriminate H.
Qed.

Corollary decode_extends :
  forall fuel st1 id t,
    decode fuel st1 id = Some t ->
    forall st2, extends st1 st2 -> decode fuel st2 id = Some t.
Proof. intros. apply (proj1 (decode_extends_aux fuel st1)); assumption. Qed.

(** ** Update protocol and the crash model

    An update is described by the durable store before it starts, the
    old and candidate root ids, and the ordered page writes.  A crash is
    a cut [n] in the write sequence plus a flag saying whether the root
    switch had already happened.  A root switch may only happen after
    every new page write is durable; [legal_crash] enforces exactly
    that, which is the ordering rule of candidate-root switching. *)

Record update := {
  st0      : store;
  old_root : nat;
  writes   : write_seq;
  new_root : nat;
  old_fuel : nat;
  new_fuel : nat
}.

Record crash := {
  cut     : nat;       (* how many page writes became durable *)
  crossed : bool       (* whether the root switch became visible *)
}.

Definition store_at (u : update) (n : nat) : store :=
  st0 u ++ firstn n (writes u).

Definition legal_crash (u : update) (c : crash) : Prop :=
  crossed c = true -> cut c = length (writes u).

Definition recover_store (u : update) (c : crash) : store :=
  store_at u (cut c).

Definition recover_root (u : update) (c : crash) : nat :=
  if crossed c then new_root u else old_root u.

Definition recover_fuel (u : update) (c : crash) : nat :=
  if crossed c then new_fuel u else old_fuel u.

(** The update is well formed when the old index was durable, the
    candidate root's closure is complete across the old store and the
    new writes, and new page ids never collide with old ones. *)

Record well_formed_update (u : update) : Prop := {
  wfu_old :
    exists t, decode (old_fuel u) (st0 u) (old_root u) = Some t;
  wfu_dense_old : dense (st0 u) (old_fuel u) (old_root u);
  wfu_candidate :
    dense (writes u ++ st0 u) (new_fuel u) (new_root u);
  wfu_fresh :
    forall id b, sfind id (writes u) = Some b -> sfind id (st0 u) = None
}.

(** ** Publish phase: the candidate store is complete *)

(** New page ids are disjoint from old page ids. *)

Lemma fresh_disjoint :
  forall u, well_formed_update u ->
  forall id b, sfind id (st0 u) = Some b -> sfind id (writes u) = None.
Proof.
  intros u [H1 H2 H3 H4] id b H.
  destruct (sfind id (writes u)) as [b'|] eqn:E; [|reflexivity].
  exfalso. pose proof (H4 id b' E). rewrite H in H0. discriminate.
Qed.

(** After publication the durable store is the old store with the new
    writes appended; the order in which the two stores are combined is
    irrelevant for every page id. *)

Lemma published_lookup :
  forall u, well_formed_update u ->
  forall id b, sfind id (writes u ++ st0 u) = Some b ->
               sfind id (st0 u ++ writes u) = Some b.
Proof.
  intros u Hwf id b H.
  rewrite sfind_app in H.
  destruct (sfind id (writes u)) as [b'|] eqn:E.
  - inversion H; subst b.
    rewrite sfind_app.
    pose proof (wfu_fresh u Hwf id b' E) as Hnone.
    rewrite Hnone. exact E.
  - rewrite sfind_app. rewrite H. reflexivity.
Qed.

Theorem published_dense :
  forall u, well_formed_update u ->
  dense (st0 u ++ writes u) (new_fuel u) (new_root u).
Proof.
  intros u Hwf.
  assert (Htr := dense_lookup_transfer (new_fuel u) (writes u ++ st0 u)
                     (st0 u ++ writes u)).
  assert (Hagree : forall id b,
            sfind id (writes u ++ st0 u) = Some b ->
            sfind id (st0 u ++ writes u) = Some b)
    by (intros id b H; apply published_lookup; assumption).
  apply (proj1 (Htr Hagree)).
  apply (wfu_candidate u Hwf).
Qed.

Theorem published_recover :
  forall u, well_formed_update u ->
  exists t, decode (new_fuel u) (st0 u ++ writes u) (new_root u) = Some t.
Proof.
  intros u Hwf.
  apply dense_decode. apply published_dense. exact Hwf.
Qed.

(** ** Crash before the root switch: the old index is unaffected *)

Corollary old_root_after_cut :
  forall u n t,
    decode (old_fuel u) (st0 u) (old_root u) = Some t ->
    decode (old_fuel u) (store_at u n) (old_root u) = Some t.
Proof.
  intros u n t H. apply decode_extends with (st1 := st0 u); [exact H|].
  unfold store_at. apply extends_firstn.
Qed.

(** A reader that captured the old root at any moment of the update sees
    exactly the old tree: pages are append-only and never rewritten, so
    the decoded key/value sequence is stable.  In particular, the reader
    cannot observe a mix of old and new pages. *)

Corollary reader_old_snapshot :
  forall u (r1 r2 : nat) t1,
    well_formed_update u ->
    decode (old_fuel u) (st0 u) (old_root u) = Some t1 ->
    (forall t2, decode (old_fuel u) (store_at u r1) (old_root u) = Some t2 ->
                t2 = t1) /\
    (decode (old_fuel u) (store_at u r2) (old_root u) = Some t1).
Proof.
  intros u r1 r2 t1 Hwf H.
  split.
  - intros t2 H2.
    pose proof (old_root_after_cut u r1 t1 H) as H1.
    rewrite H1 in H2. inversion H2. reflexivity.
  - apply old_root_after_cut. exact H.
Qed.

(** ** Every legal crash recovers a complete index *)

Theorem crash_recovery_sound :
  forall u c,
    well_formed_update u ->
    legal_crash u c ->
    (crossed c = false ->
       exists t, decode (old_fuel u) (recover_store u c) (old_root u) = Some t) /\
    (crossed c = true ->
       exists t, decode (new_fuel u) (recover_store u c) (new_root u) = Some t).
Proof.
  intros u c Hwf Hlegal. split.
  - (* the switch was not reached: the old root is complete in [st0] and
       page writes only extend the store *)
    intros Hpre. unfold recover_store, store_at.
    destruct (wfu_old u Hwf) as (t & Ht). exists t.
    apply decode_extends with (st1 := st0 u); [exact Ht|].
    apply extends_firstn.
  - (* the switch was reached: [legal_crash] forces every write durable,
       so the store is exactly [st0 ++ writes] *)
    intros Hpost. unfold recover_store, store_at.
    assert (Hcut : cut c = length (writes u)) by (apply Hlegal; exact Hpost).
    rewrite Hcut, firstn_all. unfold store_at.
    apply published_recover. exact Hwf.
Qed.
