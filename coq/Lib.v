Require Import Coq.Lists.List Coq.Arith.Arith Coq.Arith.PeanoNat
        Coq.Sorting.Sorted Coq.micromega.Lia.
Import ListNotations.

(** * Generic list helpers *)

(** [chunks_fuel fuel size l] splits [l] into consecutive chunks of at
    most [S size] elements; [fuel] bounds the number of chunks. *)

Fixpoint chunks_fuel (A : Type) (fuel size : nat) (l : list A) : list (list A) :=
  match fuel with
  | 0 => []
  | S f =>
    match l with
    | [] => []
    | _ => firstn (S size) l :: chunks_fuel A f size (skipn (S size) l)
    end
  end.

Lemma chunks_fuel_concat :
  forall (A : Type) (fuel size : nat) (l : list A),
    length l <= fuel -> concat (chunks_fuel A fuel size l) = l.
Proof.
  intros A fuel. induction fuel as [|f IH]; intros size l Hlen.
  - destruct l; simpl in *; [reflexivity|lia].
  - destruct l as [|a l']; [reflexivity|].
    simpl. rewrite IH.
    + rewrite firstn_skipn. reflexivity.
    + rewrite skipn_length. apply Nat.le_trans with (length l').
      * apply Nat.le_sub_l.
      * simpl in Hlen. lia.
Qed.

Lemma chunks_fuel_nonempty :
  forall (A : Type) (fuel size : nat) (l : list A),
    l <> [] ->
    forall c, In c (chunks_fuel A fuel size l) -> c <> [].
Proof.
  intros A fuel. induction fuel as [|f IH]; intros size l Hl c Hin.
  - destruct l; contradiction.
  - destruct l as [|a l']; [contradiction|]. simpl in Hin.
    destruct Hin as [Heq|Hin].
    + subst c. intro H. inversion H.
    + change (In c (chunks_fuel A f size (skipn (S size) (a :: l')))) in Hin.
      assert (Hne : skipn (S size) (a :: l') <> []).
      { intro Hb. rewrite Hb in Hin. destruct f; simpl in Hin; contradiction. }
      eapply IH; [exact Hne|exact Hin].
Qed.

Lemma chunks_fuel_len_le :
  forall (A : Type) (fuel size : nat) (l : list A) c,
    In c (chunks_fuel A fuel size l) -> length c <= S size.
Proof.
  intros A fuel. induction fuel as [|f IH]; intros size l c Hin.
  - destruct l; simpl in Hin; contradiction.
  - destruct l as [|a l']; simpl in Hin; [contradiction|].
    destruct Hin as [Heq|Hin].
    + subst c. simpl. rewrite firstn_length. apply le_n_S, Nat.le_min_l.
    + change (In c (chunks_fuel A f size (skipn (S size) (a :: l')))) in Hin.
      apply IH in Hin. exact Hin.
Qed.

Lemma chunks_fuel_length_bound :
  forall (A : Type) (fuel size : nat) (l : list A),
    length l <= fuel -> 0 < length l ->
    length (chunks_fuel A fuel size l) <= length l.
Proof.
  intros A fuel. induction fuel as [|f IH]; intros size l Hlen Hpos.
  - simpl in *; lia.
  - destruct l as [|a l']; [simpl in *; lia|].
    simpl. destruct (skipn (S size) (a :: l')) as [|b r] eqn:E.
    + (* remainder empty: at most one chunk *)
      assert (Hnil : skipn size l' = []).
      { destruct (skipn size l') as [|c s] eqn:E2; [reflexivity|].
        exfalso. rewrite skipn_cons in E. rewrite E2 in E. discriminate. }
      rewrite Hnil. destruct f; simpl in *; lia.
    + (* remainder nonempty: one chunk plus the recursive count *)
      assert (Es : skipn size l' = b :: r).
      { rewrite skipn_cons in E. exact E. }
      assert (Hle : length (b :: r) <= length l').
      { rewrite <- Es. rewrite skipn_length. apply Nat.le_sub_l. }
      simpl in Hlen. assert (Hlen2 : length (b :: r) <= f) by lia.
      assert (Hpos2 : 0 < length (b :: r)) by (simpl; lia).
      pose proof (IH size (b :: r) Hlen2 Hpos2).
      rewrite Es. simpl. lia.
Qed.


(** * Association lists *)

Fixpoint find (k : nat) (l : list (nat * nat)) : option nat :=
  match l with
  | [] => None
  | (k', v) :: rest => if k =? k' then Some v else find k rest
  end.

Lemma find_In :
  forall k l v, find k l = Some v -> In (k, v) l.
Proof.
  intros k l. induction l as [|(k',v') rest IH]; intros v H; simpl in H.
  - discriminate.
  - destruct (k =? k') eqn:E.
    + apply Nat.eqb_eq in E. subst k'. inversion H; subst. left; reflexivity.
    + right; apply IH; assumption.
Qed.

Lemma find_None :
  forall k l, find k l = None -> forall v, ~ In (k, v) l.
Proof.
  intros k l. induction l as [|(k',v') rest IH]; intros H v Hin.
  - contradiction.
  - simpl in H. destruct (k =? k') eqn:E.
    + discriminate.
    + destruct Hin as [Heq|Hin].
      * inversion Heq; subst. rewrite Nat.eqb_refl in E. discriminate.
      * eapply IH; eassumption.
Qed.

Lemma find_in_iff :
  forall k l, (exists v, find k l = Some v) <-> (exists v, In (k, v) l).
Proof.
  intros k l; split.
  - intros [v H]. exists v. apply find_In with (l:=l); assumption.
  - intros [v H]. induction l as [|(k',v') rest IH].
    + contradiction.
    + simpl. destruct (k =? k') eqn:E.
      * exists v'. reflexivity.
      * destruct H as [Heq|Hin].
        -- inversion Heq; subst. rewrite Nat.eqb_refl in E. discriminate.
        -- apply IH; assumption.
Qed.




(** * Sorted pair lists *)

Definition sorted_pairs (l : list (nat * nat)) : Prop :=
  StronglySorted (fun a b => fst a < fst b) l.

Lemma sorted_pairs_nil : sorted_pairs [].
Proof. unfold sorted_pairs. constructor. Qed.

Lemma sorted_pairs_tail :
  forall p l, sorted_pairs (p :: l) -> sorted_pairs l.
Proof.
  intros p l H. unfold sorted_pairs in *. apply StronglySorted_inv in H.
  destruct H; assumption.
Qed.

Lemma sorted_pairs_head :
  forall p l, sorted_pairs (p :: l) ->
  forall q, In q l -> fst p < fst q.
Proof.
  intros p l H q Hq. unfold sorted_pairs in H. apply StronglySorted_inv in H.
  destruct H as (_ & Hfa).
  rewrite (Forall_forall (fun q => fst p < fst q) l) in Hfa.
  apply Hfa; exact Hq.
Qed.

Lemma sorted_pairs_cons :
  forall p l, sorted_pairs l -> (forall q, In q l -> fst p < fst q) ->
  sorted_pairs (p :: l).
Proof.
  intros p l Hs Hlt. unfold sorted_pairs in *. apply SSorted_cons.
  - exact Hs.
  - rewrite (Forall_forall (fun q => fst p < fst q) l). exact Hlt.
Qed.

Lemma sorted_pairs_app_inv :
  forall l1 l2, sorted_pairs (l1 ++ l2) ->
  sorted_pairs l1 /\ sorted_pairs l2.
Proof.
  intros l1. induction l1 as [|p r IH]; intros l2 H.
  - simpl in H. split; [apply sorted_pairs_nil|exact H].
  - simpl in H.
    assert (Ht : sorted_pairs (r ++ l2)) by (apply sorted_pairs_tail in H; exact H).
    apply IH in Ht. destruct Ht as (H1 & H2). split; [|exact H2].
    apply sorted_pairs_cons.
    + exact H1.
    + intros q Hq. apply (sorted_pairs_head p (r ++ l2)); auto.
      apply in_or_app; auto.
Qed.

Lemma sorted_pairs_app_lt :
  forall l1 l2, sorted_pairs (l1 ++ l2) ->
  forall p q, In p l1 -> In q l2 -> fst p < fst q.
Proof.
  intros l1. induction l1 as [|x r IH]; intros l2 H p q Hp Hq.
  - contradiction.
  - simpl in H, Hp.
    assert (Ht : sorted_pairs (r ++ l2)) by (apply sorted_pairs_tail in H; exact H).
    destruct Hp as [->|Hp].
    + apply (sorted_pairs_head p (r ++ l2)); auto. apply in_or_app; auto.
    + eapply IH; eauto.
Qed.

Lemma sorted_pairs_app_intro :
  forall l1 l2,
    sorted_pairs l1 -> sorted_pairs l2 ->
    (forall p q, In p l1 -> In q l2 -> fst p < fst q) ->
    sorted_pairs (l1 ++ l2).
Proof.
  intros l1. induction l1 as [|p r IH]; intros l2 H1 H2 Hpart.
  - simpl. exact H2.
  - simpl. apply sorted_pairs_cons.
    + apply IH.
      * apply sorted_pairs_tail in H1; exact H1.
      * exact H2.
      * intros a b Ha Hb. eapply Hpart; auto. right; auto.
    + intros q Hq. apply in_app_iff in Hq. destruct Hq as [Hq|Hq].
      * apply (sorted_pairs_head p r H1 q Hq).
      * apply Hpart with (p:=p) (q:=q); auto. left; reflexivity.
Qed.

(** Membership in a sorted pair list is unique on keys. *)

Lemma sorted_pairs_key_unique :
  forall l p q, sorted_pairs l -> In p l -> In q l -> fst p = fst q -> p = q.
Proof.
  intros l p. induction l as [|h r IH]; intros q Hs Hp Hq Hk.
  - contradiction.
  - simpl in Hp, Hq.
    destruct Hp as [Heq|Hp]; destruct Hq as [Heq'|Hq].
    + congruence.
    + subst p. exfalso. assert (Hlt := sorted_pairs_head h r Hs q Hq).
      rewrite Hk in Hlt. simpl in Hlt. lia.
    + subst q. exfalso. assert (Hlt := sorted_pairs_head h r Hs p Hp).
      rewrite <- Hk in Hlt. simpl in Hlt. lia.
    + apply IH; auto. apply sorted_pairs_tail with (p:=h); auto.
Qed.

Lemma find_some_value_sorted :
  forall k l v v', sorted_pairs l -> find k l = Some v -> In (k, v') l -> v = v'.
Proof.
  intros k l v v' Hs Hf Hin.
  assert (H1 : In (k, v) l) by (apply find_In with (l:=l); exact Hf).
  assert (Hkey : (k, v) = (k, v'))
    by (apply sorted_pairs_key_unique with (l:=l); auto).
  inversion Hkey. reflexivity.
Qed.

(** * Sorted insertion [assoc_set] *)

Fixpoint assoc_set (k v : nat) (l : list (nat * nat)) : list (nat * nat) :=
  match l with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k =? k' then (k, v) :: rest
    else if k <? k' then (k, v) :: l
    else (k', v') :: assoc_set k v rest
  end.

Lemma assoc_set_in :
  forall k v l p, In p (assoc_set k v l) -> p = (k, v) \/ In p l.
Proof.
  intros k v l. induction l as [|(k',v') rest IH]; intros p H; simpl in H.
  - destruct H as [Heq|[]]. left; symmetry; exact Heq.
  - destruct (k =? k') eqn:E.
    + destruct H as [Heq|H].
      * left; symmetry; exact Heq.
      * right; right; exact H.
    + destruct (k <? k') eqn:E2.
      * (* the new pair is prepended on top of the whole list *)
        destruct H as [Heq|H].
        -- left; symmetry; exact Heq.
        -- right; exact H.
      * (* recurse; the head of the original list is kept *)
        destruct H as [Heq|H].
        -- right; left; exact Heq.
        -- apply IH in H. destruct H as [Heq|H].
           ++ left; exact Heq.
           ++ right; right; exact H.
Qed.


Lemma assoc_set_sorted :
  forall k v l, sorted_pairs l -> sorted_pairs (assoc_set k v l).
Proof.
  intros k v l. induction l as [|(k',v') rest IH]; intros Hs.
  - simpl. apply sorted_pairs_cons; [apply sorted_pairs_nil|].
    intros q Hq; contradiction.
  - simpl. destruct (k =? k') eqn:E.
    + apply Nat.eqb_eq in E. subst k'.
      apply sorted_pairs_cons.
      * apply sorted_pairs_tail with (p:=(k,v')); exact Hs.
      * intros q Hq. pose proof (sorted_pairs_head (k,v') rest Hs q Hq).
        simpl in H. exact H.
    + destruct (k <? k') eqn:E2.
      * apply Nat.ltb_lt in E2.
        apply sorted_pairs_cons.
        -- exact Hs.
        -- intros q Hq. destruct Hq as [Heq|Hq].
           ++ subst q. simpl. exact E2.
           ++ pose proof (sorted_pairs_head (k',v') rest Hs q Hq).
              simpl in *. lia.
      * apply Nat.ltb_ge in E2. apply Nat.eqb_neq in E.
        apply sorted_pairs_cons.
        -- apply IH. apply sorted_pairs_tail with (p:=(k',v')); exact Hs.
        -- intros q Hq. apply assoc_set_in in Hq.
           destruct Hq as [->|Hq].
           ++ simpl. lia.
           ++ pose proof (sorted_pairs_head (k',v') rest Hs q Hq).
              simpl in *. lia.
Qed.

Lemma assoc_set_find_same :
  forall k v l, find k (assoc_set k v l) = Some v.
Proof.
  intros k v l. induction l as [|(k',v') rest IH].
  - simpl. rewrite Nat.eqb_refl. reflexivity.
  - destruct (k =? k') eqn:E.
    + cbn [assoc_set]. rewrite E. cbn [find]. rewrite Nat.eqb_refl. reflexivity.
    + cbn [assoc_set]. rewrite E. cbn [assoc_set].
      destruct (k <? k') eqn:E2.
      * cbn [find]. rewrite Nat.eqb_refl. reflexivity.
      * cbn [find]. rewrite E. apply IH.
Qed.

Lemma assoc_set_find_other :
  forall k v l k2, k <> k2 ->
    find k2 (assoc_set k v l) = find k2 l.
Proof.
  intros k v l. induction l as [|(k',v') rest IH]; intros k2 Hne.
  - cbn [assoc_set]. cbn [find].
    destruct (k2 =? k) eqn:E.
    + exfalso. apply Hne. apply Nat.eqb_eq in E. congruence.
    + reflexivity.
  - cbn [assoc_set]. destruct (k =? k') eqn:E.
    + apply Nat.eqb_eq in E. subst k'.
      cbn [find]. destruct (k2 =? k) eqn:E2.
      * exfalso. apply Hne. apply Nat.eqb_eq in E2. congruence.
      * reflexivity.
    + destruct (k <? k') eqn:E2.
      * cbn [find]. destruct (k2 =? k) eqn:E3.
        -- exfalso. apply Hne. apply Nat.eqb_eq in E3. congruence.
        -- cbn [find]. reflexivity.
      * cbn [find]. destruct (k2 =? k') eqn:E3.
        -- reflexivity.
        -- apply IH; assumption.
Qed.



(** Chunking into pairs is [chunks_fuel A (length l) 1 l]; the generic
    lemmas above (concat, non-emptiness, size and count bounds) apply
    directly. *)

Definition pair_chunks (A : Type) (l : list A) : list (list A) :=
  chunks_fuel A (length l) 1 l.

Lemma pair_chunks_concat :
  forall (A : Type) (l : list A), concat (pair_chunks A l) = l.
Proof.
  intros A l. apply chunks_fuel_concat. apply Nat.le_refl.
Qed.

Lemma pair_chunks_nonempty :
  forall (A : Type) (l : list A), l <> [] ->
  forall c, In c (pair_chunks A l) -> c <> [].
Proof. intros A l. apply chunks_fuel_nonempty. Qed.

Lemma pair_chunks_size_le :
  forall (A : Type) (l : list A) c,
    In c (pair_chunks A l) -> length c <= 2.
Proof. intros A l c. apply chunks_fuel_len_le. Qed.

Lemma pair_chunks_count_le :
  forall (A : Type) (l : list A), 0 < length l ->
    length (pair_chunks A l) <= length l.
Proof.
  intros A l. apply chunks_fuel_length_bound. apply Nat.le_refl.
Qed.

Lemma sorted_prefix_lt :
  forall l n p q,
    sorted_pairs l -> In p (firstn n l) -> In q (skipn n l) ->
    fst p < fst q.
Proof.
  intros l n p q Hs Hp Hq.
  eapply sorted_pairs_app_lt; [|exact Hp|exact Hq].
  rewrite firstn_skipn. exact Hs.
Qed.

Lemma pair_chunks_cons_concat :
  forall (A : Type) (l : list A) c,
    In c (pair_chunks A l) -> concat (pair_chunks A l) = l.
Proof. intros. apply pair_chunks_concat. Qed.


(** * Heads of non-empty chunks of a sorted concatenation *)

Definition head_or (l : list (nat * nat)) (d : nat) : nat :=
  match l with [] => d | (k, _) :: _ => k end.

Lemma head_or_hd :
  forall l d, l <> [] -> head_or l d = fst (hd (d, d) l).
Proof.
  intros l d H. destruct l as [|p r]; [contradiction|reflexivity].
Qed.

Lemma concat_flat_map :
  forall (A : Type) (lss : list (list A)),
    concat lss = flat_map (fun x => x) lss.
Proof.
  intros A lss. induction lss as [|c rest IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma in_concat_iff :
  forall (A : Type) (x : A) (lss : list (list A)),
    In x (concat lss) <-> exists l, In l lss /\ In x l.
Proof.
  intros A x lss. rewrite concat_flat_map. apply in_flat_map.
Qed.

Lemma hd_in :
  forall (A : Type) (l : list A) d, l <> [] -> In (hd d l) l.
Proof.
  intros A l d H. destruct l as [|x r]; [contradiction|left; reflexivity].
Qed.

(** The first keys of consecutive chunks are strictly increasing if the
    chunks are non-empty and their concatenation is strictly sorted.  A
    simpler sufficient form: each element of a later chunk is greater
    than the head of an earlier chunk. *)

Lemma sorted_concat_heads_map :
  forall lss,
    Forall (fun l => l <> []) lss ->
    sorted_pairs (concat lss) ->
    StronglySorted (fun a b => a < b)
      (map (fun l => head_or l 0) lss).
Proof.
  intros lss. induction lss as [|c rest IH]; intros Hne Hs.
  - simpl. constructor.
  - simpl in Hne. inversion Hne as [|x l' Hc Hne']; subst x.
    destruct c as [|p cr]; [contradiction|].
    change (sorted_pairs ((p :: cr) ++ concat rest)) in Hs.
    assert (Hrest : sorted_pairs (concat rest)).
    { apply sorted_pairs_app_inv in Hs. destruct Hs; assumption. }
    assert (Hne_rest : Forall (fun l => l <> []) rest) by exact Hne'.
    pose proof (IH Hne_rest Hrest) as HIH.
    simpl.
    apply SSorted_cons.
    + exact HIH.
    + rewrite (Forall_forall (fun q => head_or (p :: cr) 0 < q)
                (map (fun l => head_or l 0) rest)).
      intros q Hq. rewrite in_map_iff in Hq. destruct Hq as (l & Hl & Hin).
      subst q.
      pose proof (proj1 (Forall_forall (fun l => l <> []) rest) Hne_rest
                    l Hin) as Hne_l.
      rewrite (head_or_hd l 0 Hne_l).
      simpl.
      apply sorted_pairs_app_lt with (l1 := p :: cr) (l2 := concat rest).
      * exact Hs.
      * left; reflexivity.
      * apply in_concat_iff. exists l; split; [exact Hin | apply hd_in; exact Hne_l].
Qed.

(** Generic fact: in a strictly sorted list of naturals, earlier
    positions hold smaller values. *)

Lemma ssorted_nth_lt :
  forall (xs : list nat) a b,
    StronglySorted lt xs -> a < b -> b < length xs ->
    nth a xs 0 < nth b xs 0.
Proof.
  induction xs as [|x r IH]; intros a b Hss Hab Hb.
  - simpl in Hb. lia.
  - inversion Hss as [|y l Hr Hfa]; subst.
    destruct a; destruct b.
    + lia.
    + simpl. simpl in Hb.
      assert (Hin : In (nth b r 0) r) by (apply nth_In; lia).
      specialize (proj1 (Forall_forall (lt x) r) Hfa (nth b r 0) Hin) as Hlt.
      destruct (nth b r 0) eqn:E; simpl in *; lia.
    + lia.
    + simpl. apply IH; [exact Hr|lia|simpl in Hb; lia].
Qed.

Lemma nth_map_head_or :
  forall (lss : list (list (nat * nat))) a,
    nth a (map (fun l => head_or l 0) lss) 0
    = head_or (nth a lss []) 0.
Proof.
  induction lss as [|c r IH]; intros a.
  - destruct a; reflexivity.
  - destruct a; simpl.
    + destruct c as [|p cr]; reflexivity.
    + apply IH.
Qed.

Lemma sorted_concat_heads_nth :
  forall lss,
    Forall (fun l => l <> []) lss ->
    sorted_pairs (concat lss) ->
    forall a b, a < length lss -> b < length lss -> a < b ->
    head_or (nth a lss []) 0 < head_or (nth b lss []) 0.
Proof.
  intros lss Hne Hs a b Ha Hb Hab.
  pose proof (sorted_concat_heads_map lss Hne Hs) as H.
  rewrite <- (map_length (fun l => head_or l 0)) in Ha, Hb.
  rewrite <- (nth_map_head_or lss a), <- (nth_map_head_or lss b).
  eapply ssorted_nth_lt; [exact H|exact Hab|exact Hb].
Qed.
