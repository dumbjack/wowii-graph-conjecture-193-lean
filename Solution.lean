/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Multiset.Sort

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture193

open SimpleGraph

/-! ### 18-vertex counterexample -/

private def nbrList (u : Fin 18) : List (Fin 18) :=
  match u.val with
  | 0 => [1, 7, 16]
  | 1 => [0, 2, 7]
  | 2 => [1, 3]
  | 3 => [2, 4, 5]
  | 4 => [3, 5, 17]
  | 5 => [3, 4, 6]
  | 6 => [5, 7]
  | 7 => [0, 1, 6]
  | 8 => [9, 15, 16]
  | 9 => [8, 10, 15]
  | 10 => [9, 11]
  | 11 => [10, 12, 13]
  | 12 => [11, 13, 17]
  | 13 => [11, 12, 14]
  | 14 => [13, 15]
  | 15 => [8, 9, 14]
  | 16 => [0, 8]
  | _ => [4, 12]

private def counterAdjBool (u v : Fin 18) : Bool :=
  (nbrList u).contains v

private def counterAdj (u v : Fin 18) : Prop :=
  counterAdjBool u v = true

private instance : DecidableRel counterAdj :=
  fun u v => inferInstanceAs (Decidable (counterAdjBool u v = true))

private lemma counterAdj_symm : Std.Symm counterAdj :=
  ⟨by decide⟩

private lemma counterAdj_loopless : Std.Irrefl counterAdj :=
  ⟨by decide⟩

private def counterGraph : SimpleGraph (Fin 18) where
  Adj := counterAdj
  symm := counterAdj_symm
  loopless := counterAdj_loopless

private instance : DecidableRel counterGraph.Adj :=
  inferInstanceAs (DecidableRel counterAdj)

private lemma mem_nbrList_of_adj {u v : Fin 18} (h : counterGraph.Adj u v) :
    v ∈ nbrList u := by
  have h1 : ∀ a b : Fin 18, counterAdjBool a b = true → b ∈ nbrList a := by decide
  exact h1 u v h

/-! ### Connectedness -/

private def parent0 (u : Fin 18) : Fin 18 :=
  match u.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 0
  | 8 => 16
  | 9 => 8
  | 10 => 9
  | 11 => 10
  | 12 => 11
  | 13 => 12
  | 14 => 13
  | 15 => 8
  | 16 => 0
  | _ => 4

private def depth0 (u : Fin 18) : ℕ :=
  match u.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 7
  | 14 => 8
  | 15 => 3
  | 16 => 1
  | _ => 5

private lemma parent0_spec :
    ∀ u : Fin 18, u ≠ 0 → counterAdjBool u (parent0 u) = true ∧ depth0 (parent0 u) < depth0 u := by
  decide

private lemma reachable_zero : ∀ k : ℕ, ∀ u : Fin 18, depth0 u ≤ k → counterGraph.Reachable u 0
  | 0, u, h => by
    have hu : u = 0 := by
      have h0 : ∀ v : Fin 18, depth0 v ≤ 0 → v = 0 := by decide
      exact h0 u h
    subst hu
    exact Reachable.refl 0
  | k + 1, u, h => by
    by_cases hu : u = 0
    · subst hu; exact Reachable.refl 0
    · have ⟨hadj, hlt⟩ := parent0_spec u hu
      have hadj' : counterGraph.Adj u (parent0 u) := hadj
      exact hadj'.reachable.trans (reachable_zero k (parent0 u) (by omega))

private lemma counterGraph_connected : counterGraph.Connected := by
  refine ⟨fun u v => ?_⟩
  have hu := reachable_zero 8 u (by revert u; decide)
  have hv := reachable_zero 8 v (by revert v; decide)
  exact hu.trans hv.symm

/-! ### Local independence number `indepNeighborsCard = 2` everywhere -/

private def indepPair (v : Fin 18) : Fin 18 × Fin 18 :=
  match v.val with
  | 0 => (1, 16)
  | 1 => (0, 2)
  | 2 => (1, 3)
  | 3 => (2, 4)
  | 4 => (3, 17)
  | 5 => (3, 6)
  | 6 => (5, 7)
  | 7 => (0, 6)
  | 8 => (9, 16)
  | 9 => (8, 10)
  | 10 => (9, 11)
  | 11 => (10, 12)
  | 12 => (11, 17)
  | 13 => (11, 14)
  | 14 => (13, 15)
  | 15 => (8, 14)
  | 16 => (0, 8)
  | _ => (4, 12)

private lemma indepPair_spec :
    ∀ v : Fin 18,
      let p := indepPair v
      counterAdjBool v p.1 = true ∧ counterAdjBool v p.2 = true ∧
        p.1 ≠ p.2 ∧ counterAdjBool p.1 p.2 = false := by
  decide

private lemma no_three_indep_nbrs_bool :
    ∀ v : Fin 18,
      (nbrList v).all (fun a =>
        (nbrList v).all (fun b =>
          (nbrList v).all (fun c =>
            (a == b) || (a == c) || (b == c) ||
              counterAdjBool a b || counterAdjBool a c || counterAdjBool b c))) = true := by
  decide

private lemma no_three_indep_nbrs (v a b c : Fin 18)
    (ha : a ∈ nbrList v) (hb : b ∈ nbrList v) (hc : c ∈ nbrList v)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    counterAdjBool a b = true ∨ counterAdjBool a c = true ∨ counterAdjBool b c = true := by
  have h1 := List.all_eq_true.mp (no_three_indep_nbrs_bool v) a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have h3 := List.all_eq_true.mp h2 c hc
  simp only [Bool.or_eq_true, beq_iff_eq, hab, hac, hbc, false_or] at h3
  rcases h3 with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private lemma indepNeighborsCard_eq_two (v : Fin 18) :
    indepNeighborsCard counterGraph v = 2 := by
  unfold indepNeighborsCard SimpleGraph.indepNum
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      simp [SimpleGraph.IsIndepSet]
    · rintro n ⟨s, hs⟩
      by_contra hgt
      have h3 : 2 < s.card := by
        have := hs.card_eq
        omega
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h3
      have hxv : x.val ∈ nbrList v := mem_nbrList_of_adj x.prop
      have hyv : y.val ∈ nbrList v := mem_nbrList_of_adj y.prop
      have hzv : z.val ∈ nbrList v := mem_nbrList_of_adj z.prop
      have hxy' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      have hxz' : x.val ≠ z.val := fun h => hxz (Subtype.ext h)
      have hyz' : y.val ≠ z.val := fun h => hyz (Subtype.ext h)
      rcases no_three_indep_nbrs v x.val y.val z.val hxv hyv hzv hxy' hxz' hyz' with h | h | h
      · exact hs.isIndepSet (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy h
      · exact hs.isIndepSet (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hz) hxz h
      · exact hs.isIndepSet (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) hyz h
  · refine le_csSup ⟨18, fun n ⟨s, hs⟩ => ?_⟩ ?_
    · calc n = s.card := hs.card_eq.symm
        _ ≤ Fintype.card (counterGraph.neighborSet v) := s.card_le_univ
        _ ≤ Fintype.card (Fin 18) := Fintype.card_subtype_le _
        _ = 18 := Fintype.card_fin 18
    · have ⟨ha, hb, hne, hna⟩ := indepPair_spec v
      let a : counterGraph.neighborSet v := ⟨(indepPair v).1, ha⟩
      let b : counterGraph.neighborSet v := ⟨(indepPair v).2, hb⟩
      have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
      refine ⟨{a, b}, ?_, Finset.card_pair hab⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · intro hadj
        have : counterAdjBool (indepPair v).1 (indepPair v).2 = true := hadj
        rw [hna] at this
        exact Bool.false_ne_true this
      · intro hadj
        have : counterAdjBool (indepPair v).1 (indepPair v).2 = true :=
          (counterGraph.adj_comm _ _).mp hadj
        rw [hna] at this
        exact Bool.false_ne_true this
      · exact absurd rfl hxy

/-! ### Non-existence of a Hamiltonian path -/

private def canFinishInHalf (lo hi target : ℕ) (u : Fin 18) (visited : List (Fin 18)) : ℕ → Bool
  | 0 => u.val == target
  | k + 1 =>
    (nbrList u).any fun w =>
      decide (lo ≤ w.val ∧ w.val < hi) && !(visited.contains w) &&
        canFinishInHalf lo hi target w (w :: visited) k

private lemma canFinishInHalf_of_chain (lo hi target : ℕ) :
    ∀ (k : ℕ) (u : Fin 18) (rest visited : List (Fin 18)),
      rest.length = k →
      (u :: rest).Nodup →
      (u :: rest).IsChain (fun a b => counterGraph.Adj a b) →
      (∀ x ∈ u :: rest, lo ≤ x.val ∧ x.val < hi) →
      (∀ x ∈ rest, x ∉ visited) →
      ((u :: rest).getLast (List.cons_ne_nil u rest)).val = target →
      canFinishInHalf lo hi target u (u :: visited) k = true
  | 0, u, rest, visited, hlen, _, _, _, _, hlast => by
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp [canFinishInHalf, hlast]
    | cons _ _ => simp at hlen
  | k + 1, u, rest, visited, hlen, hnodup, hchain, hrange, hvis, hlast => by
    cases rest with
    | nil => simp at hlen
    | cons w tail =>
      simp only [canFinishInHalf, List.any_eq_true]
      have hadj : counterGraph.Adj u w := (List.isChain_cons_cons.mp hchain).1
      have hw_mem : w ∈ nbrList u := mem_nbrList_of_adj hadj
      have hwu : w ≠ u := by
        intro heq
        subst heq
        exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_self ..)
      have hw_range : lo ≤ w.val ∧ w.val < hi := hrange w (by simp)
      have hw_not_vis : w ∉ u :: visited := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hwu rfl
        · exact hvis w (by simp) hmem
      refine ⟨w, hw_mem, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      have hw_not_contains : (u :: visited).contains w = false :=
        Bool.eq_false_iff.mpr (by simpa [List.contains_iff_mem] using hw_not_vis)
      refine ⟨⟨hw_range, hw_not_contains⟩, ?_⟩
      apply canFinishInHalf_of_chain lo hi target k w tail (u :: visited)
      · simpa using hlen
      · exact (List.nodup_cons.mp hnodup).2
      · exact (List.isChain_cons_cons.mp hchain).2
      · intro x hx; exact hrange x (List.mem_cons_of_mem u hx)
      · intro x hx hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem w hx)
        · exact hvis x (List.mem_cons_of_mem w hx) hmem
      · simpa [List.getLast_cons (List.cons_ne_nil w tail)] using hlast

private lemma canFinish_copy1_false :
    canFinishInHalf 0 8 4 0 [0] 7 = false := by
  decide

private lemma canFinish_copy2_false :
    canFinishInHalf 8 16 12 8 [8] 7 = false := by
  decide

private lemma no_half_ham_path (lo hi start target : ℕ)
    (hstart : start < 18) (htarget : target < 18)
    (hfalse : canFinishInHalf lo hi target ⟨start, hstart⟩ [⟨start, hstart⟩] 7 = false)
    (M : List (Fin 18))
    (hlen : M.length = 8)
    (hnodup : M.Nodup)
    (hchain : M.IsChain (fun a b => counterGraph.Adj a b))
    (hrange : ∀ x ∈ M, lo ≤ x.val ∧ x.val < hi)
    (hhead : M.head? = some ⟨start, hstart⟩)
    (hlast : M.getLast? = some ⟨target, htarget⟩) : False := by
  cases M with
  | nil => simp at hlen
  | cons u rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlast' : ((⟨start, hstart⟩ :: rest).getLast (List.cons_ne_nil _ rest)).val = target := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ rest)] at hlast
      have := Option.some.inj hlast
      exact congrArg Fin.val this
    have htrue := canFinishInHalf_of_chain lo hi target 7 ⟨start, hstart⟩ rest []
      (by simpa using hlen) hnodup hchain hrange (fun _ _ h => List.not_mem_nil h) hlast'
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue

private lemma isChain_adj_support :
    ∀ {a b : Fin 18} (p : counterGraph.Walk a b),
      p.support.IsChain (fun u v => counterGraph.Adj u v)
  | _, _, .nil => by simp
  | _, _, .cons h q => by
    rw [Walk.support_cons]
    cases q with
    | nil => simp [h]
    | cons h2 q2 =>
      rw [Walk.support_cons]
      exact List.isChain_cons_cons.mpr ⟨h, by rw [← Walk.support_cons]; exact isChain_adj_support (.cons h2 q2)⟩

private lemma no_cross_edge (u v : Fin 18) (h : counterGraph.Adj u v)
    (hu : u.val < 16) (hv : v.val < 16) :
    (u.val < 8 ↔ v.val < 8) := by
  have h1 : ∀ a b : Fin 18, counterAdjBool a b = true → a.val < 16 → b.val < 16 →
      (a.val < 8 ↔ b.val < 8) := by decide
  exact h1 u v h hu hv

private lemma chain_same_half :
    ∀ (L : List (Fin 18)),
      L.IsChain (fun u v => counterGraph.Adj u v) →
      (∀ x ∈ L, x.val < 16) →
      ∀ u ∈ L, ∀ v ∈ L, (u.val < 8 ↔ v.val < 8)
  | [], _, _, u, hu, _, _ => by simp at hu
  | [x], _, _, u, hu, v, hv => by
    simp only [List.mem_singleton] at hu hv
    subst hu; subst hv; rfl
  | x :: y :: rest, hchain, hlt, u, hu, v, hv => by
    obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp hchain
    have hx16 : x.val < 16 := hlt x (by simp)
    have hy16 : y.val < 16 := hlt y (by simp)
    have hxy_half : x.val < 8 ↔ y.val < 8 := no_cross_edge x y hxy hx16 hy16
    have ih := chain_same_half (y :: rest) htail (fun z hz => hlt z (List.mem_cons_of_mem x hz))
    rcases List.mem_cons.mp hu with hux | hu'
    · subst hux
      rcases List.mem_cons.mp hv with hvx | hv'
      · subst hvx; rfl
      · exact hxy_half.trans (ih y (List.mem_cons_self ..) v hv')
    · rcases List.mem_cons.mp hv with hvx | hv'
      · subst hvx
        exact (ih u hu' y (List.mem_cons_self ..)).trans hxy_half.symm
      · exact ih u hu' v hv'

private lemma adj_16_iff (u : Fin 18) : counterGraph.Adj 16 u ↔ u = 0 ∨ u = 8 := by
  revert u; decide

private lemma adj_17_iff (u : Fin 18) : counterGraph.Adj 17 u ↔ u = 4 ∨ u = 12 := by
  revert u; decide

private lemma nodup_getElem_inj {L : List (Fin 18)} (h : L.Nodup)
    {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (heq : L[a]'ha = L[b]'hb) : a = b := by
  have hinj := List.nodup_iff_injective_getElem.mp h
  have hfin : (⟨a, ha⟩ : Fin L.length) = ⟨b, hb⟩ := hinj heq
  exact congrArg Fin.val hfin

private lemma no_hamiltonian_path :
    ¬ ∃ a b : Fin 18, ∃ p : counterGraph.Walk a b, p.IsHamiltonian := by
  rintro ⟨a, b, p, hp⟩
  have hAux : ∀ (a b : Fin 18) (p : counterGraph.Walk a b), p.IsHamiltonian →
      ∀ i j : ℕ, (hi : i < p.support.length) → (hj : j < p.support.length) →
      p.support[i] = 16 → p.support[j] = 17 → i < j → False := by
    intro a b p hp i j hi hj h16 h17 hij
    set L := p.support
    have hnodup : L.Nodup := hp.isPath.support_nodup
    have hchain : L.IsChain (fun u v => counterGraph.Adj u v) := isChain_adj_support p
    have hmem_all : ∀ v : Fin 18, v ∈ L := fun v => hp.mem_support v
    have hlen : L.length = 18 := by
      have h1 := List.toFinset_card_of_nodup hnodup
      have h2 : L.toFinset = Finset.univ := by
        ext v; simp [hmem_all v]
      rw [h2, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have hchain_get : ∀ k : ℕ, (hk : k + 1 < L.length) →
        counterGraph.Adj L[k] L[k + 1] := by
      intro k hk
      exact List.isChain_iff_getElem.mp hchain k hk
    have hneq_16 : ∀ k : ℕ, (hk : k < L.length) → k ≠ i → L[k] ≠ 16 := by
      intro k hk hki heq
      exact hki (nodup_getElem_inj hnodup hk hi (heq.trans h16.symm))
    have hneq_17 : ∀ k : ℕ, (hk : k < L.length) → k ≠ j → L[k] ≠ 17 := by
      intro k hk hkj heq
      exact hkj (nodup_getElem_inj hnodup hk hj (heq.trans h17.symm))
    have hlt16 : ∀ k : ℕ, (hk : k < L.length) → k ≠ i → k ≠ j → (L[k]).val < 16 := by
      intro k hk hki hkj
      have h1 := hneq_16 k hk hki
      have h2 := hneq_17 k hk hkj
      have h3 := (L[k]).isLt
      have h1' : (L[k]).val ≠ 16 := fun h => h1 (Fin.ext h)
      have h2' : (L[k]).val ≠ 17 := fun h => h2 (Fin.ext h)
      omega
    have hij2 : i + 1 < j := by
      by_contra hle
      have heq : i + 1 = j := by omega
      have hadj : counterGraph.Adj L[i] L[i + 1] := hchain_get i (by omega)
      have h16_17 : counterGraph.Adj 16 17 := by
        have hstep : L[i + 1]'(by omega) = 17 := by subst heq; exact h17
        rw [← h16, ← hstep]
        exact hadj
      exact absurd h16_17 (by decide)
    -- Middle segment M = L[i+1 .. j-1]
    set M := (L.drop (i + 1)).take (j - i - 1)
    have hM_len : M.length = j - i - 1 := by
      simp only [M, List.length_take, List.length_drop]
      omega
    have hM_get : ∀ t : ℕ, (ht : t < M.length) → M[t] = L[i + 1 + t]'(by omega) := by
      intro t ht
      simp only [M, List.getElem_take, List.getElem_drop]
    have hM_nodup : M.Nodup := (hnodup.drop).take
    have hM_chain : M.IsChain (fun u v => counterGraph.Adj u v) := by
      rw [List.isChain_iff_getElem]
      intro t ht
      rw [hM_get t (by omega), hM_get (t + 1) ht]
      have := hchain_get (i + 1 + t) (by omega)
      simpa [Nat.add_assoc] using this
    have hM_lt16 : ∀ x ∈ M, x.val < 16 := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [hM_get t ht]
      exact hlt16 (i + 1 + t) (by omega) (by omega) (by omega)
    have hM_pos : 0 < M.length := by omega
    have hM_head : M[0]'hM_pos = L[i + 1]'(by omega) := by
      simpa using hM_get 0 hM_pos
    have hM_last : M[M.length - 1]'(by omega) = L[j - 1]'(by omega) := by
      have := hM_get (M.length - 1) (by omega)
      have hidx : i + 1 + (M.length - 1) = j - 1 := by omega
      simpa [hidx] using this
    have h16_adj_head : counterGraph.Adj 16 (L[i + 1]'(by omega)) := by
      rw [← h16]; exact hchain_get i (by omega)
    have h17_adj_last : counterGraph.Adj 17 (L[j - 1]'(by omega)) := by
      have hstep := hchain_get (j - 1) (by omega)
      have hidx : j - 1 + 1 = j := by omega
      have hLj : L[j - 1 + 1]'(by omega) = 17 := by simp only [hidx]; exact h17
      rw [hLj] at hstep
      exact (counterGraph.adj_comm _ _).mp hstep
    have hhead_or := (adj_16_iff _).mp h16_adj_head
    have hlast_or := (adj_17_iff _).mp h17_adj_last
    have hM_same := chain_same_half M hM_chain hM_lt16
    set P := L.take i
    set Q := L.drop (j + 1)
    have hP_lt16 : ∀ x ∈ P, x.val < 16 := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [P, List.getElem_take]
      have ht' : t < i := by simp only [P, List.length_take] at ht; omega
      exact hlt16 t (by omega) (by omega) (by omega)
    have hP_chain : P.IsChain (fun u v => counterGraph.Adj u v) := by
      rw [List.isChain_iff_getElem]
      intro t ht
      have ht' : t + 1 < i := by simp only [P, List.length_take] at ht; omega
      simp only [P, List.getElem_take]
      exact hchain_get t (by omega)
    have hQ_lt16 : ∀ x ∈ Q, x.val < 16 := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [Q, List.getElem_drop]
      exact hlt16 (j + 1 + t) (by simp only [Q, List.length_drop] at ht; omega) (by omega) (by omega)
    have hQ_chain : Q.IsChain (fun u v => counterGraph.Adj u v) := by
      rw [List.isChain_iff_getElem]
      intro t ht
      simp only [Q, List.getElem_drop]
      have ht' : j + 1 + t + 1 < L.length := by simp only [Q, List.length_drop] at ht; omega
      have := hchain_get (j + 1 + t) ht'
      simpa [Nat.add_assoc] using this
    rcases hhead_or with h0 | h8
    · -- M starts at 0, so M ⊆ {0..7}, M ends at 4, P and Q ⊆ {8..15}
      have hM_lt8 : ∀ x ∈ M, x.val < 8 := by
        intro x hx
        have h0_mem : M[0]'hM_pos ∈ M := List.getElem_mem hM_pos
        rw [hM_same x hx (M[0]'hM_pos) h0_mem, hM_head, h0]
        decide
      have h4 : L[j - 1]'(by omega) = 4 := by
        rcases hlast_or with h4 | h12
        · exact h4
        · exfalso
          have hmem : M[M.length - 1]'(by omega) ∈ M := List.getElem_mem (by omega)
          have hlt := hM_lt8 _ hmem
          rw [hM_last, h12] at hlt
          exact absurd hlt (by decide)
      have hP_ge8 : ∀ k : ℕ, (hk : k < i) → 8 ≤ (L[k]'(by omega)).val := by
        intro k hk
        have hi_pos : 0 < i := by omega
        have hprev_adj : counterGraph.Adj 16 (L[i - 1]'(by omega)) := by
          have hstep := hchain_get (i - 1) (by omega)
          have hidx : i - 1 + 1 = i := by omega
          have hLi : L[i - 1 + 1]'(by omega) = 16 := by simp only [hidx]; exact h16
          rw [hLi] at hstep
          exact (counterGraph.adj_comm _ _).mp hstep
        have hprev_eq8 : L[i - 1]'(by omega) = 8 := by
          rcases (adj_16_iff _).mp hprev_adj with hprev0 | hprev8
          · exfalso
            have := nodup_getElem_inj hnodup (by omega : i - 1 < L.length)
              (by omega : i + 1 < L.length) (hprev0.trans h0.symm)
            omega
          · exact hprev8
        have hLk_mem : L[k]'(by omega) ∈ P := by
          have h1 : P[k]'(by simp only [P, List.length_take]; omega) = L[k]'(by omega) := by
            simp only [P, List.getElem_take]
          rw [← h1]
          exact List.getElem_mem _
        have hprev_mem : L[i - 1]'(by omega) ∈ P := by
          have h1 : P[i - 1]'(by simp only [P, List.length_take]; omega) = L[i - 1]'(by omega) := by
            simp only [P, List.getElem_take]
          rw [← h1]
          exact List.getElem_mem _
        have hiff := chain_same_half P hP_chain hP_lt16 _ hLk_mem _ hprev_mem
        rw [hprev_eq8] at hiff
        omega
      have hQ_ge8 : ∀ k : ℕ, (hk1 : j < k) → (hk2 : k < L.length) → 8 ≤ (L[k]'hk2).val := by
        intro k hk1 hk2
        have hj_lt : j + 1 < L.length := by omega
        have hnext_adj : counterGraph.Adj 17 (L[j + 1]'hj_lt) := by
          rw [← h17]; exact hchain_get j hj_lt
        have hnext_eq12 : L[j + 1]'hj_lt = 12 := by
          rcases (adj_17_iff _).mp hnext_adj with hnext4 | hnext12
          · exfalso
            have := nodup_getElem_inj hnodup hj_lt (by omega : j - 1 < L.length)
              (hnext4.trans h4.symm)
            omega
          · exact hnext12
        have hLk_mem : L[k]'hk2 ∈ Q := by
          have h1 : Q[k - (j + 1)]'(by simp only [Q, List.length_drop]; omega) = L[k]'hk2 := by
            simp only [Q, List.getElem_drop]
            congr 1; omega
          rw [← h1]
          exact List.getElem_mem _
        have hnext_mem : L[j + 1]'hj_lt ∈ Q := by
          have h1 : Q[0]'(by simp only [Q, List.length_drop]; omega) = L[j + 1]'hj_lt := by
            simp only [Q, List.getElem_drop, Nat.add_zero]
          rw [← h1]
          exact List.getElem_mem _
        have hiff := chain_same_half Q hQ_chain hQ_lt16 _ hLk_mem _ hnext_mem
        rw [hnext_eq12] at hiff
        omega
      have hM_cov : ∀ v : Fin 18, v.val < 8 → v ∈ M := by
        intro v hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hmem_all v)
        have hki : k ≠ i := by rintro rfl; rw [h16] at hv; exact absurd hv (by decide)
        have hkj : k ≠ j := by rintro rfl; rw [h17] at hv; exact absurd hv (by decide)
        have hge_i : i < k := by
          by_contra hle
          have := hP_ge8 k (by omega)
          omega
        have hle_j : k < j := by
          by_contra hge
          have := hQ_ge8 k (by omega) hk
          omega
        have h1 : M[k - (i + 1)]'(by omega) = L[k]'hk := by
          rw [hM_get (k - (i + 1)) (by omega)]
          congr 1; omega
        rw [← h1]
        exact List.getElem_mem _
      have hM_len8 : M.length = 8 := by
        have h1 := List.toFinset_card_of_nodup hM_nodup
        have h2 : M.toFinset = Finset.univ.filter (fun v : Fin 18 => v.val < 8) := by
          ext v
          simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hM_lt8 v, hM_cov v⟩
        rw [h2] at h1
        have h3 : (Finset.univ.filter (fun v : Fin 18 => v.val < 8)).card = 8 := by decide
        omega
      exact no_half_ham_path 0 8 0 4 (by omega) (by omega) canFinish_copy1_false M hM_len8 hM_nodup
        hM_chain (fun x hx => ⟨Nat.zero_le _, hM_lt8 x hx⟩)
        (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hM_pos, hM_head, h0]; rfl)
        (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hM_last, h4]; rfl)
    · -- M starts at 8, so M ⊆ {8..15}, M ends at 12, P and Q ⊆ {0..7}
      have hM_ge8 : ∀ x ∈ M, 8 ≤ x.val ∧ x.val < 16 := by
        intro x hx
        have h8_mem : M[0]'hM_pos ∈ M := List.getElem_mem hM_pos
        have hiff := hM_same x hx (M[0]'hM_pos) h8_mem
        rw [hM_head, h8] at hiff
        exact ⟨by omega, hM_lt16 x hx⟩
      have h12 : L[j - 1]'(by omega) = 12 := by
        rcases hlast_or with h4 | h12
        · exfalso
          have hmem : M[M.length - 1]'(by omega) ∈ M := List.getElem_mem (by omega)
          have hge := (hM_ge8 _ hmem).1
          rw [hM_last, h4] at hge
          exact absurd hge (by decide)
        · exact h12
      have hP_lt8 : ∀ k : ℕ, (hk : k < i) → (L[k]'(by omega)).val < 8 := by
        intro k hk
        have hi_pos : 0 < i := by omega
        have hprev_adj : counterGraph.Adj 16 (L[i - 1]'(by omega)) := by
          have hstep := hchain_get (i - 1) (by omega)
          have hidx : i - 1 + 1 = i := by omega
          have hLi : L[i - 1 + 1]'(by omega) = 16 := by simp only [hidx]; exact h16
          rw [hLi] at hstep
          exact (counterGraph.adj_comm _ _).mp hstep
        have hprev_eq0 : L[i - 1]'(by omega) = 0 := by
          rcases (adj_16_iff _).mp hprev_adj with hprev0 | hprev8
          · exact hprev0
          · exfalso
            have := nodup_getElem_inj hnodup (by omega : i - 1 < L.length)
              (by omega : i + 1 < L.length) (hprev8.trans h8.symm)
            omega
        have hLk_mem : L[k]'(by omega) ∈ P := by
          have h1 : P[k]'(by simp only [P, List.length_take]; omega) = L[k]'(by omega) := by
            simp only [P, List.getElem_take]
          rw [← h1]
          exact List.getElem_mem _
        have hprev_mem : L[i - 1]'(by omega) ∈ P := by
          have h1 : P[i - 1]'(by simp only [P, List.length_take]; omega) = L[i - 1]'(by omega) := by
            simp only [P, List.getElem_take]
          rw [← h1]
          exact List.getElem_mem _
        have hiff := chain_same_half P hP_chain hP_lt16 _ hLk_mem _ hprev_mem
        rw [hprev_eq0] at hiff
        exact hiff.mpr (by decide)
      have hQ_lt8 : ∀ k : ℕ, (hk1 : j < k) → (hk2 : k < L.length) → (L[k]'hk2).val < 8 := by
        intro k hk1 hk2
        have hj_lt : j + 1 < L.length := by omega
        have hnext_adj : counterGraph.Adj 17 (L[j + 1]'hj_lt) := by
          rw [← h17]; exact hchain_get j hj_lt
        have hnext_eq4 : L[j + 1]'hj_lt = 4 := by
          rcases (adj_17_iff _).mp hnext_adj with hnext4 | hnext12
          · exact hnext4
          · exfalso
            have := nodup_getElem_inj hnodup hj_lt (by omega : j - 1 < L.length)
              (hnext12.trans h12.symm)
            omega
        have hLk_mem : L[k]'hk2 ∈ Q := by
          have h1 : Q[k - (j + 1)]'(by simp only [Q, List.length_drop]; omega) = L[k]'hk2 := by
            simp only [Q, List.getElem_drop]
            congr 1; omega
          rw [← h1]
          exact List.getElem_mem _
        have hnext_mem : L[j + 1]'hj_lt ∈ Q := by
          have h1 : Q[0]'(by simp only [Q, List.length_drop]; omega) = L[j + 1]'hj_lt := by
            simp only [Q, List.getElem_drop, Nat.add_zero]
          rw [← h1]
          exact List.getElem_mem _
        have hiff := chain_same_half Q hQ_chain hQ_lt16 _ hLk_mem _ hnext_mem
        rw [hnext_eq4] at hiff
        exact hiff.mpr (by decide)
      have hM_cov : ∀ v : Fin 18, 8 ≤ v.val ∧ v.val < 16 → v ∈ M := by
        intro v hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hmem_all v)
        have hki : k ≠ i := by rintro rfl; rw [h16] at hv; omega
        have hkj : k ≠ j := by rintro rfl; rw [h17] at hv; omega
        have hge_i : i < k := by
          by_contra hle
          have := hP_lt8 k (by omega)
          omega
        have hle_j : k < j := by
          by_contra hge
          have := hQ_lt8 k (by omega) hk
          omega
        have h1 : M[k - (i + 1)]'(by omega) = L[k]'hk := by
          rw [hM_get (k - (i + 1)) (by omega)]
          congr 1; omega
        rw [← h1]
        exact List.getElem_mem _
      have hM_len8 : M.length = 8 := by
        have h1 := List.toFinset_card_of_nodup hM_nodup
        have h2 : M.toFinset = Finset.univ.filter (fun v : Fin 18 => 8 ≤ v.val ∧ v.val < 16) := by
          ext v
          simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hM_ge8 v, hM_cov v⟩
        rw [h2] at h1
        have h3 : (Finset.univ.filter (fun v : Fin 18 => 8 ≤ v.val ∧ v.val < 16)).card = 8 := by
          decide
        omega
      exact no_half_ham_path 8 16 8 12 (by omega) (by omega) canFinish_copy2_false M hM_len8 hM_nodup
        hM_chain hM_ge8
        (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hM_pos, hM_head, h8]; rfl)
        (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hM_last, h12]; rfl)
  obtain ⟨i, hi, h16⟩ := List.mem_iff_getElem.mp (hp.mem_support 16)
  obtain ⟨j, hj, h17⟩ := List.mem_iff_getElem.mp (hp.mem_support 17)
  have hne : i ≠ j := by
    rintro rfl
    rw [h16] at h17
    exact absurd h17 (by decide)
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · exact hAux a b p hp i j hi hj h16 h17 hij
  · have hrev : p.reverse.IsHamiltonian := hp.reverse
    have hlen_rev : p.reverse.support.length = p.support.length := by
      rw [Walk.support_reverse, List.length_reverse]
    have hi' : p.support.length - 1 - i < p.reverse.support.length := by omega
    have hj' : p.support.length - 1 - j < p.reverse.support.length := by omega
    have h16' : p.reverse.support[p.support.length - 1 - i]'hi' = 16 := by
      have h1 : p.reverse.support[p.support.length - 1 - i]'hi' =
          p.support[p.support.length - 1 - (p.support.length - 1 - i)]'(by omega) := by
        simp only [Walk.support_reverse, List.getElem_reverse]
      rw [h1]
      convert h16 using 2
      omega
    have h17' : p.reverse.support[p.support.length - 1 - j]'hj' = 17 := by
      have h1 : p.reverse.support[p.support.length - 1 - j]'hj' =
          p.support[p.support.length - 1 - (p.support.length - 1 - j)]'(by omega) := by
        simp only [Walk.support_reverse, List.getElem_reverse]
      rw [h1]
      convert h17 using 2
      omega
    exact hAux b a p.reverse hrev (p.support.length - 1 - i) (p.support.length - 1 - j)
      hi' hj' h16' h17' (by omega)

/-! ### Complement degree sequence -/

private lemma compl_degree_eq [DecidableRel counterGraphᶜ.Adj] (v : Fin 18) :
    counterGraphᶜ.degree v = 17 - (nbrList v).length := by
  have h1 : counterGraphᶜ.degree v = Fintype.card (Fin 18) - 1 - counterGraph.degree v :=
    counterGraph.degree_compl v
  rw [h1, Fintype.card_fin]
  have hdeg : counterGraph.degree v = (nbrList v).length := by
    rw [SimpleGraph.degree]
    have hset : counterGraph.neighborFinset v = (nbrList v).toFinset := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
      have hiff : ∀ a b : Fin 18, counterAdjBool a b = true ↔ b ∈ nbrList a := by decide
      exact hiff v w
    have hnd : ∀ a : Fin 18, (nbrList a).Nodup := by decide
    rw [hset, List.toFinset_card_of_nodup (hnd v)]
  rw [hdeg]

private lemma compl_degreeSequence_second_largest [DecidableRel counterGraphᶜ.Adj] :
    (degreeSequence counterGraphᶜ).getD (Fintype.card (Fin 18) - 2) 0 = 15 := by
  unfold degreeSequence
  have hval : (Finset.univ : Finset (Fin 18)).val = Multiset.ofList (List.finRange 18) := by
    simp [Fin.univ_def]
  rw [hval, Multiset.map_coe, Fintype.card_fin]
  have hmap : (List.finRange 18).map (fun v : Fin 18 => counterGraphᶜ.degree v) =
      (List.finRange 18).map (fun v : Fin 18 => 17 - (nbrList v).length) := by
    apply List.map_congr_left
    intro v _
    exact compl_degree_eq v
  have hlist : (List.finRange 18).map (fun v : Fin 18 => counterGraphᶜ.degree v) =
      [14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 15, 15] := by
    rw [hmap]
    decide
  rw [hlist]
  have hsorted :
      (Multiset.ofList [14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 15, 15]).sort (· ≤ ·) =
      [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15] := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · intro a _ b _ hab hba; exact le_antisymm hab hba
    · exact Multiset.pairwise_sort _ _
    · decide
    · have hperm1 : List.Perm
          ((Multiset.ofList [14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 15, 15]).sort (· ≤ ·))
          [14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 15, 15] :=
        Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))
      have hperm2 : List.Perm
          [14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 14, 14, 15, 14, 15, 15]
          [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15] := by
        rw [List.perm_iff_count]
        intro a
        by_cases h14 : a = 14
        · subst h14; decide
        · by_cases h15 : a = 15
          · subst h15; decide
          · rw [List.count_eq_zero.mpr (by simp [h14, h15]),
              List.count_eq_zero.mpr (by simp [h14, h15])]
      exact hperm1.trans hperm2
  rw [hsorted]
  rfl

/--
WOWII Conjecture 193 claims that a simple connected graph $G$ on $n > 1$ vertices has a
Hamiltonian path if
$$1 + \Sigma(\overline{G}) \le |\{v : \lambda(v) = \lambda_{\max}(G)\}|,$$
where $\Sigma(\overline{G})$ is the second largest entry of the degree sequence of the complement,
$\lambda(v)$ is the independence number of the subgraph induced by the neighbours of $v$, and
$\lambda_{\max}(G)$ is its largest value.

The claim is false.
-/
theorem conjecture193 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G w ≤ indepNeighborsCard G v
      1 + (degreeSequence Gᶜ).getD (Fintype.card α - 2) 0 ≤ M.card →
        ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  intro hall
  refine no_hamiltonian_path (hall (Fin 18) counterGraph counterGraph_connected (by simp) ?_)
  rw [compl_degreeSequence_second_largest]
  refine le_trans (by decide : 1 + 15 ≤ (Finset.univ : Finset (Fin 18)).card) ?_
  refine Finset.card_le_card fun v _ => ?_
  simp [indepNeighborsCard_eq_two]

end WrittenOnTheWallII.GraphConjecture193
