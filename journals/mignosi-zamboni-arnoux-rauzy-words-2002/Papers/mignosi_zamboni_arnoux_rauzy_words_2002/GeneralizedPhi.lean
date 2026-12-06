module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Mignosi, Luca Q. Zamboni, "On the
   number of Arnoux-Rauzy words" (https://doi.org/10.4064/aa101-2-4), Acta Arithmetica 101
   (2002), 121-129. Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.mignosi_zamboni_arnoux_rauzy_words_2002.Defs

import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Properties of the Multidimensional Euclidean Algorithm and Generalized `ggcd`

This module establishes the stabilization, invariance, unique-minimum descent, binary Euler
totient specialization (`k = 2`), and concrete numerical witnesses for the multidimensional
Euclidean algorithm (`arStep`, `arLimit`, `ggcd`, `primitiveVectorsOfNorm`) from Section 3 of
Mignosi and Zamboni (2002).
-/

public section

namespace Papers.mignosi_zamboni_arnoux_rauzy_words_2002

section GeneralizedPhiProps

theorem arStep_eq_self_of_exists_zero {k : ℕ} (z : Fin k → ℕ) (h0 : ∃ i : Fin k, z i = 0) :
    arStep z = z := by
  by_cases hk : 0 < k
  · obtain ⟨i₀, hi₀⟩ := h0
    have hmin : z (arMinIdx hk z) = 0 :=
      Nat.eq_zero_of_le_zero ((arMinIdx_le hk z i₀).trans_eq hi₀)
    ext i
    rw [arStep_of_pos hk]
    dsimp only
    split_ifs <;> simp [hmin]
  · exact arStep_eq_self_of_zero_dim hk z

theorem vecNorm_arStep_le {k : ℕ} (z : Fin k → ℕ) : vecNorm (arStep z) ≤ vecNorm z := by
  by_cases hk : 0 < k
  · rw [arStep_of_pos hk]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> omega
  · rw [arStep_eq_self_of_zero_dim hk]

theorem vecNorm_arStep_eq_sub {k : ℕ} (hk : 0 < k) (z : Fin k → ℕ) :
    vecNorm (arStep z) + (k - 1) * z (arMinIdx hk z) = vecNorm z := by
  let j := arMinIdx hk z
  have hle : ∀ i : Fin k, z j ≤ z i := arMinIdx_le hk z
  rw [arStep_of_pos hk]
  simp only [vecNorm_def]
  have hsum : ∑ i : Fin k, (if i = j then z i else z i - z j) +
      ∑ i : Fin k, (if i = j then 0 else z j) = ∑ i : Fin k, z i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp
    · exact Nat.sub_add_cancel (hle i)
  have hconst : ∑ i : Fin k, (if i = j then (0 : ℕ) else z j) = (k - 1) * z j := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin k => i ≠ j)).card + 1 = k := by
      have h1 : Finset.univ.filter (fun i : Fin k => i ≠ j) = Finset.univ.erase j := by
        ext i; simp [Finset.mem_erase]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_add_cancel hk
    exact (Nat.sub_eq_of_eq_add hcard.symm).symm
  rw [← hconst]
  exact hsum

theorem vecNorm_arStep_lt {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℕ) (hpos : ∀ i : Fin k, 0 < z i) :
    vecNorm (arStep z) < vecNorm z := by
  have hk0 : 0 < k := by omega
  have h := vecNorm_arStep_eq_sub hk0 z
  have hj : 0 < z (arMinIdx hk0 z) := hpos _
  have hmul : 0 < (k - 1) * z (arMinIdx hk0 z) := Nat.mul_pos (by omega) hj
  omega

private lemma arStep_iterate_stable_aux :
    ∀ m : ℕ, ∀ {k : ℕ} (_hk : 2 ≤ k) (z : Fin k → ℕ), vecNorm z ≤ m →
      ∀ n : ℕ, vecNorm z ≤ n → arStep^[n] z = arStep^[vecNorm z] z := by
  intro m
  induction m with
  | zero =>
    intro k hk z hle n hn
    have hz0 : vecNorm z = 0 := by omega
    have hzero : ∀ i : Fin k, z i = 0 := by
      intro i
      have hi : z i ≤ ∑ j : Fin k, z j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change z i ≤ vecNorm z at hi
      omega
    have hs : arStep z = z := arStep_eq_self_of_exists_zero z ⟨⟨0, by omega⟩, hzero _⟩
    have hconst : ∀ r : ℕ, arStep^[r] z = z := fun r => by
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih, hs]
    rw [hconst n, hconst (vecNorm z)]
  | succ m ih =>
    intro k hk z hle n hn
    by_cases h0 : ∃ i : Fin k, z i = 0
    · have hs : arStep z = z := arStep_eq_self_of_exists_zero z h0
      have hconst : ∀ r : ℕ, arStep^[r] z = z := fun r => by
        induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply', ihr, hs]
      rw [hconst n, hconst (vecNorm z)]
    · push Not at h0
      have hpos : ∀ i : Fin k, 0 < z i := fun i => Nat.pos_of_ne_zero (h0 i)
      have hlt : vecNorm (arStep z) < vecNorm z := vecNorm_arStep_lt hk z hpos
      have hm1 : vecNorm (arStep z) ≤ m := by omega
      have hnz : 1 ≤ vecNorm z := by
        have := hpos ⟨0, by omega⟩
        have hle0 : z ⟨0, by omega⟩ ≤ vecNorm z :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega
      have hn1 : 1 ≤ n := by omega
      have h1 : arStep^[n] z = arStep^[n - 1] (arStep z) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, Function.iterate_succ_apply]
      have h2 : arStep^[vecNorm z] z = arStep^[vecNorm z - 1] (arStep z) := by
        conv_lhs => rw [← Nat.sub_add_cancel hnz, Function.iterate_succ_apply]
      rw [h1, h2, ih hk (arStep z) hm1 (n - 1) (by omega),
        ih hk (arStep z) hm1 (vecNorm z - 1) (by omega)]

theorem arStep_iterate_eq_arLimit {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℕ)
    {n : ℕ} (hn : vecNorm z ≤ n) : arStep^[n] z = arLimit z :=
  arStep_iterate_stable_aux (vecNorm z) hk z le_rfl n hn

theorem arStep_arLimit {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℕ) :
    arStep (arLimit z) = arLimit z := by
  have h := arStep_iterate_eq_arLimit hk z (n := vecNorm z + 1) (by omega)
  rwa [Function.iterate_succ_apply'] at h

theorem arLimit_arStep {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℕ) :
    arLimit (arStep z) = arLimit z := by
  rw [← arStep_iterate_eq_arLimit hk (arStep z) (n := vecNorm z) (vecNorm_arStep_le z)]
  rw [← Function.iterate_succ_apply]
  exact arStep_iterate_eq_arLimit hk z (by omega)

theorem ggcd_arStep {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℕ) : ggcd (arStep z) = ggcd z := by
  rw [ggcd_def, ggcd_def, arLimit_arStep hk z]

theorem arLimit_eq_self_of_exists_zero {k : ℕ} (z : Fin k → ℕ) (h0 : ∃ i : Fin k, z i = 0) :
    arLimit z = z := by
  rw [arLimit_def]
  have hs := arStep_eq_self_of_exists_zero z h0
  induction vecNorm z with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, hs]

theorem ggcd_eq_vecNorm_of_exists_zero {k : ℕ} (z : Fin k → ℕ) (h0 : ∃ i : Fin k, z i = 0) :
    ggcd z = vecNorm z := by
  rw [ggcd_def, arLimit_eq_self_of_exists_zero z h0]

theorem exists_zero_arLimit {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℕ) :
    ∃ i : Fin k, arLimit z i = 0 := by
  by_contra h
  push Not at h
  have hpos : ∀ i : Fin k, 0 < arLimit z i := fun i => Nat.pos_of_ne_zero (h i)
  have hlt := vecNorm_arStep_lt hk (arLimit z) hpos
  rw [arStep_arLimit hk z] at hlt
  omega

theorem pos_of_ggcd_eq_one {k : ℕ} (_hk : 2 ≤ k) {z : Fin k → ℕ}
    (hggcd : ggcd z = 1) (hnorm : 2 ≤ vecNorm z) : ∀ i : Fin k, 0 < z i := by
  intro i
  by_contra hi
  have hzi : z i = 0 := by omega
  have h := ggcd_eq_vecNorm_of_exists_zero z ⟨i, hzi⟩
  omega

theorem primitiveVectorsOfNorm_zero {k : ℕ} (hk : 2 ≤ k) (z : Fin k → ℕ) :
    z ∈ primitiveVectorsOfNorm k k ↔ z = fun _ => 1 := by
  rw [mem_primitiveVectorsOfNorm_iff]
  constructor
  · rintro ⟨hggcd, hnorm⟩
    have hpos : ∀ i : Fin k, 0 < z i := pos_of_ggcd_eq_one hk hggcd (by omega)
    have h1 : ∀ i : Fin k, z i = 1 := by
      by_contra hne
      push Not at hne
      obtain ⟨i₀, hi₀⟩ := hne
      have hge2 : 2 ≤ z i₀ := by have := hpos i₀; omega
      have hsum : ∑ i : Fin k, 1 < ∑ i : Fin k, z i := by
        refine Finset.sum_lt_sum (fun i _ => hpos i) ⟨i₀, Finset.mem_univ _, by omega⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      change k < vecNorm z at hsum
      omega
    ext i
    exact h1 i
  · rintro rfl
    refine ⟨?_, ?_⟩
    · have hk0 : 0 < k := by omega
      have : NeZero k := ⟨by omega⟩
      have hs : arStep (fun _ : Fin k => (1 : ℕ)) =
          fun i => if i = ⟨0, hk0⟩ then 1 else 0 := by
        rw [arStep_of_pos hk0]
        have hmin : arMinIdx hk0 (fun _ : Fin k => (1 : ℕ)) = ⟨0, hk0⟩ := by
          apply le_antisymm
          · exact arMinIdx_le_of_le hk0 _ (fun _ => le_rfl)
          · exact Fin.zero_le _
        rw [hmin]
      have hgg : ggcd (arStep (fun _ : Fin k => (1 : ℕ))) = 1 := by
        rw [hs, ggcd_eq_vecNorm_of_exists_zero]
        · rw [vecNorm_def]
          rw [Finset.sum_ite_eq']
          simp
        · exact ⟨⟨1, hk⟩, by simp [Fin.ext_iff]⟩
      rwa [ggcd_arStep hk] at hgg
    · simp [vecNorm_def]

theorem ncard_primitiveVectorsOfNorm_base {k : ℕ} (hk : 2 ≤ k) :
    (primitiveVectorsOfNorm k k).ncard = 1 := by
  have heq : primitiveVectorsOfNorm k k = {fun _ : Fin k => 1} := by
    ext z
    simp [primitiveVectorsOfNorm_zero hk]
  rw [heq, Set.ncard_singleton]

theorem unique_argmin_of_primitiveVectorsOfNorm {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {z : Fin k → ℕ} (hz : z ∈ primitiveVectorsOfNorm k ((k - 1) * n + k)) :
    let i := arMinIdx (by omega) z
    (∀ j : Fin k, j ≠ i → z i < z j) ∧
      1 ≤ z i ∧ z i ≤ n ∧
      arStep z ∈ primitiveVectorsOfNorm k ((k - 1) * (n - z i) + k) := by
  rw [mem_primitiveVectorsOfNorm_iff] at hz
  obtain ⟨hggcd, hnorm⟩ := hz
  have hk0 : 0 < k := by omega
  have hnorm2 : 2 ≤ vecNorm z := by
    have : 1 ≤ (k - 1) * n := Nat.mul_pos (by omega) hn
    omega
  have hpos : ∀ j : Fin k, 0 < z j := pos_of_ggcd_eq_one hk hggcd hnorm2
  set i := arMinIdx hk0 z
  have hlt : ∀ j : Fin k, j ≠ i → z i < z j := by
    intro j hjne
    have hle : z i ≤ z j := arMinIdx_le hk0 z j
    by_contra hge
    have heq : z j = z i := by omega
    have hzero : arStep z j = 0 := by
      rw [arStep_of_pos hk0]
      dsimp only
      change (if j = i then z j else z j - z i) = 0
      simp [hjne, heq]
    have h1 : vecNorm (arStep z) = 1 := by
      have := ggcd_eq_vecNorm_of_exists_zero (arStep z) ⟨j, hzero⟩
      rw [ggcd_arStep hk] at this
      omega
    have hsi : arStep z i = z i := by
      rw [arStep_of_pos hk0]
      dsimp only
      change (if i = i then z i else z i - z i) = z i
      simp
    have hle_sum : arStep z i ≤ vecNorm (arStep z) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hzi1 : z i = 1 := by have := hpos i; omega
    have hother : ∀ l : Fin k, l ≠ i → arStep z l = 0 := by
      intro l hl
      have hsum_split : arStep z i + arStep z l ≤ vecNorm (arStep z) := by
        rw [vecNorm_def]
        have hsub : ({i, l} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := arStep z) hsub
          (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hl.symm] at this
      omega
    have hz_all : ∀ l : Fin k, z l = 1 := by
      intro l
      by_cases hli : l = i
      · subst hli; exact hzi1
      · have h0 := hother l hli
        rw [arStep_of_pos hk0] at h0
        dsimp only at h0
        change (if l = i then z l else z l - z i) = 0 at h0
        simp only [hli, ↓reduceIte, hzi1] at h0
        have := hpos l
        omega
    have hnorm_k : vecNorm z = k := by
      rw [vecNorm_def]
      simp [hz_all]
    have : 1 ≤ (k - 1) * n := Nat.mul_pos (by omega) hn
    omega
  have hzi_pos : 1 ≤ z i := hpos i
  have hzi_le : z i ≤ n := by
    by_contra hgt
    have hge_n1 : n + 1 ≤ z i := by omega
    have hge_other : ∀ j : Fin k, j ≠ i → n + 2 ≤ z j := fun j hj => by
      have := hlt j hj; omega
    have hsum_lb : (n + 1) + (k - 1) * (n + 2) ≤ vecNorm z := by
      rw [vecNorm_def]
      rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)]
      have hrest : (k - 1) * (n + 2) ≤ ∑ j ∈ Finset.univ.erase i, z j := by
        calc (k - 1) * (n + 2)
            = ∑ _j ∈ Finset.univ.erase i, (n + 2) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ j ∈ Finset.univ.erase i, z j := by
                refine Finset.sum_le_sum fun j hj => hge_other j (Finset.ne_of_mem_erase hj)
      omega
    have : (k - 1) * (n + 2) = (k - 1) * n + 2 * (k - 1) := by ring
    omega
  refine ⟨hlt, hzi_pos, hzi_le, mem_primitiveVectorsOfNorm_iff.mpr ⟨?_, ?_⟩⟩
  · simp [ggcd_arStep hk, hggcd]
  · have hsub : vecNorm (arStep z) + (k - 1) * z i = vecNorm z := vecNorm_arStep_eq_sub hk0 z
    have hmul : (k - 1) * (n - z i) + (k - 1) * z i = (k - 1) * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hzi_le]
    omega

theorem eq_of_arStep_eq_of_unique_argmin {k : ℕ} (hk : 0 < k) {i : Fin k}
    {z₁ z₂ : Fin k → ℕ} (h₁ : ∀ j, j ≠ i → z₁ i < z₁ j) (h₂ : ∀ j, j ≠ i → z₂ i < z₂ j)
    (heq : arStep z₁ = arStep z₂) : z₁ = z₂ := by
  have hm₁ : arMinIdx hk z₁ = i := by
    apply le_antisymm
    · exact arMinIdx_le_of_le hk z₁ fun j => by
        by_cases hj : j = i
        · subst hj; rfl
        · exact (h₁ j hj).le
    · by_contra hlt
      have hne : arMinIdx hk z₁ ≠ i := Fin.ne_of_lt (not_le.mp hlt)
      have := h₁ (arMinIdx hk z₁) hne
      have := arMinIdx_le hk z₁ i
      omega
  have hm₂ : arMinIdx hk z₂ = i := by
    apply le_antisymm
    · exact arMinIdx_le_of_le hk z₂ fun j => by
        by_cases hj : j = i
        · subst hj; rfl
        · exact (h₂ j hj).le
    · by_contra hlt
      have hne : arMinIdx hk z₂ ≠ i := Fin.ne_of_lt (not_le.mp hlt)
      have := h₂ (arMinIdx hk z₂) hne
      have := arMinIdx_le hk z₂ i
      omega
  have hi : z₁ i = z₂ i := by
    have hstep := congrFun heq i
    rw [arStep_of_pos hk, arStep_of_pos hk, hm₁, hm₂] at hstep
    simpa using hstep
  ext j
  by_cases hj : j = i
  · subst hj; exact hi
  · have hstep := congrFun heq j
    rw [arStep_of_pos hk, arStep_of_pos hk, hm₁, hm₂] at hstep
    simp only [hj, ↓reduceIte] at hstep
    have hl₁ : z₁ i ≤ z₁ j := (h₁ j hj).le
    have hl₂ : z₂ i ≤ z₂ j := (h₂ j hj).le
    omega

/-! ### Specialization to `k = 2` and Euler's Totient Function -/

private lemma ggcd_fin2_aux :
    ∀ m : ℕ, ∀ z : Fin 2 → ℕ, z 0 + z 1 ≤ m → ggcd z = Nat.gcd (z 0) (z 1) := by
  intro m
  induction m with
  | zero =>
    intro z hm
    have h0 : z 0 = 0 := by omega
    have h1 : z 1 = 0 := by omega
    have hlim := ggcd_eq_vecNorm_of_exists_zero z ⟨0, h0⟩
    rw [hlim]
    simp [vecNorm_def, Fin.sum_univ_two, h0, h1]
  | succ m ih =>
    intro z hm
    by_cases h0 : z 0 = 0 ∨ z 1 = 0
    · rcases h0 with hz0 | hz1
      · rw [ggcd_eq_vecNorm_of_exists_zero z ⟨0, hz0⟩]
        simp [vecNorm_def, Fin.sum_univ_two, hz0]
      · rw [ggcd_eq_vecNorm_of_exists_zero z ⟨1, hz1⟩]
        simp [vecNorm_def, Fin.sum_univ_two, hz1]
    · push Not at h0
      have hpos0 : 0 < z 0 := Nat.pos_of_ne_zero h0.1
      have hpos1 : 0 < z 1 := Nat.pos_of_ne_zero h0.2
      rw [← ggcd_arStep (by decide : 2 ≤ 2) z]
      have hstep : (arStep z) 0 + (arStep z) 1 ≤ m := by
        have hlt := vecNorm_arStep_lt (by decide : 2 ≤ 2) z (fun i => by fin_cases i <;> assumption)
        simp only [vecNorm_def, Fin.sum_univ_two] at hlt hm
        omega
      rw [ih (arStep z) hstep]
      have har : arStep z = fun i =>
          if i = arMinIdx (by decide) z then z i else z i - z (arMinIdx (by decide) z) :=
        arStep_of_pos (by decide) z
      rw [har]
      by_cases hle : z 0 ≤ z 1
      · have hm0 : arMinIdx (by decide : 0 < 2) z = 0 := by
          apply le_antisymm
          · exact arMinIdx_le_of_le (by decide) z fun i => by
              fin_cases i
              · exact le_rfl
              · exact hle
          · exact Fin.zero_le _
        dsimp only
        simp only [hm0, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        exact Nat.gcd_sub_self_right hle
      · have hlt1 : z 1 < z 0 := by omega
        have hm1 : arMinIdx (by decide : 0 < 2) z = 1 := by
          ext
          have hlt2 := (arMinIdx (by decide : 0 < 2) z).isLt
          have hne0 : (arMinIdx (by decide : 0 < 2) z).val ≠ 0 := by
            intro hz0
            have h0' : arMinIdx (by decide : 0 < 2) z = 0 := Fin.ext hz0
            have hle1 := arMinIdx_le (by decide : 0 < 2) z 1
            rw [h0'] at hle1
            omega
          omega
        dsimp only
        simp only [hm1, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
        rw [Nat.gcd_comm _ (z 1), Nat.gcd_sub_self_right hlt1.le, Nat.gcd_comm]

theorem ggcd_fin2 (z : Fin 2 → ℕ) : ggcd z = Nat.gcd (z 0) (z 1) :=
  ggcd_fin2_aux (z 0 + z 1) z le_rfl

theorem ncard_primitiveVectorsOfNorm_fin2 (n : ℕ) :
    (primitiveVectorsOfNorm 2 (n + 2)).ncard = Nat.totient (n + 2) := by
  have hS : primitiveVectorsOfNorm 2 (n + 2) =
      ((fun a : ℕ => ![a, n + 2 - a]) ''
        {a : ℕ | a ∈ Finset.range (n + 2) ∧ Nat.Coprime (n + 2) a}) := by
    ext z
    simp only [mem_primitiveVectorsOfNorm_iff, ggcd_fin2, vecNorm_def, Fin.sum_univ_two,
      Set.mem_image, Set.mem_ofPred_eq, Finset.mem_range]
    constructor
    · rintro ⟨hgcd, hsum⟩
      refine ⟨z 0, ⟨?_, ?_⟩, ?_⟩
      · by_contra hge
        have hz0 : z 0 = n + 2 := by omega
        have hz1 : z 1 = 0 := by omega
        rw [hz0, hz1, Nat.gcd_zero_right] at hgcd
        omega
      · unfold Nat.Coprime
        rw [show z 1 = n + 2 - z 0 by omega] at hgcd
        rw [Nat.gcd_comm (n + 2) (z 0), ← Nat.gcd_sub_self_right (by omega : z 0 ≤ n + 2)]
        exact hgcd
      · ext i; fin_cases i <;> simp; omega
    · rintro ⟨a, ⟨ha, hcop⟩, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨?_, by omega⟩
      rw [Nat.gcd_sub_self_right ha.le, Nat.gcd_comm]
      exact hcop
  have hinj : Function.Injective (fun a : ℕ => (![a, n + 2 - a] : Fin 2 → ℕ)) := by
    intro a b hab
    exact congrFun hab 0
  rw [hS, Set.ncard_image_of_injective _ hinj]
  have hfin : {a : ℕ | a ∈ Finset.range (n + 2) ∧ Nat.Coprime (n + 2) a} =
      ↑((Finset.range (n + 2)).filter (Nat.Coprime (n + 2))) := by
    ext a; simp
  rw [hfin, Set.ncard_coe_finset, Nat.totient_eq_card_coprime]

/-- Concrete witness from `main.tex:160`: `ggcd(4, 2, 5) = 3`. -/
theorem ggcd_witness_4_2_5 : ggcd (![4, 2, 5] : Fin 3 → ℕ) = 3 := by
  decide

end GeneralizedPhiProps

end Papers.mignosi_zamboni_arnoux_rauzy_words_2002
