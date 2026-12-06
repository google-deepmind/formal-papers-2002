module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Dombi, "Additive properties of
   certain sets", Acta Arith. 103.2 (2002), 137-146 (https://doi.org/10.4064/aa103-2-3).
   Original paper copyright (c) 2002 Gergely Dombi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Order.LiminfLimsup
public import PaperLib.Combinatorics.Additive.OrderedRep
public import PaperLib.Combinatorics.Additive.WeightedRepresentation
public import PaperLib.Computability.AutomaticSequence.RudinShapiro
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Representation Functions, Rudin–Shapiro Bounds, and Thue–Morse Partition (Dombi 2002, §§1–4)

This module formalizes the core additive representation definitions (§1, §4), the Rudin–Shapiro
set density and partial-polynomial bounds (§2), and the Thue–Morse partition results (§3, §4)
from Gergely Dombi, *Additive properties of certain sets* (Acta Arith. 103.2 (2002), 137–146),
under standard Lean axioms.

## Main declarations

- `posNats`, `R1`, `R2`, `R3`, `repCount`, `repCountLt`, `repCountLe`, `countingFun`,
  `HasNaturalDensity`, `l2RepDist`, `l2RepDistLiminf`: representation counts, counting function,
  natural density, and normalized $\mathcal{L}_2$ distances (`main.tex:27-40`, `410-463`).
- `rsSet`, `countingFun_rsSet_formula`, `rsSet_hasNaturalDensity`: Rudin–Shapiro set, prefix
  counting identity $2 A(N) = N + S(N)$, and natural density $1/2$ (`main.tex:119`, `227`).
- `rsPoly`, `norm_rudinShapiroPolyP_le_of_norm_eq_one`, `norm_rudinShapiroPolyQ_le_of_norm_eq_one`,
  `norm_rsPoly_le_of_norm_eq_one`, `norm_rsPoly_le_of_norm_le_one`: partial Rudin–Shapiro
  polynomial bounds $\|P_m(z)\| \le (2 + 2\sqrt{2})\sqrt{m}$ on $|z| \le 1$ (`main.tex:82-117`).
- `sarkozy_case_one_impossible`: negative answer to Sárközy's question for $R_1$
  (`main.tex:243-251`).
- `thueMorseSeq`, `tmSetA`, `tmSetB`, `R2Bounded`, `lemma1AltI`, `lemma1AltII`, `lemma1_even`,
  `lemma1_odd`, `lemma1`, `lemma1_xor_counterexample`, `theorem2_tmSets`, `theorem2`:
  Thue–Morse partition, Lemma 1, and Theorem 2 (`main.tex:253-391`).
- `l2RepDist_R2_tmSets`, `l2RepDist_R1_tmSets`, `l2RepDist_R3_tmSets`: $d_2(A, B) = 0$ and
  $d_1(A, B) = d_3(A, B) = 1/2$ (`main.tex:432-435`).
-/

public section

namespace Papers.dombi_additive_properties_certain_sets_2002

open Filter Set

/-! ### Positive integers and representation functions -/

/-- The set of positive integers $\{n \in \mathbb{N} \mid 0 < n\}$, matching Dombi's convention
for $\mathbb{N}$ (`main.tex:27`, `255`). -/
@[nolint defsWithUnderscore, expose] def posNats : Set ℕ := {n : ℕ | 0 < n}

/-- Unfolding lemma for `posNats`. -/
theorem posNats_def : posNats = {n : ℕ | 0 < n} := rfl

/-- Membership characterization for `posNats`. -/
@[simp]
theorem mem_posNats {n : ℕ} : n ∈ posNats ↔ 0 < n := Iff.rfl

/-- Number of ordered solutions $x + y = n$ with $x, y \in A$ (`main.tex:29`), identified with
`Set.sumRepCount A A n`. -/
@[nolint defsWithUnderscore, expose] noncomputable def R1 (A : Set ℕ) (n : ℕ) : ℕ :=
  A.sumRepCount A n

/-- Unfolding lemma for `R1`. -/
theorem R1_def (A : Set ℕ) (n : ℕ) : R1 A n = A.sumRepCount A n := rfl

/-- Number of solutions $x + y = n$ with $x < y$ and $x, y \in A$ (`main.tex:30`), identified with
`Set.strictSumRepCount A n`. -/
@[nolint defsWithUnderscore, expose] noncomputable def R2 (A : Set ℕ) (n : ℕ) : ℕ :=
  A.strictSumRepCount n

/-- Unfolding lemma for `R2`. -/
theorem R2_def (A : Set ℕ) (n : ℕ) : R2 A n = A.strictSumRepCount n := rfl

/-- Number of solutions $x + y = n$ with $x \le y$ and $x, y \in A$ (`main.tex:31`), identified
with `Set.weakSumRepCount A n`. -/
@[nolint defsWithUnderscore, expose] noncomputable def R3 (A : Set ℕ) (n : ℕ) : ℕ :=
  A.weakSumRepCount n

/-- Unfolding lemma for `R3`. -/
theorem R3_def (A : Set ℕ) (n : ℕ) : R3 A n = A.weakSumRepCount n := rfl

/-- Number of ordered $k$-tuples $x_1 + \dots + x_k = n$ with $x_i \in A$ (`main.tex:35`),
identified with `Set.orderedRep A k n`. -/
@[nolint defsWithUnderscore, expose] noncomputable def repCount (k : ℕ) (A : Set ℕ) (n : ℕ) : ℕ :=
  A.orderedRep k n

/-- Unfolding lemma for `repCount`. -/
theorem repCount_def (k : ℕ) (A : Set ℕ) (n : ℕ) : repCount k A n = A.orderedRep k n := rfl

/-- Compatibility identity $r(2, A, n) = R_1(A, n)$ (`main.tex:37`). -/
theorem repCount_two_eq_R1 (A : Set ℕ) (n : ℕ) : repCount 2 A n = R1 A n :=
  Set.orderedRep_two_eq_sumRepCount A n

/-- Number of strictly increasing $k$-tuples $x_1 < \dots < x_k$ in $A$ summing to $n$
(`main.tex:451`). -/
@[nolint defsWithUnderscore, expose] noncomputable def repCountLt (k : ℕ) (A : Set ℕ) (n : ℕ) :
    ℕ :=
  {x : Fin k → ℕ | (∀ i, x i ∈ A) ∧ StrictMono x ∧ ∑ i, x i = n}.ncard

/-- Unfolding lemma for `repCountLt`. -/
theorem repCountLt_def (k : ℕ) (A : Set ℕ) (n : ℕ) :
    repCountLt k A n =
      {x : Fin k → ℕ | (∀ i, x i ∈ A) ∧ StrictMono x ∧ ∑ i, x i = n}.ncard :=
  rfl

/-- Number of non-decreasing $k$-tuples $x_1 \le \dots \le x_k$ in $A$ summing to $n$
(`main.tex:462`). -/
@[nolint defsWithUnderscore, expose] noncomputable def repCountLe (k : ℕ) (A : Set ℕ) (n : ℕ) :
    ℕ :=
  {x : Fin k → ℕ | (∀ i, x i ∈ A) ∧ Monotone x ∧ ∑ i, x i = n}.ncard

/-- Unfolding lemma for `repCountLe`. -/
theorem repCountLe_def (k : ℕ) (A : Set ℕ) (n : ℕ) :
    repCountLe k A n =
      {x : Fin k → ℕ | (∀ i, x i ∈ A) ∧ Monotone x ∧ ∑ i, x i = n}.ncard :=
  rfl

/-! ### Counting function, natural density, and $\mathcal{L}_2$ distance -/

/-- The counting function $A(n) = |A \cap \{1, \dots, n\}|$ (`main.tex:39`), backed by
`Dynamics.prefixCardIcc`. -/
@[nolint defsWithUnderscore, expose] noncomputable def countingFun (A : Set ℕ) (n : ℕ) : ℕ :=
  Dynamics.prefixCardIcc A n

/-- Unfolding lemma for `countingFun`. -/
theorem countingFun_def (A : Set ℕ) (n : ℕ) :
    countingFun A n = Dynamics.prefixCardIcc A n := rfl

/-- Asymptotic natural density $\lim_{n \to \infty} A(n) / n = d$ (`main.tex:68`, `412`). -/
@[nolint defsWithUnderscore, expose] def HasNaturalDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ => (countingFun A n : ℝ) / (n : ℝ)) Filter.atTop (nhds d)

/-- Unfolding lemma for `HasNaturalDensity`. -/
theorem hasNaturalDensity_def (A : Set ℕ) (d : ℝ) :
    HasNaturalDensity A d =
      Filter.Tendsto (fun n : ℕ => (countingFun A n : ℝ) / (n : ℝ)) Filter.atTop (nhds d) := rfl

/-- Normalized $\mathcal{L}_2$ upper distance of two representation functions `R A` and `R B`
(`main.tex:430`). -/
@[nolint defsWithUnderscore, expose] noncomputable def l2RepDist (R : Set ℕ → ℕ → ℕ)
    (A B : Set ℕ) : ℝ :=
  Filter.limsup
    (fun n : ℕ =>
      (∑ j ∈ Finset.Icc 1 n, ((R A j : ℝ) - (R B j : ℝ)) ^ 2) /
        (countingFun (A ∪ B) n : ℝ))
    Filter.atTop

/-- Unfolding lemma for `l2RepDist`. -/
theorem l2RepDist_def (R : Set ℕ → ℕ → ℕ) (A B : Set ℕ) :
    l2RepDist R A B =
      Filter.limsup
        (fun n : ℕ =>
          (∑ j ∈ Finset.Icc 1 n, ((R A j : ℝ) - (R B j : ℝ)) ^ 2) /
            (countingFun (A ∪ B) n : ℝ))
        Filter.atTop := rfl

/-- Normalized $\mathcal{L}_2$ lower limit of two representation functions `R A` and `R B`
(`main.tex:438`). -/
@[nolint defsWithUnderscore, expose] noncomputable def l2RepDistLiminf (R : Set ℕ → ℕ → ℕ)
    (A B : Set ℕ) : ℝ :=
  Filter.liminf
    (fun n : ℕ =>
      (∑ j ∈ Finset.Icc 1 n, ((R A j : ℝ) - (R B j : ℝ)) ^ 2) /
        (countingFun (A ∪ B) n : ℝ))
    Filter.atTop

/-- Unfolding lemma for `l2RepDistLiminf`. -/
theorem l2RepDistLiminf_def (R : Set ℕ → ℕ → ℕ) (A B : Set ℕ) :
    l2RepDistLiminf R A B =
      Filter.liminf
        (fun n : ℕ =>
          (∑ j ∈ Finset.Icc 1 n, ((R A j : ℝ) - (R B j : ℝ)) ^ 2) /
            (countingFun (A ∪ B) n : ℝ))
        Filter.atTop := rfl

/-! ### Finset formulas and relations among $R_1, R_2, R_3$ -/

/-- Finset-filter formula for `R2 A n`. -/
theorem R2_eq_card_filter (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    R2 A n = ((Finset.Iic n).filter fun x => x ∈ A ∧ n - x ∈ A ∧ x < n - x).card := by
  rw [R2_def, Set.strictSumRepCount_def]
  let S : Finset ℕ := (Finset.Iic n).filter fun x => x ∈ A ∧ n - x ∈ A ∧ x < n - x
  rw [show S.card = (S : Set ℕ).ncard from (Set.ncard_coe_finset S).symm]
  refine Set.ncard_congr (fun p _ => p.1)
    (fun ⟨x, y⟩ ⟨hx, hy, hlt, hsum⟩ => by
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Iic]
      refine ⟨by omega, hx, ?_, ?_⟩ <;> rwa [show n - x = y by omega])
    (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨_, _, _, h1⟩ ⟨_, _, _, h2⟩ hx => by
      dsimp only at hx h1 h2; ext <;> [exact hx; omega])
    (fun x hx => by
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Iic] at hx
      exact ⟨(x, n - x), ⟨hx.2.1, hx.2.2.1, hx.2.2.2, by omega⟩, rfl⟩)

private lemma diag_indicator_eq_ite (A : Set ℕ) (n : ℕ) [Decidable (Even n ∧ n / 2 ∈ A)] :
    (if 2 ∣ n then A.indicator 1 (n / 2) else 0) = if Even n ∧ n / 2 ∈ A then 1 else 0 := by
  classical
  by_cases h2 : 2 ∣ n
  · have hev : Even n := even_iff_two_dvd.mpr h2
    by_cases hm : n / 2 ∈ A <;> simp [h2, hev, hm]
  · have hnev : ¬ Even n := fun hev => h2 (even_iff_two_dvd.mp hev)
    simp [h2, hnev]

/-- Decomposition of `R1 A n` in terms of `R2 A n` and the diagonal term:
$R_1(A, n) = 2 R_2(A, n) + \mathbf{1}_{2 \mid n \land n/2 \in A}$. -/
theorem R1_eq_two_mul_R2_add_ite (A : Set ℕ) (n : ℕ) [Decidable (Even n ∧ n / 2 ∈ A)] :
    R1 A n = 2 * R2 A n + (if Even n ∧ n / 2 ∈ A then 1 else 0) := by
  rw [R1_def, R2_def, Set.sumRepCount_self_eq_two_mul_strictSumRepCount_add_indicator,
    diag_indicator_eq_ite]

/-- Relation between `R3 A n` and `R2 A n`:
$R_3(A, n) = R_2(A, n) + \mathbf{1}_{2 \mid n \land n/2 \in A}$. -/
theorem R3_eq_R2_add_ite (A : Set ℕ) (n : ℕ) [Decidable (Even n ∧ n / 2 ∈ A)] :
    R3 A n = R2 A n + (if Even n ∧ n / 2 ∈ A then 1 else 0) := by
  rw [R3_def, R2_def, Set.weakSumRepCount_eq_strictSumRepCount_add_indicator,
    diag_indicator_eq_ite]

/-- For `A = posNats`, `countingFun posNats n = n`. -/
@[simp]
theorem countingFun_posNats (n : ℕ) : countingFun posNats n = n := by
  rw [countingFun_def, Dynamics.prefixCardIcc_def]
  have hinter : posNats ∩ Set.Icc 1 n = Set.Icc 1 n := by
    ext x; simp only [Set.mem_inter_iff, mem_posNats, Set.mem_Icc, and_iff_right_iff_imp]; omega
  rw [hinter, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- Finset-filter formula for `countingFun A n` when membership in `A` is decidable. -/
theorem countingFun_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    countingFun A n = ((Finset.Icc 1 n).filter (· ∈ A)).card :=
  Dynamics.prefixCardIcc_eq_card_filter A n

/-! ### The Rudin–Shapiro set, density, and polynomial bounds -/

/-- The Rudin–Shapiro set
$A = \{n \in \mathbb{N} \mid n > 0 \land \varepsilon_{\mathrm{RS}}(n - 1) = 1\}$
(`main.tex:119`). -/
@[nolint defsWithUnderscore, expose] def rsSet : Set ℕ :=
  {n : ℕ | 0 < n ∧ TauCeti.rudinShapiroSign (n - 1) = 1}

/-- Unfolding lemma for `rsSet`. -/
theorem rsSet_def : rsSet = {n : ℕ | 0 < n ∧ TauCeti.rudinShapiroSign (n - 1) = 1} := rfl

/-- Membership characterization for `rsSet`. -/
@[simp]
theorem mem_rsSet {n : ℕ} : n ∈ rsSet ↔ 0 < n ∧ TauCeti.rudinShapiroSign (n - 1) = 1 := Iff.rfl

/-- Every element of `rsSet` is a positive integer. -/
theorem rsSet_subset_posNats : rsSet ⊆ posNats := fun _ hn => hn.1

/-- Witness `1 ∈ rsSet` (`0 < 1` and `ε_RS(0) = 1`). -/
theorem one_mem_rsSet : 1 ∈ rsSet := by simp [mem_rsSet]

/-- Witness `4 ∉ rsSet` (`ε_RS(3) = -1`). -/
theorem four_not_mem_rsSet : 4 ∉ rsSet := by
  rw [mem_rsSet]
  intro ⟨_, h⟩
  have h3 : TauCeti.rudinShapiroSign 3 = -1 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, TauCeti.rudinShapiroSign_two_mul_add_one,
      TauCeti.rudinShapiroSign_one]
    norm_num
  rw [show (4 : ℕ) - 1 = 3 from rfl, h3] at h
  norm_num at h

/-- The Rudin–Shapiro set `rsSet` is infinite (containing `2 ^ k + 1` for all `k`). -/
theorem rsSet_infinite : rsSet.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k + 1) ?_ ?_
  · intro a b hab; dsimp only at hab
    exact Nat.pow_right_injective (by decide) (by omega : (2 : ℕ) ^ a = 2 ^ b)
  · intro k; simp [mem_rsSet]

private lemma rudinShapiroSign_eq_one_or_neg_one (n : ℕ) :
    TauCeti.rudinShapiroSign n = 1 ∨ TauCeti.rudinShapiroSign n = -1 := by
  rw [TauCeti.rudinShapiroSign_def]; cases TauCeti.rudinShapiro n <;> simp

private lemma countingFun_rsSet_succ (N : ℕ) :
    2 * (countingFun rsSet (N + 1) : ℤ) =
      2 * (countingFun rsSet N : ℤ) + 1 + TauCeti.rudinShapiroSign N := by
  rw [countingFun_def, countingFun_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
  have hfin : (rsSet ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hmem_not : N + 1 ∉ rsSet ∩ Set.Icc 1 N := fun ⟨_, _, hle⟩ => by omega
  by_cases hN : TauCeti.rudinShapiroSign N = 1
  · have hins : rsSet ∩ Set.Icc 1 (N + 1) = insert (N + 1) (rsSet ∩ Set.Icc 1 N) := by
      ext x; simp only [Set.mem_inter_iff, mem_rsSet, Set.mem_Icc, Set.mem_insert_iff]
      constructor
      · rintro ⟨hx, hx1, hxN⟩
        rcases eq_or_lt_of_le hxN with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hx1, Nat.lt_succ_iff.mp hlt⟩
      · rintro (rfl | ⟨hx, hx1, hxN⟩)
        · exact ⟨⟨Nat.succ_pos N, by simpa using hN⟩, Nat.succ_pos N, le_rfl⟩
        · exact ⟨hx, hx1, Nat.le_succ_of_le hxN⟩
    rw [hins, Set.ncard_insert_of_notMem hmem_not hfin, Nat.cast_add, Nat.cast_one, hN]; ring
  · have hneg : TauCeti.rudinShapiroSign N = -1 :=
      (rudinShapiroSign_eq_one_or_neg_one N).resolve_left hN
    have heq : rsSet ∩ Set.Icc 1 (N + 1) = rsSet ∩ Set.Icc 1 N := by
      ext x; simp only [Set.mem_inter_iff, mem_rsSet, Set.mem_Icc]
      constructor
      · rintro ⟨hx, hx1, hxN⟩
        rcases eq_or_lt_of_le hxN with rfl | hlt
        · exact False.elim (hN (by simpa using hx.2))
        · exact ⟨hx, hx1, Nat.lt_succ_iff.mp hlt⟩
      · rintro ⟨hx, hx1, hxN⟩; exact ⟨hx, hx1, Nat.le_succ_of_le hxN⟩
    rw [heq, hneg]; ring

/-- Exact prefix counting identity $2 A(N) = N + S(N)$ for the Rudin–Shapiro set. -/
theorem countingFun_rsSet_formula (N : ℕ) :
    2 * (countingFun rsSet N : ℤ) = (N : ℤ) + TauCeti.rudinShapiroSum N := by
  induction N with
  | zero => simp [countingFun_def]
  | succ N ih =>
    rw [countingFun_rsSet_succ N, ih, TauCeti.rudinShapiroSum_succ, Nat.cast_add, Nat.cast_one]
    ring

/-- The Rudin–Shapiro set `rsSet` has natural density `1 / 2` (`main.tex:227`). -/
theorem rsSet_hasNaturalDensity : HasNaturalDensity rsSet (1 / 2) := by
  rw [hasNaturalDensity_def]
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(countingFun rsSet N : ℝ) / (N : ℝ) - 1 / 2‖ ≤ 2 / Real.sqrt (N : ℝ) := by
    rw [eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hform : (2 : ℝ) * (countingFun rsSet N : ℝ) =
        (N : ℝ) + (TauCeti.rudinShapiroSum N : ℝ) := by exact_mod_cast countingFun_rsSet_formula N
    have hdiff : (countingFun rsSet N : ℝ) / (N : ℝ) - 1 / 2 =
        (TauCeti.rudinShapiroSum N : ℝ) / (2 * (N : ℝ)) := by field_simp [hNpos.ne']; linarith
    have hsq : (TauCeti.rudinShapiroSum N : ℝ) ^ 2 ≤ 16 * (N : ℝ) := by
      exact_mod_cast TauCeti.rudinShapiroSum_sq_le N
    have habs : |(TauCeti.rudinShapiroSum N : ℝ)| ≤ 4 * Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((TauCeti.rudinShapiroSum N : ℝ) ^ 2)
          ≤ Real.sqrt (4 ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = 4 * Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    calc |(TauCeti.rudinShapiroSum N : ℝ)| / (2 * (N : ℝ))
        ≤ (4 * Real.sqrt (N : ℝ)) / (2 * (N : ℝ)) := div_le_div_of_nonneg_right habs (by positivity)
      _ = 2 / Real.sqrt (N : ℝ) := by
        have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        field_simp [hsqrt_pos.ne']; nlinarith [hsqN]
  have htend : Tendsto (fun N : ℕ => 2 / Real.sqrt (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa using (squeeze_zero_norm' hbound htend).add_const (1 / 2 : ℝ)

/-- The `m`-th partial Rudin–Shapiro polynomial $P_m(z) = \sum_{i=0}^{m-1} p_i z^i$
(`main.tex:104`). -/
@[nolint defsWithUnderscore, expose] def rsPoly (m : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range m, (TauCeti.rudinShapiroSign i : ℂ) * z ^ i

/-- Unfolding lemma for `rsPoly`. -/
theorem rsPoly_def (m : ℕ) (z : ℂ) :
    rsPoly m z = ∑ i ∈ Finset.range m, (TauCeti.rudinShapiroSign i : ℂ) * z ^ i := rfl

/-- The empty partial Rudin–Shapiro polynomial vanishes. -/
@[simp]
theorem rsPoly_zero (z : ℂ) : rsPoly 0 z = 0 := by simp [rsPoly]

/-- For dyadic lengths $m = 2^N$, `rsPoly (2 ^ N) z` coincides with `TauCeti.rudinShapiroPolyP N z`
(`main.tex:88`). -/
theorem rsPoly_two_pow (N : ℕ) (z : ℂ) :
    rsPoly (2 ^ N) z = TauCeti.rudinShapiroPolyP N z := by
  rw [rsPoly_def, TauCeti.rudinShapiroPolyP_def]

private lemma rudinShapiroPolyP_star (N : ℕ) (z : ℂ) :
    TauCeti.rudinShapiroPolyP N (star z) = star (TauCeti.rudinShapiroPolyP N z) := by
  rw [TauCeti.rudinShapiroPolyP_def, TauCeti.rudinShapiroPolyP_def, star_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [star_mul']

private lemma rudinShapiroPolyQ_star (N : ℕ) (z : ℂ) :
    TauCeti.rudinShapiroPolyQ N (star z) = star (TauCeti.rudinShapiroPolyQ N z) := by
  rw [TauCeti.rudinShapiroPolyQ_def, TauCeti.rudinShapiroPolyQ_def, star_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [star_mul']

private lemma norm_sq_rudinShapiroPolyP_add_Q (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖TauCeti.rudinShapiroPolyP N z‖ ^ 2 + ‖TauCeti.rudinShapiroPolyQ N z‖ ^ 2 =
      (2 : ℝ) ^ (N + 1) := by
  have hmul : z * star z = 1 := by
    have h := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one] at h
    simpa only [starRingEnd_apply] using h
  have hid := TauCeti.rudinShapiroPolyP_mul_add_rudinShapiroPolyQ_mul_of_mul_eq_one N hmul
  rw [rudinShapiroPolyP_star, rudinShapiroPolyQ_star] at hid
  have hre := congrArg Complex.re hid
  have hmulre (w : ℂ) : (w * star w).re = ‖w‖ ^ 2 := by
    have h := congrArg Complex.re (Complex.mul_conj w)
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_re] at h
    simpa only [starRingEnd_apply] using h
  have hrhs : ((2 : ℂ) ^ (N + 1)).re = (2 : ℝ) ^ (N + 1) := by norm_cast
  rw [Complex.add_re, hmulre, hmulre, hrhs] at hre
  exact hre

/-- Unit-circle bound $|P_{2^N}(z)| \le \sqrt{2} (\sqrt{2})^N$ (`main.tex:82`). -/
theorem norm_rudinShapiroPolyP_le_of_norm_eq_one (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖TauCeti.rudinShapiroPolyP N z‖ ≤ Real.sqrt 2 * (Real.sqrt 2) ^ N := by
  have hsum := norm_sq_rudinShapiroPolyP_add_Q N hz
  have h2 : (Real.sqrt 2 * (Real.sqrt 2) ^ N) ^ 2 = (2 : ℝ) ^ (N + 1) := by
    rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt (by norm_num), pow_succ']
  nlinarith [sq_nonneg ‖TauCeti.rudinShapiroPolyQ N z‖, norm_nonneg (TauCeti.rudinShapiroPolyP N z),
    show (0 : ℝ) ≤ Real.sqrt 2 * (Real.sqrt 2) ^ N by positivity]

/-- Unit-circle bound $|Q_{2^N}(z)| \le \sqrt{2} (\sqrt{2})^N$ (`main.tex:82`). -/
theorem norm_rudinShapiroPolyQ_le_of_norm_eq_one (N : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖TauCeti.rudinShapiroPolyQ N z‖ ≤ Real.sqrt 2 * (Real.sqrt 2) ^ N := by
  have hsum := norm_sq_rudinShapiroPolyP_add_Q N hz
  have h2 : (Real.sqrt 2 * (Real.sqrt 2) ^ N) ^ 2 = (2 : ℝ) ^ (N + 1) := by
    rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt (by norm_num), pow_succ']
  nlinarith [sq_nonneg ‖TauCeti.rudinShapiroPolyP N z‖, norm_nonneg (TauCeti.rudinShapiroPolyQ N z),
    show (0 : ℝ) ≤ Real.sqrt 2 * (Real.sqrt 2) ^ N by positivity]

/-- Dyadic block sum identity for shifted Rudin–Shapiro polynomials. -/
theorem rsSign_dyadic_block_sum (r : ℕ) :
    ∀ k : ℕ, ∀ z : ℂ,
      ∑ j ∈ Finset.range (2 ^ r), (TauCeti.rudinShapiroSign (k * 2 ^ r + j) : ℂ) * z ^ j =
        (TauCeti.rudinShapiroSign k : ℂ) *
          (if Even k then TauCeti.rudinShapiroPolyP r z else TauCeti.rudinShapiroPolyQ r z) := by
  induction r with
  | zero => intro k z; simp
  | succ r ih =>
    intro k z
    have hsplit :
        ∑ j ∈ Finset.range (2 ^ (r + 1)),
            (TauCeti.rudinShapiroSign (k * 2 ^ (r + 1) + j) : ℂ) * z ^ j =
          (∑ j ∈ Finset.range (2 ^ r),
              (TauCeti.rudinShapiroSign ((2 * k) * 2 ^ r + j) : ℂ) * z ^ j) +
            z ^ (2 ^ r) * ∑ j ∈ Finset.range (2 ^ r),
              (TauCeti.rudinShapiroSign ((2 * k + 1) * 2 ^ r + j) : ℂ) * z ^ j := by
      rw [pow_succ', two_mul, Finset.sum_range_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by
          rw [show k * (2 ^ r + 2 ^ r) + j = 2 * k * 2 ^ r + j by ring]
      · exact Finset.sum_congr rfl fun j _ => by
          rw [show k * (2 ^ r + 2 ^ r) + (2 ^ r + j) = (2 * k + 1) * 2 ^ r + j by ring, pow_add]
          ring
    rw [hsplit, ih (2 * k) z, ih (2 * k + 1) z]
    have heven : Even (2 * k) := ⟨k, by ring⟩
    have hodd : ¬ Even (2 * k + 1) := fun ⟨m, hm⟩ => by omega
    simp only [heven, ↓reduceIte, hodd, TauCeti.rudinShapiroSign_two_mul,
      TauCeti.rudinShapiroSign_two_mul_add_one]
    push_cast
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte, TauCeti.rudinShapiroPolyP_succ, hk.neg_one_pow]; ring
    · simp only [hk, ↓reduceIte, TauCeti.rudinShapiroPolyQ_succ,
        (Nat.not_even_iff_odd.mp hk).neg_one_pow]; ring

/-- Binary-splitting norm bound on shifted partial Rudin–Shapiro sums of length `< 2 ^ (b + 1)`
when `‖z‖ = 1`. -/
theorem norm_rsSign_block_sum_le :
    ∀ b k m : ℕ, m < 2 ^ (b + 1) → ∀ {z : ℂ}, ‖z‖ = 1 →
      ‖∑ j ∈ Finset.range m, (TauCeti.rudinShapiroSign (k * 2 ^ (b + 1) + j) : ℂ) * z ^ j‖ ≤
        ∑ r ∈ Finset.range (b + 1), Real.sqrt 2 * (Real.sqrt 2) ^ r
  | 0, k, m, hm, z, hz => by
    rcases show m = 0 ∨ m = 1 by omega with rfl | rfl
    · simp [Real.sqrt_nonneg]
    · have hsign : ‖(TauCeti.rudinShapiroSign (k * 2) : ℂ)‖ = 1 := by
        rcases rudinShapiroSign_eq_one_or_neg_one (k * 2) with h1 | h1 <;> simp [h1]
      have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        add_zero]
      rwa [hsign]
  | b + 1, k, m, hm, z, hz => by
    by_cases hlt : m < 2 ^ (b + 1)
    · have hid :
          ∑ j ∈ Finset.range m, (TauCeti.rudinShapiroSign (k * 2 ^ (b + 2) + j) : ℂ) * z ^ j =
            ∑ j ∈ Finset.range m,
              (TauCeti.rudinShapiroSign ((2 * k) * 2 ^ (b + 1) + j) : ℂ) * z ^ j :=
        Finset.sum_congr rfl fun j _ => by
          rw [show k * 2 ^ (b + 2) + j = 2 * k * 2 ^ (b + 1) + j by rw [pow_succ']; ring]
      rw [hid]
      exact (norm_rsSign_block_sum_le b (2 * k) m hlt hz).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
          fun _ _ _ => by positivity)
    · have hle : 2 ^ (b + 1) ≤ m := le_of_not_gt hlt
      set m' := m - 2 ^ (b + 1)
      have hm_eq : m = 2 ^ (b + 1) + m' := (Nat.add_sub_cancel' hle).symm
      have hm' : m' < 2 ^ (b + 1) := by
        have : 2 ^ (b + 2) = 2 ^ (b + 1) + 2 ^ (b + 1) := by rw [pow_succ', two_mul]
        omega
      have hsplit :
          ∑ j ∈ Finset.range m, (TauCeti.rudinShapiroSign (k * 2 ^ (b + 2) + j) : ℂ) * z ^ j =
            (∑ j ∈ Finset.range (2 ^ (b + 1)),
                (TauCeti.rudinShapiroSign ((2 * k) * 2 ^ (b + 1) + j) : ℂ) * z ^ j) +
              z ^ (2 ^ (b + 1)) * ∑ j ∈ Finset.range m',
                (TauCeti.rudinShapiroSign ((2 * k + 1) * 2 ^ (b + 1) + j) : ℂ) * z ^ j := by
        rw [hm_eq, Finset.sum_range_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by
            rw [show k * 2 ^ (b + 2) + j = 2 * k * 2 ^ (b + 1) + j by rw [pow_succ']; ring]
        · exact Finset.sum_congr rfl fun j _ => by
            rw [show k * 2 ^ (b + 2) + (2 ^ (b + 1) + j) = (2 * k + 1) * 2 ^ (b + 1) + j by
              rw [pow_succ']; ring, pow_add]; ring
      have hfirst :
          ‖∑ j ∈ Finset.range (2 ^ (b + 1)),
              (TauCeti.rudinShapiroSign ((2 * k) * 2 ^ (b + 1) + j) : ℂ) * z ^ j‖ ≤
            Real.sqrt 2 * (Real.sqrt 2) ^ (b + 1) := by
        rw [rsSign_dyadic_block_sum (b + 1) (2 * k) z, norm_mul]
        have hsign : ‖(TauCeti.rudinShapiroSign (2 * k) : ℂ)‖ = 1 := by
          rcases rudinShapiroSign_eq_one_or_neg_one (2 * k) with h1 | h1 <;> simp [h1]
        rw [hsign, one_mul]
        split_ifs
        · exact norm_rudinShapiroPolyP_le_of_norm_eq_one (b + 1) hz
        · exact norm_rudinShapiroPolyQ_le_of_norm_eq_one (b + 1) hz
      have hsecond :
          ‖z ^ (2 ^ (b + 1)) * ∑ j ∈ Finset.range m',
                (TauCeti.rudinShapiroSign ((2 * k + 1) * 2 ^ (b + 1) + j) : ℂ) * z ^ j‖ ≤
            ∑ r ∈ Finset.range (b + 1), Real.sqrt 2 * (Real.sqrt 2) ^ r := by
        rw [norm_mul, norm_pow, hz, one_pow, one_mul]
        exact norm_rsSign_block_sum_le b (2 * k + 1) m' hm' hz
      rw [hsplit, show b + 2 = (b + 1) + 1 from rfl, Finset.sum_range_succ,
        add_comm _ (Real.sqrt 2 * _)]
      exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)

private lemma sum_sqrt_two_pow_le (b : ℕ) :
    ∑ r ∈ Finset.range (b + 1), Real.sqrt 2 * (Real.sqrt 2) ^ r ≤
      (2 + 2 * Real.sqrt 2) * (Real.sqrt 2) ^ b := by
  induction b with
  | zero => simp; linarith [Real.sqrt_nonneg 2]
  | succ b ih =>
    rw [Finset.sum_range_succ]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : (2 + 2 * Real.sqrt 2) * (Real.sqrt 2) ^ b +
        Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2) ^ b) =
        (2 + 2 * Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2) ^ b := by ring
    have h2 : (2 + 2 * Real.sqrt 2) * (Real.sqrt 2 * (Real.sqrt 2) ^ b) =
        ((2 + 2 * Real.sqrt 2) * Real.sqrt 2) * (Real.sqrt 2) ^ b := by ring
    have hcoeff : 2 + 2 * Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 2 =
        (2 + 2 * Real.sqrt 2) * Real.sqrt 2 := by nlinarith [hsq]
    calc (∑ r ∈ Finset.range (b + 1), Real.sqrt 2 * (Real.sqrt 2) ^ r) +
          Real.sqrt 2 * (Real.sqrt 2) ^ (b + 1)
        ≤ (2 + 2 * Real.sqrt 2) * (Real.sqrt 2) ^ b +
            Real.sqrt 2 * (Real.sqrt 2) ^ (b + 1) := add_le_add ih le_rfl
      _ = (2 + 2 * Real.sqrt 2) * (Real.sqrt 2) ^ (b + 1) := by rw [pow_succ', h1, h2, hcoeff]

/-- Unit-circle bound for arbitrary partial Rudin–Shapiro polynomials:
$\|P_m(z)\| \le (2 + 2\sqrt{2})\sqrt{m}$ for $\|z\| = 1$ (`main.tex:115`). -/
theorem norm_rsPoly_le_of_norm_eq_one {m : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖rsPoly m z‖ ≤ (2 + 2 * Real.sqrt 2) * Real.sqrt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · set b := Nat.log 2 m
    have hlow : 2 ^ b ≤ m := Nat.pow_log_le_self 2 hm.ne'
    have hhigh : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hpoly : rsPoly m z =
        ∑ j ∈ Finset.range m,
          (TauCeti.rudinShapiroSign (0 * 2 ^ (b + 1) + j) : ℂ) * z ^ j := by simp [rsPoly_def]
    have hpow_le : (Real.sqrt 2) ^ b ≤ Real.sqrt m := by
      have hsq : ((Real.sqrt 2) ^ b) ^ 2 ≤ (m : ℝ) := by
        rw [← pow_mul, mul_comm b 2, pow_mul, Real.sq_sqrt (by norm_num)]
        exact_mod_cast hlow
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.sqrt 2) ^ b)]
      exact Real.sqrt_le_sqrt hsq
    rw [hpoly]
    exact (norm_rsSign_block_sum_le b 0 m hhigh hz).trans
      ((sum_sqrt_two_pow_le b).trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))

private lemma rsPoly_abel_summation (r w : ℂ) :
    ∀ n : ℕ,
      rsPoly (n + 1) (r * w) =
        r ^ n * rsPoly (n + 1) w +
          ∑ i ∈ Finset.range n, (r ^ i - r ^ (i + 1)) * rsPoly (i + 1) w
  | 0 => by simp [rsPoly_def]
  | n + 1 => by
    have ih := rsPoly_abel_summation r w n
    have h1 : rsPoly (n + 2) (r * w) =
        rsPoly (n + 1) (r * w) + (TauCeti.rudinShapiroSign (n + 1) : ℂ) * (r * w) ^ (n + 1) := by
      simp [rsPoly_def, Finset.sum_range_succ]
    have h2 : rsPoly (n + 2) w =
        rsPoly (n + 1) w + (TauCeti.rudinShapiroSign (n + 1) : ℂ) * w ^ (n + 1) := by
      simp [rsPoly_def, Finset.sum_range_succ]
    rw [h1, ih, Finset.sum_range_succ, h2, mul_pow]; ring

/-- Extension of the partial Rudin–Shapiro polynomial bound to the closed unit disk $\|z\| \le 1$
via summation by parts (`main.tex:117`). -/
theorem norm_rsPoly_le_of_norm_le_one {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖rsPoly m z‖ ≤ (2 + 2 * Real.sqrt 2) * Real.sqrt m := by
  rcases m with _ | n
  · simp
  · by_cases hz0 : z = 0
    · subst hz0
      have hval : rsPoly (n + 1) 0 = 1 := by rw [rsPoly_def, Finset.sum_range_succ']; simp
      rw [hval, norm_one]
      have h1m : (1 : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos n)
      nlinarith [Real.sqrt_nonneg 2]
    · set r : ℝ := ‖z‖
      have hrpos : 0 < r := norm_pos_iff.mpr hz0
      set w : ℂ := z / (r : ℂ)
      have hw : ‖w‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrpos.le, div_self hrpos.ne']
      have hzw : (r : ℂ) * w = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hrpos.ne')
      rw [← hzw, rsPoly_abel_summation (r : ℂ) w n]
      set C : ℝ := (2 + 2 * Real.sqrt 2) * Real.sqrt ((n + 1 : ℕ) : ℝ)
      have hC0 : 0 ≤ C := by positivity
      have hmain : ‖(r : ℂ) ^ n * rsPoly (n + 1) w‖ ≤ r ^ n * C := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrpos.le]
        exact mul_le_mul_of_nonneg_left (norm_rsPoly_le_of_norm_eq_one hw) (by positivity)
      have htail :
          ‖∑ i ∈ Finset.range n, ((r : ℂ) ^ i - (r : ℂ) ^ (i + 1)) * rsPoly (i + 1) w‖ ≤
            ∑ i ∈ Finset.range n, (r ^ i - r ^ (i + 1)) * C := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hdiff_nn : 0 ≤ r ^ i - r ^ (i + 1) := by
          have : r ^ (i + 1) ≤ r ^ i := pow_le_pow_of_le_one hrpos.le hz (Nat.le_succ i)
          linarith
        have hcoef : ‖(r : ℂ) ^ i - (r : ℂ) ^ (i + 1)‖ = r ^ i - r ^ (i + 1) := by
          rw [show (r : ℂ) ^ i - (r : ℂ) ^ (i + 1) = ((r ^ i - r ^ (i + 1) : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
        have hpoly_i : ‖rsPoly (i + 1) w‖ ≤ C :=
          (norm_rsPoly_le_of_norm_eq_one hw).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hi_lt.le)) (by positivity))
        rw [norm_mul, hcoef]
        exact mul_le_mul_of_nonneg_left hpoly_i hdiff_nn
      have htelescope : ∑ i ∈ Finset.range n, (r ^ i - r ^ (i + 1)) = 1 - r ^ n := by
        simpa using Finset.sum_range_sub' (fun i => r ^ i) n
      calc ‖(r : ℂ) ^ n * rsPoly (n + 1) w +
              ∑ i ∈ Finset.range n, ((r : ℂ) ^ i - (r : ℂ) ^ (i + 1)) * rsPoly (i + 1) w‖
          ≤ r ^ n * C + ∑ i ∈ Finset.range n, (r ^ i - r ^ (i + 1)) * C :=
            (norm_add_le _ _).trans (add_le_add hmain htail)
        _ = C := by rw [← Finset.sum_mul, ← add_mul, htelescope]; ring

/-! ### Sárközy's question for $R_1$ -/

/-- Negative answer to Sárközy's question for $i = 1$: no two sets of positive integers with
infinite symmetric difference can have $R_1(A, n) = R_1(B, n)$ for all sufficiently large $n$
(`main.tex:243-251`). -/
theorem sarkozy_case_one_impossible (A B : Set ℕ) (hA : A ⊆ posNats) (hB : B ⊆ posNats)
    (hinf : (symmDiff A B).Infinite) :
    ¬ ∃ n₀ : ℕ, ∀ n > n₀, R1 A n = R1 B n := by
  rintro ⟨n₀, hn₀⟩
  obtain ⟨a, ha_mem, ha_gt⟩ := hinf.exists_gt n₀
  classical
  have hev : Even (2 * a) := ⟨a, by omega⟩
  have hdiv : (2 * a) / 2 = a := by omega
  rw [symmDiff_eq_sup_sdiff_inf] at ha_mem
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, not_and] at ha_mem
  rcases ha_mem with ⟨haA | haB, hnot⟩
  · have haB : a ∉ B := fun h => hnot haA h
    have ha_pos : 0 < a := hA haA
    have h2a : R1 A (2 * a) = R1 B (2 * a) := hn₀ (2 * a) (lt_trans ha_gt (by omega))
    rw [R1_eq_two_mul_R2_add_ite, R1_eq_two_mul_R2_add_ite] at h2a
    simp only [hev, hdiv, haA, haB, and_self, and_false, ↓reduceIte] at h2a; omega
  · have haA : a ∉ A := fun h => hnot h haB
    have ha_pos : 0 < a := hB haB
    have h2a : R1 A (2 * a) = R1 B (2 * a) := hn₀ (2 * a) (lt_trans ha_gt (by omega))
    rw [R1_eq_two_mul_R2_add_ite, R1_eq_two_mul_R2_add_ite] at h2a
    simp only [hev, hdiv, haA, haB, and_self, and_false, ↓reduceIte] at h2a; omega

/-! ### Shifted Thue–Morse sequence and block-reversal symmetry -/

/-- The shifted $\pm 1$-valued Thue–Morse sequence $t_n = m_{n-1}$ for $n \ge 1$ and $t_0 = 0$
(`main.tex:263`). -/
@[nolint defsWithUnderscore, expose] def thueMorseSeq (n : ℕ) : ℤ :=
  if n = 0 then 0 else TauCeti.thueMorseSign (n - 1)

/-- Unfolding lemma for `thueMorseSeq`. -/
theorem thueMorseSeq_def (n : ℕ) :
    thueMorseSeq n = if n = 0 then 0 else TauCeti.thueMorseSign (n - 1) := rfl

/-- Value of `thueMorseSeq` at $0$. -/
@[simp]
theorem thueMorseSeq_zero : thueMorseSeq 0 = 0 := rfl

/-- Base value $t_1 = 1$ (`main.tex:265`). -/
@[simp]
theorem thueMorseSeq_one : thueMorseSeq 1 = 1 := by simp [thueMorseSeq]

/-- Odd-index recurrence $t_{2n - 1} = t_n$ for $n \ge 1$ (`main.tex:265`). -/
theorem thueMorseSeq_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    thueMorseSeq (2 * n - 1) = thueMorseSeq n := by
  have h1 : 2 * n - 1 ≠ 0 := by omega
  have h2 : n ≠ 0 := by omega
  simp only [thueMorseSeq, h1, h2, ↓reduceIte]
  rw [show 2 * n - 1 - 1 = 2 * (n - 1) by omega, TauCeti.thueMorseSign_two_mul]

/-- Even-index recurrence $t_{2n} = -t_n$ for $n \ge 1$ (`main.tex:265`). -/
theorem thueMorseSeq_two_mul {n : ℕ} (hn : 1 ≤ n) :
    thueMorseSeq (2 * n) = -thueMorseSeq n := by
  have h1 : 2 * n ≠ 0 := by omega
  have h2 : n ≠ 0 := by omega
  simp only [thueMorseSeq, h1, h2, ↓reduceIte]
  rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, TauCeti.thueMorseSign_two_mul_add_one]

/-- Block-reversal symmetry $m_{2^k - 1 - l} = (-1)^k m_l$ for $l < 2^k$
(`main.tex:319-326`). -/
theorem thueMorseSign_two_pow_sub_one_sub {k l : ℕ} (hl : l < 2 ^ k) :
    TauCeti.thueMorseSign (2 ^ k - 1 - l) = (-1 : ℤ) ^ k * TauCeti.thueMorseSign l := by
  induction k generalizing l with
  | zero =>
    obtain rfl : l = 0 := by simpa using hl
    simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : l < 2 ^ k
    · have hr : 2 ^ k - 1 - l < 2 ^ k := by have := Nat.two_pow_pos k; omega
      rw [show 2 ^ (k + 1) - 1 - l = 2 ^ k + (2 ^ k - 1 - l) by omega,
        TauCeti.thueMorseSign_two_pow_add hr, ih hlt, pow_succ]; ring
    · let r := l - 2 ^ k
      have hr : r < 2 ^ k := by omega
      rw [show 2 ^ (k + 1) - 1 - l = 2 ^ k - 1 - r by omega, ih hr,
        show l = 2 ^ k + r by omega, TauCeti.thueMorseSign_two_pow_add hr, pow_succ]; ring

private lemma thueMorseSign_eq_one_or_neg_one (n : ℕ) :
    TauCeti.thueMorseSign n = 1 ∨ TauCeti.thueMorseSign n = -1 := by
  rw [TauCeti.thueMorseSign_def]; cases TauCeti.thueMorse n <;> simp

/-! ### The Thue–Morse partition sets -/

/-- The first Thue–Morse set $A = \{n \in \mathbb{N}_{>0} \mid t_n = 1\}$ (`main.tex:269`). -/
@[nolint defsWithUnderscore, expose] def tmSetA : Set ℕ :=
  {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = 1}

/-- Unfolding lemma for `tmSetA`. -/
theorem tmSetA_def : tmSetA = {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = 1} := rfl

/-- The second Thue–Morse set $B = \{n \in \mathbb{N}_{>0} \mid t_n = -1\}$ (`main.tex:269`). -/
@[nolint defsWithUnderscore, expose] def tmSetB : Set ℕ :=
  {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = -1}

/-- Unfolding lemma for `tmSetB`. -/
theorem tmSetB_def : tmSetB = {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = -1} := rfl

/-- Membership characterization for `tmSetA`. -/
@[simp]
theorem mem_tmSetA {n : ℕ} : n ∈ tmSetA ↔ 0 < n ∧ TauCeti.thueMorseSign (n - 1) = 1 := Iff.rfl

/-- Membership characterization for `tmSetB`. -/
@[simp]
theorem mem_tmSetB {n : ℕ} : n ∈ tmSetB ↔ 0 < n ∧ TauCeti.thueMorseSign (n - 1) = -1 := Iff.rfl

/-- Membership in `tmSetA` in terms of `thueMorseSeq`. -/
theorem mem_tmSetA_iff_thueMorseSeq {n : ℕ} : n ∈ tmSetA ↔ thueMorseSeq n = 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [mem_tmSetA, thueMorseSeq, hn, Nat.pos_of_ne_zero hn]

/-- Membership in `tmSetB` in terms of `thueMorseSeq`. -/
theorem mem_tmSetB_iff_thueMorseSeq {n : ℕ} : n ∈ tmSetB ↔ thueMorseSeq n = -1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [mem_tmSetB, thueMorseSeq, hn, Nat.pos_of_ne_zero hn]

/-- `tmSetA` consists of positive integers. -/
theorem tmSetA_subset_posNats : tmSetA ⊆ posNats := fun _ h => h.1

/-- `tmSetB` consists of positive integers. -/
theorem tmSetB_subset_posNats : tmSetB ⊆ posNats := fun _ h => h.1

/-- `tmSetA` and `tmSetB` are disjoint. -/
theorem tmSetA_disjoint_tmSetB : Disjoint tmSetA tmSetB := by
  rw [Set.disjoint_left]; intro n hA hB; rw [mem_tmSetA] at hA; rw [mem_tmSetB] at hB; omega

/-- `tmSetA` and `tmSetB` partition `posNats`. -/
theorem tmSetA_union_tmSetB : tmSetA ∪ tmSetB = posNats := by
  ext n; simp only [Set.mem_union, mem_tmSetA, mem_tmSetB, mem_posNats]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hn
    rcases thueMorseSign_eq_one_or_neg_one (n - 1) with h1 | h2
    · exact Or.inl ⟨hn, h1⟩
    · exact Or.inr ⟨hn, h2⟩

/-- Concrete witness: $1 \in A$. -/
theorem one_mem_tmSetA : 1 ∈ tmSetA := by simp [mem_tmSetA]

/-- Concrete witness: $2 \in B$. -/
theorem two_mem_tmSetB : 2 ∈ tmSetB := by simp [mem_tmSetB]

/-- `tmSetA` is infinite. -/
theorem tmSetA_infinite : tmSetA.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  let m := max n 1
  have h1 : 1 < 2 ^ m := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
    (Nat.pow_le_pow_right (by decide) (le_max_right n 1))
  refine ⟨2 ^ m + 2, ⟨by omega, ?_⟩, ?_⟩
  · rw [show 2 ^ m + 2 - 1 = 2 ^ m + 1 by omega, TauCeti.thueMorseSign_two_pow_add h1]; simp
  · have := Nat.lt_pow_self (by decide : 1 < 2) (n := m); have := le_max_left n 1; omega

/-- `tmSetB` is infinite. -/
theorem tmSetB_infinite : tmSetB.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ⟨2 ^ n + 1, ⟨Nat.succ_pos _, by simp⟩, ?_⟩
  have := Nat.lt_pow_self (by decide : 1 < 2) (n := n); omega

/-! ### Interval-bounded representation counts and Lemma 1 -/

/-- Number of pairs $(x, y) \in A \times A$ with $l + 1 \le x < y \le 2^k$ and $x + y = m$
(`main.tex:295-316`). -/
@[nolint defsWithUnderscore, expose] noncomputable def R2Bounded (A : Set ℕ) (l k m : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ l + 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2 ^ k ∧
    p.1 + p.2 = m}.ncard

/-- Unfolding lemma for `R2Bounded`. -/
theorem R2Bounded_def (A : Set ℕ) (l k m : ℕ) :
    R2Bounded A l k m =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ l + 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2 ^ k ∧
        p.1 + p.2 = m}.ncard := rfl

/-- First alternative of Lemma 1 (`main.tex:295-305`), with $n + 1 = 2^k + l + 1$. -/
@[nolint defsWithUnderscore, expose] def lemma1AltI (k l : ℕ) : Prop :=
  R2Bounded tmSetA l k (2 ^ k + l + 1) = R2 tmSetA (2 ^ k + 1 - l) ∧
    R2Bounded tmSetB l k (2 ^ k + l + 1) = R2 tmSetB (2 ^ k + 1 - l)

/-- Unfolding lemma for `lemma1AltI`. -/
theorem lemma1AltI_def (k l : ℕ) :
    lemma1AltI k l =
      (R2Bounded tmSetA l k (2 ^ k + l + 1) = R2 tmSetA (2 ^ k + 1 - l) ∧
        R2Bounded tmSetB l k (2 ^ k + l + 1) = R2 tmSetB (2 ^ k + 1 - l)) := rfl

/-- Second alternative of Lemma 1 (`main.tex:306-316`), with $n + 1 = 2^k + l + 1$. -/
@[nolint defsWithUnderscore, expose] def lemma1AltII (k l : ℕ) : Prop :=
  R2Bounded tmSetA l k (2 ^ k + l + 1) = R2 tmSetB (2 ^ k + 1 - l) ∧
    R2Bounded tmSetB l k (2 ^ k + l + 1) = R2 tmSetA (2 ^ k + 1 - l)

/-- Unfolding lemma for `lemma1AltII`. -/
theorem lemma1AltII_def (k l : ℕ) :
    lemma1AltII k l =
      (R2Bounded tmSetA l k (2 ^ k + l + 1) = R2 tmSetB (2 ^ k + 1 - l) ∧
        R2Bounded tmSetB l k (2 ^ k + l + 1) = R2 tmSetA (2 ^ k + 1 - l)) := rfl

private lemma r2Bounded_eq_r2_of_equiv {X Y : Set ℕ} (hY : Y ⊆ posNats)
    {k l : ℕ} (hl : l < 2 ^ k)
    (hmem : ∀ z, 1 ≤ z → z ≤ 2 ^ k → (z ∈ X ↔ 2 ^ k + 1 - z ∈ Y)) :
    R2Bounded X l k (2 ^ k + l + 1) = R2 Y (2 ^ k + 1 - l) := by
  rw [R2Bounded_def, R2_def, Set.strictSumRepCount_def]
  refine Set.ncard_congr (fun p _ => (2 ^ k + 1 - p.2, 2 ^ k + 1 - p.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hxX, hyX, hxlo, hlt, hyhi, hsum⟩
    refine ⟨(hmem y (by omega) hyhi).mp hyX, (hmem x (by omega) (by omega)).mp hxX,
      by omega, by omega⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨_, _, _, _, hy₁, _⟩ ⟨_, _, _, _, hy₂, _⟩ h
    simp only [Prod.mk.injEq] at h; ext <;> omega
  · rintro ⟨x', y'⟩ ⟨hx'Y, hy'Y, hlt', hsum'⟩
    have hx'pos : 1 ≤ x' := hY hx'Y
    have hy'pos : 1 ≤ y' := hY hy'Y
    let x := 2 ^ k + 1 - y'
    let y := 2 ^ k + 1 - x'
    have hx_eq : 2 ^ k + 1 - x = y' := by omega
    have hy_eq : 2 ^ k + 1 - y = x' := by omega
    refine ⟨(x, y), ⟨(hmem x (by omega) (by omega)).mpr (by rwa [hx_eq]),
      (hmem y (by omega) (by omega)).mpr (by rwa [hy_eq]),
      by omega, by omega, by omega, by omega⟩, ?_⟩
    ext <;> dsimp [x, y] <;> omega

private lemma tmSet_refl_iff {k z : ℕ} {s₁ s₂ : ℤ}
    (hs : s₂ = (-1 : ℤ) ^ k * s₁) (hz1 : 1 ≤ z) (hz2 : z ≤ 2 ^ k) :
    (0 < z ∧ TauCeti.thueMorseSign (z - 1) = s₁) ↔
      (0 < 2 ^ k + 1 - z ∧ TauCeti.thueMorseSign (2 ^ k + 1 - z - 1) = s₂) := by
  have hrev := thueMorseSign_two_pow_sub_one_sub (by omega : z - 1 < 2 ^ k)
  rw [show 2 ^ k - 1 - (z - 1) = 2 ^ k + 1 - z - 1 by omega] at hrev
  have hneg : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by rw [← pow_add, ← two_mul]; simp
  constructor <;> rintro ⟨_, h⟩ <;> refine ⟨by omega, ?_⟩
  · rw [hrev, h, hs]
  · have h1 : (-1 : ℤ) ^ k * TauCeti.thueMorseSign (z - 1) = s₂ := by rw [← hrev, h]
    have h2 := congrArg (((-1 : ℤ) ^ k) * ·) h1
    rw [← mul_assoc, hneg, one_mul, hs, ← mul_assoc, hneg, one_mul] at h2
    exact h2

/-- For even $k$, alternative (i) of Lemma 1 holds for all $0 \le l < 2^k$. -/
theorem lemma1_even {k l : ℕ} (hk : Even k) (hl : l < 2 ^ k) : lemma1AltI k l :=
  ⟨r2Bounded_eq_r2_of_equiv tmSetA_subset_posNats hl
      (fun _ => tmSet_refl_iff (by rw [hk.neg_one_pow, one_mul])),
    r2Bounded_eq_r2_of_equiv tmSetB_subset_posNats hl
      (fun _ => tmSet_refl_iff (by rw [hk.neg_one_pow, one_mul]))⟩

/-- For odd $k$, alternative (ii) of Lemma 1 holds for all $0 \le l < 2^k$. -/
theorem lemma1_odd {k l : ℕ} (hk : Odd k) (hl : l < 2 ^ k) : lemma1AltII k l :=
  ⟨r2Bounded_eq_r2_of_equiv tmSetB_subset_posNats hl
      (fun _ => tmSet_refl_iff (by rw [hk.neg_one_pow]; ring)),
    r2Bounded_eq_r2_of_equiv tmSetA_subset_posNats hl
      (fun _ => tmSet_refl_iff (by rw [hk.neg_one_pow]; ring))⟩

/-- Lemma 1 (`main.tex:291-317`), parity-resolved repair: for every $k > 0$ and $0 \le l < 2^k$,
at least one of the two alternatives (i) or (ii) holds (in fact (i) holds for even $k$ and (ii)
for odd $k$). -/
theorem lemma1 (k : ℕ) (_hk : 0 < k) (l : ℕ) (hl : l < 2 ^ k) :
    lemma1AltI k l ∨ lemma1AltII k l := by
  rcases Nat.even_or_odd k with hev | hodd
  · exact Or.inl (lemma1_even hev hl)
  · exact Or.inr (lemma1_odd hodd hl)

private lemma r2_tmSet_three_zero {s : ℤ} :
    R2 {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = s} 3 = 0 := by
  rw [R2_def, Set.strictSumRepCount_def]
  have h : {p : ℕ × ℕ | p.1 ∈ {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = s} ∧
      p.2 ∈ {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = s} ∧
      p.1 < p.2 ∧ p.1 + p.2 = 3} = ∅ := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hx0, hxs⟩ ⟨_, hys⟩ hlt hsum
    obtain rfl : x = 1 := by omega
    obtain rfl : y = 2 := by omega
    simp at hxs hys; linarith
  rw [h, Set.ncard_empty]

/-- Counterexample refuting the literal "exactly one" (`Xor`) quantifier in Lemma 1
(`main.tex:293`): at $k = 1, l = 0$, both `lemma1AltI 1 0` and `lemma1AltII 1 0` hold
simultaneously because all four counts equal $0$. -/
theorem lemma1_xor_counterexample : lemma1AltI 1 0 ∧ lemma1AltII 1 0 := by
  have hII : lemma1AltII 1 0 := lemma1_odd (by decide) (by decide)
  rw [lemma1AltII_def] at hII; norm_num at hII
  have hA3 : R2 tmSetA 3 = 0 := r2_tmSet_three_zero
  have hB3 : R2 tmSetB 3 = 0 := r2_tmSet_three_zero
  rw [hA3, hB3] at hII
  refine ⟨?_, ?_⟩
  · rw [lemma1AltI_def]; norm_num; rw [hA3, hB3]; exact hII
  · rw [lemma1AltII_def]; norm_num; rw [hA3, hB3]; exact hII

/-! ### Theorem 2: equal $R_2$ counts for the Thue–Morse partition -/

/-- Concrete witness: $R_2(A, 5) = 1$, witnessed by $(1, 4)$. -/
theorem R2_tmSetA_five : R2 tmSetA 5 = 1 := by
  rw [R2_def, Set.strictSumRepCount_def]
  have h : {p : ℕ × ℕ | p.1 ∈ tmSetA ∧ p.2 ∈ tmSetA ∧ p.1 < p.2 ∧ p.1 + p.2 = 5} =
      {(1, 4)} := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hlt, hsum⟩; rw [mem_tmSetA] at hx hy
      rcases show x = 1 ∨ x = 2 by omega with rfl | rfl
      · exact ⟨rfl, by omega⟩
      · simp at hx
    · rintro ⟨rfl, rfl⟩
      refine ⟨one_mem_tmSetA, ⟨by omega, ?_⟩, by omega, by omega⟩
      rw [show 4 - 1 = 2 * 1 + 1 by omega, TauCeti.thueMorseSign_two_mul_add_one,
        TauCeti.thueMorseSign_one]; ring
  rw [h, Set.ncard_singleton]

private noncomputable def R2Low (A : Set ℕ) (l m : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 1 ≤ p.1 ∧ p.1 ≤ l ∧ p.1 < p.2 ∧ p.1 + p.2 = m}.ncard

private lemma finite_r2Set_local (A : Set ℕ) (m : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = m}.Finite := by
  refine ((Finset.Iic m).finite_toSet.prod (Finset.Iic m).finite_toSet).subset ?_
  rintro ⟨x, y⟩ ⟨_, _, _, hsum⟩; simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Iic]
  exact ⟨by omega, by omega⟩

private lemma r2_eq_r2Low_add_r2Bounded (A : Set ℕ) (hA : A ⊆ posNats) (k l : ℕ) :
    R2 A (2 ^ k + l + 1) = R2Low A l (2 ^ k + l + 1) + R2Bounded A l k (2 ^ k + l + 1) := by
  rw [R2_def, Set.strictSumRepCount_def, R2Low, R2Bounded_def]
  let S := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = 2 ^ k + l + 1}
  let S₁ := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ 1 ≤ p.1 ∧ p.1 ≤ l ∧ p.1 < p.2 ∧
    p.1 + p.2 = 2 ^ k + l + 1}
  let S₂ := {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ l + 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2 ^ k ∧
    p.1 + p.2 = 2 ^ k + l + 1}
  have hSfin : S.Finite := finite_r2Set_local A (2 ^ k + l + 1)
  have hS₁fin : S₁.Finite := hSfin.subset fun _ h => ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hS₂fin : S₂.Finite := hSfin.subset fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  have hpart : S = S₁ ∪ S₂ := by
    ext ⟨x, y⟩; simp only [S, S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hy, hlt, hsum⟩; have hx1 : 1 ≤ x := hA hx
      by_cases hxl : x ≤ l
      · exact Or.inl ⟨hx, hy, hx1, hxl, hlt, hsum⟩
      · exact Or.inr ⟨hx, hy, by omega, hlt, by omega, hsum⟩
    · rintro (⟨hx, hy, _, _, hlt, hsum⟩ | ⟨hx, hy, _, hlt, _, hsum⟩) <;> exact ⟨hx, hy, hlt, hsum⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨_, _, _, h1, _, _⟩ ⟨_, _, h2, _, _, _⟩; omega
  change S.ncard = S₁.ncard + S₂.ncard
  rw [hpart, Set.ncard_union_eq hdisj hS₁fin hS₂fin]

private lemma r2Low_tmSets_eq {k l : ℕ} (hl : l < 2 ^ k) :
    R2Low tmSetA l (2 ^ k + l + 1) = R2Low tmSetB l (2 ^ k + l + 1) := by
  rw [R2Low, R2Low]
  refine Set.ncard_congr (fun p _ => (l + 1 - p.1, 2 ^ k + p.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hxA, hyA, hx1, hxl, hlt, hsum⟩
    have hy_eq : y = 2 ^ k + (l - x + 1) := by omega
    have hx'_mem : l + 1 - x ∈ tmSetB := by
      rw [mem_tmSetB]; refine ⟨by omega, ?_⟩
      rw [mem_tmSetA] at hyA; have hy_sign := hyA.2
      rw [hy_eq, show (2 ^ k + (l - x + 1)) - 1 = 2 ^ k + (l - x) by omega,
        TauCeti.thueMorseSign_two_pow_add (by omega : l - x < 2 ^ k)] at hy_sign
      rw [show l + 1 - x - 1 = l - x by omega]; linarith
    have hy'_mem : 2 ^ k + x ∈ tmSetB := by
      rw [mem_tmSetB]; refine ⟨by omega, ?_⟩; rw [mem_tmSetA] at hxA
      rw [show 2 ^ k + x - 1 = 2 ^ k + (x - 1) by omega,
        TauCeti.thueMorseSign_two_pow_add (by omega : x - 1 < 2 ^ k), hxA.2]
    exact ⟨hx'_mem, hy'_mem, by omega, by omega, by omega, by omega⟩
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨_, _, _, h₁, _, hs₁⟩ ⟨_, _, _, h₂, _, hs₂⟩ h
    simp only [Prod.mk.injEq] at h; ext <;> omega
  · rintro ⟨x', y'⟩ ⟨hx'B, hy'B, hx'1, hx'l, hlt', hsum'⟩
    let x := l + 1 - x'; let y := 2 ^ k + x'
    have hx_mem : x ∈ tmSetA := by
      rw [mem_tmSetA]; refine ⟨by omega, ?_⟩; rw [mem_tmSetB] at hy'B
      have hy'_sign := hy'B.2
      rw [show y' = 2 ^ k + x by omega, show 2 ^ k + x - 1 = 2 ^ k + (x - 1) by omega,
        TauCeti.thueMorseSign_two_pow_add (by omega : x - 1 < 2 ^ k)] at hy'_sign
      linarith
    have hy_mem : y ∈ tmSetA := by
      rw [mem_tmSetA]; refine ⟨by omega, ?_⟩; rw [mem_tmSetB] at hx'B
      rw [show y - 1 = 2 ^ k + (x' - 1) by omega,
        TauCeti.thueMorseSign_two_pow_add (by omega : x' - 1 < 2 ^ k), hx'B.2]; ring
    refine ⟨(x, y), ⟨hx_mem, hy_mem, by omega, by omega, by omega, by omega⟩, ?_⟩
    ext <;> dsimp [x, y] <;> omega

private lemma r2_tmSet_two_pow_add_one_even {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    R2 {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = s} (2 ^ k + 1) = 2 ^ (k - 2) := by
  have hpow_half : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hpow_qtr : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  rw [R2_def, Set.strictSumRepCount_def]
  let T := {j : ℕ | j < 2 ^ (k - 2)}
  have hcardT : T.ncard = 2 ^ (k - 2) := by
    have hT : T = (Finset.range (2 ^ (k - 2)) : Set ℕ) := by ext j; simp [T]
    rw [hT, Set.ncard_coe_finset, Finset.card_range]
  rw [← hcardT]
  refine Set.ncard_congr (fun p _ => (p.1 - 1) / 2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, _, hlt, hsum⟩
    have hx1 : 1 ≤ x := hx.1
    simp only [T, Set.mem_ofPred_eq]; omega
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx₁, _, _, hs₁⟩ ⟨hx₂, _, _, hs₂⟩ heq
    have h1pos : 1 ≤ x₁ := hx₁.1; have h2pos : 1 ≤ x₂ := hx₂.1
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      have hsign : TauCeti.thueMorseSign (x₁ - 1) = -TauCeti.thueMorseSign (x₂ - 1) := by
        let q := (x₁ - 1) / 2
        rcases Nat.mod_two_eq_zero_or_one (x₁ - 1) with hm1 | hm1 <;>
          rcases Nat.mod_two_eq_zero_or_one (x₂ - 1) with hm2 | hm2
        · omega
        · rw [show x₁ - 1 = 2 * q by omega, show x₂ - 1 = 2 * q + 1 by omega,
            TauCeti.thueMorseSign_two_mul, TauCeti.thueMorseSign_two_mul_add_one]; ring
        · rw [show x₁ - 1 = 2 * q + 1 by omega, show x₂ - 1 = 2 * q by omega,
            TauCeti.thueMorseSign_two_mul, TauCeti.thueMorseSign_two_mul_add_one]
        · omega
      have h1 := hx₁.2; have h2 := hx₂.2
      rcases hs with rfl | rfl <;> linarith
    ext <;> omega
  · intro j hj
    have hjlt : j < 2 ^ (k - 2) := hj
    by_cases hsign : TauCeti.thueMorseSign (2 * j) = s
    · let x := 2 * j + 1; let y := 2 ^ k + 1 - x
      have hxA : 0 < x ∧ TauCeti.thueMorseSign (x - 1) = s := ⟨by omega, by simpa [x] using hsign⟩
      have hyA : 0 < y ∧ TauCeti.thueMorseSign (y - 1) = s :=
        (tmSet_refl_iff (by rw [hk.neg_one_pow, one_mul]) (by omega) (by omega)).mp hxA
      exact ⟨(x, y), ⟨hxA, hyA, by omega, by omega⟩, by omega⟩
    · have hsign' : TauCeti.thueMorseSign (2 * j) = -s := by
        rcases thueMorseSign_eq_one_or_neg_one (2 * j) with h1 | h2 <;>
          rcases hs with rfl | rfl <;> first | exact absurd h1 hsign | exact absurd h2 hsign | omega
      let x := 2 * j + 2; let y := 2 ^ k + 1 - x
      have hxA : 0 < x ∧ TauCeti.thueMorseSign (x - 1) = s := by
        refine ⟨by omega, ?_⟩
        rw [show x - 1 = 2 * j + 1 by omega, TauCeti.thueMorseSign_two_mul_add_one]
        simp only [TauCeti.thueMorseSign_two_mul] at hsign'; rw [hsign']; ring
      have hyA : 0 < y ∧ TauCeti.thueMorseSign (y - 1) = s :=
        (tmSet_refl_iff (by rw [hk.neg_one_pow, one_mul]) (by omega) (by omega)).mp hxA
      exact ⟨(x, y), ⟨hxA, hyA, by omega, by omega⟩, by omega⟩

private lemma r2_tmSet_two_pow_add_one_odd {k : ℕ} (hodd : Odd k) {s : ℤ} :
    R2 {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = s} (2 ^ k + 1) = 0 := by
  rw [R2_def, Set.strictSumRepCount_def]
  have h : {p : ℕ × ℕ | p.1 ∈ {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = s} ∧
      p.2 ∈ {n : ℕ | 0 < n ∧ TauCeti.thueMorseSign (n - 1) = s} ∧
      p.1 < p.2 ∧ p.1 + p.2 = 2 ^ k + 1} = ∅ := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx hy hlt hsum
    have hy' := (tmSet_refl_iff (s₂ := -s) (by rw [hodd.neg_one_pow]; ring) hx.1 (by omega)).mp hx
    rw [show 2 ^ k + 1 - x = y by omega] at hy'
    rcases thueMorseSign_eq_one_or_neg_one (y - 1) with h1 | h1 <;> linarith [hy.2, hy'.2]
  rw [h, Set.ncard_empty]

private lemma r2_tmSetA_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    R2 tmSetA (2 ^ k + 1) = R2 tmSetB (2 ^ k + 1) := by
  rcases Nat.even_or_odd k with hev | hodd
  · have hk2 : 2 ≤ k := by rcases hev with ⟨m, rfl⟩; omega
    rw [tmSetA_def, tmSetB_def, r2_tmSet_two_pow_add_one_even hev hk2 (Or.inl rfl),
      r2_tmSet_two_pow_add_one_even hev hk2 (Or.inr rfl)]
  · rw [tmSetA_def, tmSetB_def, r2_tmSet_two_pow_add_one_odd hodd,
      r2_tmSet_two_pow_add_one_odd hodd]

private lemma r2_zero_of_le_two {A : Set ℕ} (hA : A ⊆ posNats) {n : ℕ} (hn : n ≤ 2) :
    R2 A n = 0 := by
  rw [R2_def, Set.strictSumRepCount_def]
  have h : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n} = ∅ := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx _ hlt hsum; have : 1 ≤ x := hA hx; omega
  rw [h, Set.ncard_empty]

/-- Theorem 2 (`main.tex:253-255`), explicit Thue–Morse instance: $R_2(A, n) = R_2(B, n)$
for all $n \in \mathbb{N}$. -/
theorem theorem2_tmSets (n : ℕ) : R2 tmSetA n = R2 tmSetB n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 2
    · rw [r2_zero_of_le_two tmSetA_subset_posNats hn, r2_zero_of_le_two tmSetB_subset_posNats hn]
    · let k := Nat.log 2 (n - 1)
      have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
      have hpow_le : 2 ^ k ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
      have hpow_lt : n - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (n - 1)
      let l := n - 1 - 2 ^ k
      have hl : l < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      rw [show n = 2 ^ k + l + 1 by omega]
      by_cases hl0 : l = 0
      · rw [hl0]; simpa using r2_tmSetA_two_pow_add_one hk1
      · have hIH : R2 tmSetA (2 ^ k + 1 - l) = R2 tmSetB (2 ^ k + 1 - l) := ih _ (by omega)
        rw [r2_eq_r2Low_add_r2Bounded tmSetA tmSetA_subset_posNats k l,
          r2_eq_r2Low_add_r2Bounded tmSetB tmSetB_subset_posNats k l, r2Low_tmSets_eq hl]
        rcases lemma1 k hk1 l hl with hI | hII
        · rw [lemma1AltI_def] at hI; rw [hI.1, hI.2, hIH]
        · rw [lemma1AltII_def] at hII; rw [hII.1, hII.2, hIH]

/-- Theorem 2 (`main.tex:253-255`): the positive integers can be partitioned into two sets
$A$ and $B$ with $R_2(A, n) = R_2(B, n)$ for all $n > 0$. -/
theorem theorem2 :
    ∃ A B : Set ℕ, A ⊆ posNats ∧ B ⊆ posNats ∧ Disjoint A B ∧ A ∪ B = posNats ∧
      ∀ n, 0 < n → R2 A n = R2 B n :=
  ⟨tmSetA, tmSetB, tmSetA_subset_posNats, tmSetB_subset_posNats, tmSetA_disjoint_tmSetB,
    tmSetA_union_tmSetB, fun n _ => theorem2_tmSets n⟩

/-! ### Section 4: $\mathcal{L}_2$ representation distances for the Thue–Morse partition -/

/-- For the Thue–Morse sets, $d_2(A, B) = 0$ (`main.tex:432-435`). -/
theorem l2RepDist_R2_tmSets : l2RepDist R2 tmSetA tmSetB = 0 := by
  rw [l2RepDist_def]
  have hfun : (fun n : ℕ =>
      (∑ j ∈ Finset.Icc 1 n, ((R2 tmSetA j : ℝ) - (R2 tmSetB j : ℝ)) ^ 2) /
        (countingFun (tmSetA ∪ tmSetB) n : ℝ)) = fun _ => 0 := by
    ext n
    have hsum : ∑ j ∈ Finset.Icc 1 n, ((R2 tmSetA j : ℝ) - (R2 tmSetB j : ℝ)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [theorem2_tmSets j]; ring
    rw [hsum, zero_div]
  rw [hfun]; exact Filter.limsup_const 0

private lemma sq_diff_diag_tmSets (j : ℕ) (hj : 1 ≤ j) (c : ℕ)
    [Decidable (Even j ∧ j / 2 ∈ tmSetA)] [Decidable (Even j ∧ j / 2 ∈ tmSetB)] :
    ((c * R2 tmSetA j + (if Even j ∧ j / 2 ∈ tmSetA then 1 else 0) : ℕ) -
      ((c * R2 tmSetB j + (if Even j ∧ j / 2 ∈ tmSetB then 1 else 0) : ℕ) : ℝ)) ^ 2 =
      if Even j then 1 else 0 := by
  classical
  rw [theorem2_tmSets j]
  by_cases hev : Even j
  · rcases hev with ⟨m, rfl⟩
    have hm_union : m ∈ tmSetA ∪ tmSetB := by
      rw [tmSetA_union_tmSetB]; exact (by omega : 1 ≤ m)
    have hev' : Even (m + m) := ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    rcases hm_union with hmA | hmB
    · have hmB : m ∉ tmSetB := Set.disjoint_left.mp tmSetA_disjoint_tmSetB hmA
      simp [hev', hdiv, hmA, hmB]
    · have hmA : m ∉ tmSetA := Set.disjoint_right.mp tmSetA_disjoint_tmSetB hmB
      simp [hev', hdiv, hmA, hmB]
  · simp [hev]

private lemma sum_ite_even_Icc (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (if Even j then (1 : ℝ) else 0)) = ((n / 2 : ℕ) : ℝ) := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  trans (Finset.Icc 1 (n / 2)).card
  · refine Finset.card_bij (fun j _ => j / 2) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      rcases hj.2 with ⟨m, rfl⟩; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_filter] at hj₁ hj₂
      rcases hj₁.2 with ⟨m₁, rfl⟩; rcases hj₂.2 with ⟨m₂, rfl⟩; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      refine ⟨2 * k, ?_, by omega⟩; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨k, by omega⟩⟩
  · rw [Nat.card_Icc]; omega

private lemma tendsto_half_div :
    Filter.Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hinv : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) - (n : ℝ)⁻¹ / 2) Filter.atTop
      (nhds (1 / 2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hinv.div_const 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hreal : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 1 ≤ 2 * (n / 2))
      rwa [Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
    rw [le_div_iff₀ hn_pos]
    calc ((1 / 2 : ℝ) - (n : ℝ)⁻¹ / 2) * (n : ℝ)
        = (n : ℝ) / 2 - (n : ℝ)⁻¹ * (n : ℝ) / 2 := by ring
      _ = (n : ℝ) / 2 - 1 / 2 := by rw [inv_mul_cancel₀ hn_pos.ne']
      _ ≤ ((n / 2 : ℕ) : ℝ) := by linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
    rw [div_le_div_iff₀ hn_pos (by positivity)]; linarith

private lemma l2RepDist_eq_half_of_sq_diff {R : Set ℕ → ℕ → ℕ}
    (hsq : ∀ j, 1 ≤ j → ((R tmSetA j : ℝ) - (R tmSetB j : ℝ)) ^ 2 = if Even j then 1 else 0) :
    l2RepDist R tmSetA tmSetB = 1 / 2 := by
  rw [l2RepDist_def]
  have hfun : (fun n : ℕ =>
      (∑ j ∈ Finset.Icc 1 n, ((R tmSetA j : ℝ) - (R tmSetB j : ℝ)) ^ 2) /
        (countingFun (tmSetA ∪ tmSetB) n : ℝ)) =
      fun n : ℕ => ((n / 2 : ℕ) : ℝ) / (n : ℝ) := by
    ext n; rw [tmSetA_union_tmSetB, countingFun_posNats]
    rw [Finset.sum_congr rfl fun j hj => hsq j (Finset.mem_Icc.mp hj).1, sum_ite_even_Icc]
  rw [hfun]; exact tendsto_half_div.limsup_eq

/-- For the Thue–Morse sets, $d_1(A, B) = 1/2$ (`main.tex:432-435`). -/
theorem l2RepDist_R1_tmSets : l2RepDist R1 tmSetA tmSetB = 1 / 2 :=
  l2RepDist_eq_half_of_sq_diff fun j hj => by
    classical
    rw [R1_eq_two_mul_R2_add_ite, R1_eq_two_mul_R2_add_ite]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using sq_diff_diag_tmSets j hj 2

/-- For the Thue–Morse sets, $d_3(A, B) = 1/2$ (`main.tex:432-435`). -/
theorem l2RepDist_R3_tmSets : l2RepDist R3 tmSetA tmSetB = 1 / 2 :=
  l2RepDist_eq_half_of_sq_diff fun j hj => by
    classical
    rw [R3_eq_R2_add_ite, R3_eq_R2_add_ite]
    simpa [Nat.cast_add] using sq_diff_diag_tmSets j hj 1

end Papers.dombi_additive_properties_certain_sets_2002
