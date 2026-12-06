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

public import Papers.dombi_additive_properties_certain_sets_2002.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Eventual Monotonicity for the Rudin–Shapiro Set (Dombi 2002, §2)

This module formalizes Theorem 1 (`main.tex:66-227`) of Gergely Dombi, *Additive properties of
certain sets* (Acta Arith. 103.2 (2002), 137–146): for the Rudin–Shapiro set
$A = \{n \in \mathbb{N}_{>0} \mid p_{n-1} = 1\}$ (whose natural density $1/2$ is proved in
`Defs.lean`), the $k$-fold ordered representation function $r(k, A, n)$ is
eventually strictly increasing for every $k > 4$.

The proof follows Dombi's generating-function and circle-method argument (`main.tex:119-227`):
using `Set.genSeries` and Fourier orthogonality on the circle $|z| = r = e^{-1/(n-k)}$, we express
$2^k (r(k, A, n) - r(k, A, n - 1))$ as the main term $\binom{n - 2}{k - 2}$ plus remainder
integrals involving the partial Rudin–Shapiro polynomials $P_n(z)$, and bound the remainder on
major and minor arcs using `norm_rsPoly_le_of_norm_le_one`.

## Main declarations

- `theorem1_rsSet`: for every $k > 4$, there exists $n_0$ such that
  $r(k, A, n - 1) < r(k, A, n)$ for all $n > n_0$ (`main.tex:68`, `225`).
- `theorem1_rsSet_strictMonoOn`: for every $k > 4$, $r(k, A, \cdot)$ is strictly increasing on
  $\{n \mid n_0 < n\}$ (`main.tex:68`).
- `theorem1`: existential form of Theorem 1 combining `rsSet_subset_posNats`,
  `rsSet_hasNaturalDensity`, and `theorem1_rsSet` (`main.tex:66-68`).
- `repCount_five_rsSet_five`: concrete witness $r(5, A, 5) = 1$.
-/

public section

namespace Papers.dombi_additive_properties_certain_sets_2002

open Filter Set MeasureTheory
open scoped Real

/-! ### Circle parametrization and Fourier orthogonality -/

private noncomputable def circlePt (r t : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma circlePt_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) : circlePt r t ≠ 0 := by
  unfold circlePt
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

private lemma norm_circlePt {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖circlePt r t‖ = r := by
  unfold circlePt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  have harg : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma one_sub_circlePt_ne_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    1 - circlePt r t ≠ 0 := by
  intro h
  have h1 : circlePt r t = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖circlePt r t‖ = 1 := by rw [h1, norm_one]
  rw [norm_circlePt hr0] at h2
  linarith

private lemma continuous_circlePt (r : ℝ) : Continuous (circlePt r) := by
  unfold circlePt
  fun_prop

private lemma continuous_eval_poly (f : Polynomial ℂ) : Continuous (fun z : ℂ => f.eval z) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact ihp.add ihq
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    fun_prop

private lemma circlePt_zpow (r t : ℝ) (m : ℤ) :
    circlePt r t ^ m = (r : ℂ) ^ m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
  unfold circlePt
  rw [mul_zpow, ← Complex.exp_int_mul]
  congr 2
  ring

private lemma integral_exp_two_pi_I_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) with hc_def
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      rw [mul_one] at h1
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
      simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : c * ((1 : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hc_def]; push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp

private lemma integral_circlePt_zpow (r : ℝ) (m : ℤ) :
    ∫ t in (0 : ℝ)..1, circlePt r t ^ m = if m = 0 then 1 else 0 := by
  have hfn : (fun t : ℝ => circlePt r t ^ m) =
      fun t : ℝ => (r : ℂ) ^ m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
    funext t
    exact circlePt_zpow r t m
  rw [hfn, intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int]
  split_ifs with hm
  · subst hm; simp
  · simp

/-! ### Power series expansion of `(1 - z)⁻¹ ^ s` and Cauchy integral formula -/

private lemma sum_range_add_choose (n s : ℕ) :
    ∑ a ∈ Finset.range (n + 1), (a + s).choose s = (n + s + 1).choose (s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + s = n + s + 1 := by omega
    rw [h1, Nat.choose_succ_succ (n + s + 1) s, add_comm]

private lemma hasSum_real_choose_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ s : ℕ, HasSum (fun a : ℕ => ((a + s).choose s : ℝ) * r ^ a) ((1 - r)⁻¹ ^ (s + 1))
  | 0 => by
    simpa [pow_one] using hasSum_geometric_of_lt_one hr0 hr1
  | s + 1 => by
    have ih := hasSum_real_choose_mul_pow hr0 hr1 s
    have hgeom := hasSum_geometric_of_lt_one hr0 hr1
    have hnorm_ih : Summable (fun a : ℕ => ‖((a + s).choose s : ℝ) * r ^ a‖) :=
      ih.summable.congr fun a => (Real.norm_of_nonneg (by positivity)).symm
    have hnorm_g : Summable (fun a : ℕ => ‖r ^ a‖) :=
      hgeom.summable.congr fun a => (Real.norm_of_nonneg (by positivity)).symm
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_ih hnorm_g
    rw [ih.tsum_eq, hgeom.tsum_eq] at hprod
    have hpow : (1 - r)⁻¹ ^ (s + 1) * (1 - r)⁻¹ = (1 - r)⁻¹ ^ (s + 1 + 1) := by ring
    rw [hpow] at hprod
    refine hprod.congr_fun fun n => ?_
    have hsum :
        ∑ k ∈ Finset.range (n + 1), (((k + s).choose s : ℝ) * r ^ k) * r ^ (n - k) =
          ((∑ k ∈ Finset.range (n + 1), (k + s).choose s : ℕ) : ℝ) * r ^ n := by
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
    rw [hsum, sum_range_add_choose]
    have heq : n + s + 1 = n + (s + 1) := by omega
    rw [heq]

private lemma hasSum_complex_choose_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    ∀ s : ℕ, HasSum (fun a : ℕ => ((a + s).choose s : ℂ) * z ^ a) ((1 - z)⁻¹ ^ (s + 1))
  | 0 => by
    simpa [pow_one] using hasSum_geometric_of_norm_lt_one hz
  | s + 1 => by
    have ih := hasSum_complex_choose_mul_pow hz s
    have hgeom := hasSum_geometric_of_norm_lt_one hz
    have hnorm_ih : Summable (fun a : ℕ => ‖((a + s).choose s : ℂ) * z ^ a‖) := by
      have h := (hasSum_real_choose_mul_pow (norm_nonneg z) hz s).summable
      refine h.congr fun a => ?_
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hnorm_g : Summable (fun a : ℕ => ‖z ^ a‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_ih hnorm_g
    rw [ih.tsum_eq, hgeom.tsum_eq] at hprod
    have hpow : (1 - z)⁻¹ ^ (s + 1) * (1 - z)⁻¹ = (1 - z)⁻¹ ^ (s + 1 + 1) := by ring
    rw [hpow] at hprod
    refine hprod.congr_fun fun n => ?_
    have hsum :
        ∑ k ∈ Finset.range (n + 1), (((k + s).choose s : ℂ) * z ^ k) * z ^ (n - k) =
          ((∑ k ∈ Finset.range (n + 1), (k + s).choose s : ℕ) : ℂ) * z ^ n := by
      rw [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
    rw [hsum, sum_range_add_choose]
    have heq : n + s + 1 = n + (s + 1) := by omega
    rw [heq]

private lemma integral_inv_one_sub_pow_mul_circlePt_zpow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s : ℕ) (m : ℤ) :
    ∫ t in (0 : ℝ)..1, (1 - circlePt r t)⁻¹ ^ (s + 1) * circlePt r t ^ m =
      if m ≤ 0 then (((-m).toNat + s).choose s : ℂ) else 0 := by
  have hpoint : ∀ t : ℝ,
      (1 - circlePt r t)⁻¹ ^ (s + 1) * circlePt r t ^ m =
        ∑' a : ℕ, ((a + s).choose s : ℂ) * circlePt r t ^ ((a : ℤ) + m) := by
    intro t
    have hz : ‖circlePt r t‖ < 1 := by rw [norm_circlePt hr0.le]; exact hr1
    have hsum := hasSum_complex_choose_mul_pow hz s
    rw [← hsum.tsum_eq, ← tsum_mul_right]
    congr 1
    funext a
    rw [mul_assoc, ← zpow_natCast (circlePt r t) a, ← zpow_add₀ (circlePt_ne_zero hr0 t)]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hmeas : ∀ a : ℕ,
      AEStronglyMeasurable
        (fun t : ℝ => ((a + s).choose s : ℂ) * circlePt r t ^ ((a : ℤ) + m))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro a
    have hcont : Continuous (fun t : ℝ =>
        ((a + s).choose s : ℂ) * circlePt r t ^ ((a : ℤ) + m)) := by
      have : (fun t : ℝ => ((a + s).choose s : ℂ) * circlePt r t ^ ((a : ℤ) + m)) =
          fun t : ℝ => ((a + s).choose s : ℂ) *
            ((r : ℂ) ^ ((a : ℤ) + m) *
              Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) + m : ℤ) : ℂ) * (t : ℂ))) := by
        funext t; rw [circlePt_zpow]
      rw [this]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hfin : ∑' a : ℕ,
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ‖((a + s).choose s : ℂ) * circlePt r t ^ ((a : ℤ) + m)‖ₑ ≠ ⊤ := by
    have hterm : ∀ a : ℕ,
        ∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ‖((a + s).choose s : ℂ) * circlePt r t ^ ((a : ℤ) + m)‖ₑ =
          ENNReal.ofReal ((((a + s).choose s : ℝ) * r ^ a) * r ^ m) := by
      intro a
      have hconst : ∀ t : ℝ,
          ‖((a + s).choose s : ℂ) * circlePt r t ^ ((a : ℤ) + m)‖ₑ =
            ENNReal.ofReal ((((a + s).choose s : ℝ) * r ^ a) * r ^ m) := by
        intro t
        rw [← ofReal_norm, norm_mul, Complex.norm_natCast, norm_zpow,
          norm_circlePt hr0.le, zpow_add₀ hr0.ne', zpow_natCast, mul_assoc]
      simp_rw [hconst]
      rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    simp_rw [hterm]
    have hsumm : Summable (fun a : ℕ => (((a + s).choose s : ℝ) * r ^ a) * r ^ m) :=
      (hasSum_real_choose_mul_pow hr0.le hr1 s).summable.mul_right (r ^ m)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hfin]
  have heval : ∀ a : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) 1, ((a + s).choose s : ℂ) * circlePt r t ^ ((a : ℤ) + m) =
        if (a : ℤ) + m = 0 then ((a + s).choose s : ℂ) else 0 := by
    intro a
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_circlePt_zpow r]
    split_ifs <;> simp
  simp_rw [heval]
  by_cases hm : m ≤ 0
  · simp only [hm, ↓reduceIte]
    have hiff : ∀ a : ℕ, ((a : ℤ) + m = 0) ↔ a = (-m).toNat := by
      intro a
      constructor
      · intro h
        have ha : (a : ℤ) = -m := by omega
        omega
      · intro h
        subst h
        omega
    simp_rw [hiff]
    rw [tsum_ite_eq]
  · simp only [hm, ↓reduceIte]
    have hne : ∀ a : ℕ, (a : ℤ) + m ≠ 0 := by intro a; omega
    simp [hne]

private lemma coeff_mk_one_pow (s a : ℕ) (hs : 1 ≤ s) :
    PowerSeries.coeff a ((PowerSeries.mk 1 : PowerSeries ℂ) ^ s) =
      ((a + s - 1).choose (s - 1) : ℂ) := by
  have h1 : (PowerSeries.mk 1 : PowerSeries ℂ) = (Set.univ : Set ℕ).genSeries ℂ := by
    simp [Set.genSeries_univ]
  rw [h1, Set.coeff_genSeries_pow, Set.orderedRep_univ s hs a]

private lemma coeff_mk_one_pow_mul_poly_eq_integral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s m : ℕ) (q : Polynomial ℂ) :
    PowerSeries.coeff m ((PowerSeries.mk 1 : PowerSeries ℂ) ^ s * (q : PowerSeries ℂ)) =
      ∫ t in (0 : ℝ)..1,
        (1 - circlePt r t)⁻¹ ^ s * q.eval (circlePt r t) * circlePt r t ^ (-(m : ℤ)) := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.coe_add, mul_add, map_add, ihp, ihq]
    have hint : ∀ f : Polynomial ℂ,
        IntervalIntegrable
          (fun t : ℝ => (1 - circlePt r t)⁻¹ ^ s * f.eval (circlePt r t) *
            circlePt r t ^ (-(m : ℤ))) volume 0 1 := by
      intro f
      refine Continuous.intervalIntegrable ?_ 0 1
      have h1 : Continuous (fun t : ℝ => (1 - circlePt r t)⁻¹ ^ s) :=
        ((continuous_const.sub (continuous_circlePt r)).inv₀
          (one_sub_circlePt_ne_zero hr0.le hr1)).pow s
      have h2 : Continuous (fun t : ℝ => f.eval (circlePt r t)) :=
        (continuous_eval_poly f).comp (continuous_circlePt r)
      have h3 : Continuous (fun t : ℝ => circlePt r t ^ (-(m : ℤ))) := by
        have : (fun t : ℝ => circlePt r t ^ (-(m : ℤ))) =
            fun t : ℝ => (r : ℂ) ^ (-(m : ℤ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          funext t; exact circlePt_zpow r t (-(m : ℤ))
        rw [this]
        fun_prop
      exact (h1.mul h2).mul h3
    rw [← intervalIntegral.integral_add (hint p) (hint q)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Polynomial.eval_add]
    ring
  | monomial d c =>
    have hcoeff :
        PowerSeries.coeff m
          ((PowerSeries.mk 1 : PowerSeries ℂ) ^ s * (Polynomial.monomial d c : PowerSeries ℂ)) =
        if d ≤ m then c * PowerSeries.coeff (m - d) ((PowerSeries.mk 1 : PowerSeries ℂ) ^ s)
        else 0 := by
      rw [PowerSeries.coeff_mul]
      have hsupp : ∀ x : ℕ × ℕ,
          PowerSeries.coeff x.2 (Polynomial.monomial d c : PowerSeries ℂ) =
            if x.2 = d then c else 0 := by
        intro x
        rw [Polynomial.coeff_coe, Polynomial.coeff_monomial]
        by_cases hx : x.2 = d <;> simp [hx]
      simp_rw [hsupp]
      by_cases hdm : d ≤ m
      · simp only [hdm, ↓reduceIte]
        rw [Finset.sum_eq_single (m - d, d)]
        · simp [mul_comm]
        · intro x hx hne
          simp only [Finset.mem_antidiagonal] at hx
          split_ifs with h2
          · exfalso; apply hne; ext <;> omega
          · simp
        · intro hmem
          exfalso; apply hmem
          simp only [Finset.mem_antidiagonal]
          omega
      · simp only [hdm, ↓reduceIte]
        refine Finset.sum_eq_zero fun x hx => ?_
        simp only [Finset.mem_antidiagonal] at hx
        have hne : x.2 ≠ d := by omega
        simp [hne]
    rw [hcoeff]
    have hfn :
        (fun t : ℝ => (1 - circlePt r t)⁻¹ ^ s * (Polynomial.monomial d c).eval (circlePt r t) *
          circlePt r t ^ (-(m : ℤ))) =
        fun t : ℝ => c * ((1 - circlePt r t)⁻¹ ^ s * circlePt r t ^ ((d : ℤ) - (m : ℤ))) := by
      funext t
      rw [Polynomial.eval_monomial]
      have hpow : circlePt r t ^ d * circlePt r t ^ (-(m : ℤ)) =
          circlePt r t ^ ((d : ℤ) - (m : ℤ)) := by
        rw [← zpow_natCast (circlePt r t) d, ← zpow_add₀ (circlePt_ne_zero hr0 t), sub_eq_add_neg]
      calc
        (1 - circlePt r t)⁻¹ ^ s * (c * circlePt r t ^ d) * circlePt r t ^ (-(m : ℤ))
            = c * ((1 - circlePt r t)⁻¹ ^ s * (circlePt r t ^ d * circlePt r t ^ (-(m : ℤ)))) := by
              ring
        _ = c * ((1 - circlePt r t)⁻¹ ^ s * circlePt r t ^ ((d : ℤ) - (m : ℤ))) := by
              rw [hpow]
    rw [hfn, intervalIntegral.integral_const_mul]
    cases s with
    | zero =>
      simp only [pow_zero, one_mul, PowerSeries.coeff_one]
      rw [integral_circlePt_zpow r]
      by_cases hdm : d = m
      · subst hdm; simp
      · have hne : (d : ℤ) - (m : ℤ) ≠ 0 := by omega
        by_cases hle : d ≤ m
        · have hsub : m - d ≠ 0 := by omega
          simp [hle, hsub, hne]
        · simp [hle, hne]
    | succ s' =>
      rw [integral_inv_one_sub_pow_mul_circlePt_zpow hr0 hr1 s']
      by_cases hdm : d ≤ m
      · have hle : (d : ℤ) - (m : ℤ) ≤ 0 := by omega
        have htonat : (-((d : ℤ) - (m : ℤ))).toNat = m - d := by omega
        simp only [hdm, ↓reduceIte, hle, htonat]
        rw [coeff_mk_one_pow (s' + 1) (m - d) (Nat.succ_pos s')]
        have harg : m - d + (s' + 1) - 1 = m - d + s' := by omega
        rw [harg]
        simp
      · have hgt : ¬((d : ℤ) - (m : ℤ) ≤ 0) := by omega
        simp [hdm, hgt]

/-! ### Generating-series identity for `rsSet` -/

private noncomputable def rsSeries : PowerSeries ℂ :=
  PowerSeries.mk fun i => (TauCeti.rudinShapiroSign i : ℂ)

private noncomputable def rsPolyPoly (n : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range n, Polynomial.C (TauCeti.rudinShapiroSign i : ℂ) * Polynomial.X ^ i

private lemma rsPolyPoly_eval (n : ℕ) (z : ℂ) : (rsPolyPoly n).eval z = rsPoly n z := by
  rw [rsPoly_def]
  unfold rsPolyPoly
  change Polynomial.evalRingHom z
      (∑ i ∈ Finset.range n, Polynomial.C (TauCeti.rudinShapiroSign i : ℂ) * Polynomial.X ^ i) = _
  rw [map_sum]
  simp

private lemma coeff_rsPolyPoly (n i : ℕ) :
    PowerSeries.coeff i (rsPolyPoly n : PowerSeries ℂ) =
      if i < n then (TauCeti.rudinShapiroSign i : ℂ) else 0 := by
  rw [Polynomial.coeff_coe, rsPolyPoly]
  change Polynomial.lcoeff ℂ i
      (∑ j ∈ Finset.range n, Polynomial.C (TauCeti.rudinShapiroSign j : ℂ) * Polynomial.X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr hi)
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b < n := Finset.mem_range.mp hb
    have hne : i ≠ b := by omega
    simp [hne]

private lemma rsSign_one_or_neg_one (n : ℕ) :
    TauCeti.rudinShapiroSign n = 1 ∨ TauCeti.rudinShapiroSign n = -1 := by
  rw [TauCeti.rudinShapiroSign_def]
  cases TauCeti.rudinShapiro n <;> simp

private lemma two_mul_genSeries_rsSet :
    (2 : PowerSeries ℂ) * rsSet.genSeries ℂ =
      PowerSeries.X * (PowerSeries.mk 1 + rsSeries) := by
  ext n
  have h2 : (2 : PowerSeries ℂ) = PowerSeries.C (2 : ℂ) := by
    simp [map_ofNat]
  rw [h2, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    have h0 : (0 : ℕ) ∉ rsSet := by simp [mem_rsSet]
    classical
    rw [Set.coeff_genSeries]
    simp [h0]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_mk, rsSeries,
      PowerSeries.coeff_mk]
    classical
    rw [Set.coeff_genSeries]
    have hmem : m + 1 ∈ rsSet ↔ TauCeti.rudinShapiroSign m = 1 := by
      simp [mem_rsSet]
    rcases rsSign_one_or_neg_one m with hs | hs
    · have h1 : m + 1 ∈ rsSet := hmem.mpr hs
      simp [h1, hs]
      norm_num
    · have h1 : m + 1 ∉ rsSet := by rw [hmem, hs]; decide
      simp [h1, hs]

private lemma coeff_mul_eq_of_coeff_le {m : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℂ}
    (hf : ∀ i ≤ m, PowerSeries.coeff i f₁ = PowerSeries.coeff i f₂)
    (hg : ∀ i ≤ m, PowerSeries.coeff i g₁ = PowerSeries.coeff i g₂) :
    ∀ i ≤ m, PowerSeries.coeff i (f₁ * g₁) = PowerSeries.coeff i (f₂ * g₂) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finset.mem_antidiagonal] at hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

private lemma coeff_pow_eq_of_coeff_le {m : ℕ} {f g : PowerSeries ℂ}
    (hfg : ∀ i ≤ m, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ k : ℕ, ∀ i ≤ m, PowerSeries.coeff i (f ^ k) = PowerSeries.coeff i (g ^ k)
  | 0 => fun _ _ => by simp
  | k + 1 => fun i hi => by
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_coeff_le (coeff_pow_eq_of_coeff_le hfg k) hfg i hi

private lemma coeff_X_pow_mul (k m : ℕ) (f : PowerSeries ℂ) :
    PowerSeries.coeff (m + k) (PowerSeries.X ^ k * f) = PowerSeries.coeff m f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, PowerSeries.coeff_succ_X_mul, ih]

private lemma one_sub_X_mul_mk_one_pow :
    ∀ s : ℕ,
      (1 - PowerSeries.X : PowerSeries ℂ) * (PowerSeries.mk 1 : PowerSeries ℂ) ^ (s + 1) =
        (PowerSeries.mk 1 : PowerSeries ℂ) ^ s := by
  intro s
  rw [pow_succ', ← mul_assoc]
  have h1 : (1 - PowerSeries.X : PowerSeries ℂ) * PowerSeries.mk 1 = 1 := by
    simpa [Set.genSeries_univ] using Set.one_sub_X_mul_genSeries_univ ℂ
  rw [h1, one_mul]

private lemma two_pow_mul_repCount_sub {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (2 : ℂ) ^ k * ((repCount k rsSet n : ℂ) - (repCount k rsSet (n - 1) : ℂ)) =
      ((n - 2).choose (k - 2) : ℂ) +
        (∑ j ∈ Finset.Icc 1 (k - 1),
          (k.choose j : ℂ) *
            ∫ t in (0 : ℝ)..1,
              (1 - circlePt r t)⁻¹ ^ (k - j - 1) * rsPoly n (circlePt r t) ^ j *
                circlePt r t ^ (-((n - k : ℕ) : ℤ))) +
        ∫ t in (0 : ℝ)..1,
          (1 - circlePt r t) * rsPoly n (circlePt r t) ^ k *
            circlePt r t ^ (-((n - k : ℕ) : ℤ)) := by
  have hseries :
      PowerSeries.C ((2 : ℂ) ^ k) * ((1 - PowerSeries.X) * rsSet.genSeries ℂ ^ k) =
        PowerSeries.X ^ k * ((1 - PowerSeries.X) * (PowerSeries.mk 1 + rsSeries) ^ k) := by
    have h2 : PowerSeries.C ((2 : ℂ) ^ k) = (2 : PowerSeries ℂ) ^ k := by
      rw [map_pow]; simp [map_ofNat]
    rw [h2]
    calc
      (2 : PowerSeries ℂ) ^ k * ((1 - PowerSeries.X) * rsSet.genSeries ℂ ^ k)
          = (1 - PowerSeries.X) * ((2 : PowerSeries ℂ) * rsSet.genSeries ℂ) ^ k := by
            rw [mul_pow]; ring
      _ = (1 - PowerSeries.X) * (PowerSeries.X * (PowerSeries.mk 1 + rsSeries)) ^ k := by
            rw [two_mul_genSeries_rsSet]
      _ = PowerSeries.X ^ k * ((1 - PowerSeries.X) * (PowerSeries.mk 1 + rsSeries) ^ k) := by
            rw [mul_pow]; ring
  have hlhs :
      PowerSeries.coeff n
        (PowerSeries.C ((2 : ℂ) ^ k) * ((1 - PowerSeries.X) * rsSet.genSeries ℂ ^ k)) =
      (2 : ℂ) ^ k * ((repCount k rsSet n : ℂ) - (repCount k rsSet (n - 1) : ℂ)) := by
    rw [PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub]
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rhs; rw [hn1, PowerSeries.coeff_succ_X_mul]
    rw [Set.coeff_genSeries_pow, Set.coeff_genSeries_pow, ← hn1, repCount_def, repCount_def]
  have hrhs1 :
      PowerSeries.coeff n
        (PowerSeries.X ^ k * ((1 - PowerSeries.X) * (PowerSeries.mk 1 + rsSeries) ^ k)) =
      PowerSeries.coeff (n - k)
        ((1 - PowerSeries.X) * (PowerSeries.mk 1 + rsSeries) ^ k) := by
    have hnk : n = (n - k) + k := by omega
    conv_lhs => rw [hnk]
    exact coeff_X_pow_mul k (n - k) _
  have htrunc :
      PowerSeries.coeff (n - k)
        ((1 - PowerSeries.X) * (PowerSeries.mk 1 + rsSeries) ^ k) =
      PowerSeries.coeff (n - k)
        ((1 - PowerSeries.X) * (PowerSeries.mk 1 + (rsPolyPoly n : PowerSeries ℂ)) ^ k) := by
    refine coeff_mul_eq_of_coeff_le (fun _ _ => rfl) ?_ (n - k) le_rfl
    refine coeff_pow_eq_of_coeff_le (fun i hi => ?_) k
    rw [map_add, map_add, coeff_rsPolyPoly]
    have hin : i < n := by omega
    simp [hin, rsSeries]
  rw [← hlhs, hseries, hrhs1, htrunc]
  rw [add_comm (PowerSeries.mk 1 : PowerSeries ℂ) (rsPolyPoly n : PowerSeries ℂ), add_pow,
    Finset.mul_sum, map_sum]
  set term : ℕ → ℂ := fun j =>
    PowerSeries.coeff (n - k)
      ((1 - PowerSeries.X) *
        ((rsPolyPoly n : PowerSeries ℂ) ^ j * (PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - j) *
          (k.choose j : PowerSeries ℂ)))
  have hsplit : ∑ j ∈ Finset.range (k + 1), term j =
      term 0 + (∑ j ∈ Finset.Icc 1 (k - 1), term j) + term k := by
    rw [Finset.sum_range_succ]
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => lhs; rw [hk1, Finset.sum_range_succ']
    have hIcc : Finset.Icc 1 (k - 1) = (Finset.range (k - 1)).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    ring
  rw [hsplit]
  have ht0 : term 0 = ((n - 2).choose (k - 2) : ℂ) := by
    simp only [term, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hk1 : k = (k - 1) + 1 := by omega
    have hmul : (1 - PowerSeries.X : PowerSeries ℂ) * (PowerSeries.mk 1 : PowerSeries ℂ) ^ k =
        (PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - 1) := by
      conv_lhs => rw [hk1, one_sub_X_mul_mk_one_pow]
    rw [hmul, coeff_mk_one_pow (k - 1) (n - k) (by omega)]
    have harg1 : n - k + (k - 1) - 1 = n - 2 := by omega
    have harg2 : k - 1 - 1 = k - 2 := by omega
    rw [harg1, harg2]
  have htmid :
      ∑ j ∈ Finset.Icc 1 (k - 1), term j =
        ∑ j ∈ Finset.Icc 1 (k - 1),
          (k.choose j : ℂ) *
            ∫ t in (0 : ℝ)..1,
              (1 - circlePt r t)⁻¹ ^ (k - j - 1) * rsPoly n (circlePt r t) ^ j *
                circlePt r t ^ (-((n - k : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hkj : k - j = (k - j - 1) + 1 := by omega
    have hterm :
        (1 - PowerSeries.X : PowerSeries ℂ) *
          ((rsPolyPoly n : PowerSeries ℂ) ^ j * (PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - j) *
            (k.choose j : PowerSeries ℂ)) =
        PowerSeries.C (k.choose j : ℂ) *
          ((PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - j - 1) *
            ((rsPolyPoly n ^ j : Polynomial ℂ) : PowerSeries ℂ)) := by
      have hc : (k.choose j : PowerSeries ℂ) = PowerSeries.C (k.choose j : ℂ) := by
        simp
      have hmul :
          (1 - PowerSeries.X : PowerSeries ℂ) * (PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - j) =
            (PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - j - 1) := by
        conv_lhs => rw [hkj, one_sub_X_mul_mk_one_pow]
      rw [hc, Polynomial.coe_pow]
      calc
        (1 - PowerSeries.X) *
            ((rsPolyPoly n : PowerSeries ℂ) ^ j * (PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - j) *
              PowerSeries.C (k.choose j : ℂ))
            = PowerSeries.C (k.choose j : ℂ) *
                (((1 - PowerSeries.X) * (PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - j)) *
                  (rsPolyPoly n : PowerSeries ℂ) ^ j) := by ring
        _ = PowerSeries.C (k.choose j : ℂ) *
              ((PowerSeries.mk 1 : PowerSeries ℂ) ^ (k - j - 1) *
                (rsPolyPoly n : PowerSeries ℂ) ^ j) := by
            rw [hmul]
    simp only [term]
    rw [hterm, PowerSeries.coeff_C_mul,
      coeff_mk_one_pow_mul_poly_eq_integral hr0 hr1 (k - j - 1) (n - k) (rsPolyPoly n ^ j)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Polynomial.eval_pow, rsPolyPoly_eval]
  have htk :
      term k =
        ∫ t in (0 : ℝ)..1,
          (1 - circlePt r t) * rsPoly n (circlePt r t) ^ k *
            circlePt r t ^ (-((n - k : ℕ) : ℤ)) := by
    simp only [term, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    have hterm :
        (1 - PowerSeries.X : PowerSeries ℂ) * (rsPolyPoly n : PowerSeries ℂ) ^ k =
          (PowerSeries.mk 1 : PowerSeries ℂ) ^ 0 *
            (((1 - Polynomial.X) * rsPolyPoly n ^ k : Polynomial ℂ) : PowerSeries ℂ) := by
      simp [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow]
    rw [hterm, coeff_mk_one_pow_mul_poly_eq_integral hr0 hr1 0 (n - k)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, rsPolyPoly_eval]
  rw [ht0, htmid, htk]

/-! ### Analytic bounds on `(1 - circlePt r t)⁻¹` and the remainder integrals -/

private lemma inv_one_sub_norm_le_all {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    ‖(1 - circlePt r t)⁻¹‖ ≤ (1 - r)⁻¹ := by
  rw [norm_inv]
  have h1 : 1 - r ≤ ‖1 - circlePt r t‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (circlePt r t)
    rw [norm_one, norm_circlePt hr0] at htri
    exact htri
  exact inv_anti₀ (by linarith) h1

private lemma inv_one_sub_exp_le {m : ℕ} (hm : 1 ≤ m) :
    (1 - Real.exp (-(1 : ℝ) / (m : ℝ)))⁻¹ ≤ (m : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : 1 + (1 : ℝ) / (m : ℝ) ≤ Real.exp ((1 : ℝ) / (m : ℝ)) := by
    linarith [Real.add_one_le_exp ((1 : ℝ) / (m : ℝ))]
  have hinv : Real.exp (-(1 : ℝ) / (m : ℝ)) ≤ (1 + (1 : ℝ) / (m : ℝ))⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp
  have hsub : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 - Real.exp (-(1 : ℝ) / (m : ℝ)) := by
    have h1 : 1 - (1 + (1 : ℝ) / (m : ℝ))⁻¹ = (1 : ℝ) / ((m : ℝ) + 1) := by
      field_simp
      ring
    linarith
  have hpos : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
  calc
    (1 - Real.exp (-(1 : ℝ) / (m : ℝ)))⁻¹ ≤ ((1 : ℝ) / ((m : ℝ) + 1))⁻¹ :=
      inv_anti₀ hpos hsub
    _ = (m : ℝ) + 1 := by field_simp

private lemma norm_one_sub_circlePt_ge {r t : ℝ} (hr0 : 0 ≤ r) :
    2 * Real.sqrt r * |Real.sin (Real.pi * t)| ≤ ‖1 - circlePt r t‖ := by
  have hsq : (2 * Real.sqrt r * |Real.sin (Real.pi * t)|) ^ 2 ≤ ‖1 - circlePt r t‖ ^ 2 := by
    have harg : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hre : (1 - circlePt r t).re = 1 - r * Real.cos (2 * Real.pi * t) := by
      unfold circlePt
      rw [harg, Complex.exp_ofReal_mul_I]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
        zero_mul]
    have him : (1 - circlePt r t).im = -(r * Real.sin (2 * Real.pi * t)) := by
      unfold circlePt
      rw [harg, Complex.exp_ofReal_mul_I]
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one,
        zero_mul, zero_add, zero_sub]
    have hnsq : ‖1 - circlePt r t‖ ^ 2 =
        (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have hsc : Real.sin (2 * Real.pi * t) ^ 2 + Real.cos (2 * Real.pi * t) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      have hcos2 : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
        have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
        rw [h2, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
      nlinarith
    rw [hnsq]
    have hlsq : (2 * Real.sqrt r * |Real.sin (Real.pi * t)|) ^ 2 =
        4 * r * Real.sin (Real.pi * t) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hr0, sq_abs]
      ring
    rw [hlsq]
    nlinarith [sq_nonneg (1 - r)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma sin_pi_mul_ge_two_mul {δ t : ℝ} (hδ0 : 0 ≤ δ) (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    2 * δ ≤ |Real.sin (Real.pi * t)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hhalf : t ≤ 1 / 2
  · have hx0 : 0 ≤ Real.pi * t := by nlinarith
    have hx1 : Real.pi * t ≤ Real.pi / 2 := by nlinarith
    have hsin : 2 / Real.pi * (Real.pi * t) ≤ Real.sin (Real.pi * t) :=
      Real.mul_le_sin hx0 hx1
    have hsimp : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    rw [hsimp] at hsin
    have hnn : 0 ≤ Real.sin (Real.pi * t) := by linarith
    rw [abs_of_nonneg hnn]
    linarith
  · push Not at hhalf
    have hx0 : 0 ≤ Real.pi * (1 - t) := by nlinarith
    have hx1 : Real.pi * (1 - t) ≤ Real.pi / 2 := by nlinarith
    have hsin : 2 / Real.pi * (Real.pi * (1 - t)) ≤ Real.sin (Real.pi * (1 - t)) :=
      Real.mul_le_sin hx0 hx1
    have hsimp : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp
    rw [hsimp] at hsin
    have hsymm : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      have : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsymm] at hsin
    have hnn : 0 ≤ Real.sin (Real.pi * t) := by linarith
    rw [abs_of_nonneg hnn]
    linarith

private lemma inv_one_sub_norm_le_minor {m : ℕ} (hm : 1 ≤ m) {δ t : ℝ} (hδ0 : 0 < δ)
    (ht1 : δ ≤ t) (ht2 : t ≤ 1 - δ) :
    ‖(1 - circlePt (Real.exp (-(1 : ℝ) / (m : ℝ))) t)⁻¹‖ ≤ δ⁻¹ := by
  set r := Real.exp (-(1 : ℝ) / (m : ℝ)) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have h1 : 2 * Real.sqrt r * (2 * δ) ≤ ‖1 - circlePt r t‖ := by
    calc
      2 * Real.sqrt r * (2 * δ) ≤ 2 * Real.sqrt r * |Real.sin (Real.pi * t)| := by
        gcongr
        exact sin_pi_mul_ge_two_mul hδ0.le ht1 ht2
      _ ≤ ‖1 - circlePt r t‖ := norm_one_sub_circlePt_ge hr_pos.le
  have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt r := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have harg : -(1 : ℝ) ≤ -(1 : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hexp_ge : Real.exp (-1) ≤ r := Real.exp_le_exp.mpr harg
    have h4 : (1 : ℝ) / 4 ≤ Real.exp (-1) := by
      rw [Real.exp_neg]
      have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      calc
        (1 : ℝ) / 4 = (4 : ℝ)⁻¹ := by norm_num
        _ ≤ (Real.exp 1)⁻¹ := inv_anti₀ (Real.exp_pos 1) he4
    have hr4 : (1 : ℝ) / 4 ≤ r := le_trans h4 hexp_ge
    have hsq : ((1 : ℝ) / 2) ^ 2 ≤ Real.sqrt r ^ 2 := by
      rw [Real.sq_sqrt hr_pos.le]
      linarith
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hge : δ ≤ ‖1 - circlePt r t‖ := by nlinarith
  rw [norm_inv]
  exact inv_anti₀ hδ0 hge

private lemma norm_circlePt_neg_pow_eq_exp {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ‖circlePt (Real.exp (-(1 : ℝ) / (m : ℝ))) t ^ (-(m : ℤ))‖ = Real.exp 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_zpow, norm_circlePt (Real.exp_pos _).le, zpow_neg, zpow_natCast,
    ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 1
  field_simp

private lemma norm_remainder_j_le {k n j : ℕ} (hk : 5 ≤ k) (hn : max (2 * k) 16 ≤ n)
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    ‖∫ t in (0 : ℝ)..1,
      (1 - circlePt (Real.exp (-(1 : ℝ) / ((n - k : ℕ) : ℝ))) t)⁻¹ ^ (k - j - 1) *
        rsPoly n (circlePt (Real.exp (-(1 : ℝ) / ((n - k : ℕ) : ℝ))) t) ^ j *
        circlePt (Real.exp (-(1 : ℝ) / ((n - k : ℕ) : ℝ))) t ^ (-((n - k : ℕ) : ℤ))‖ ≤
      3 * Real.exp 1 * (2 + 2 * Real.sqrt 2) ^ j *
        (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by
  set m : ℕ := n - k with hm_def
  have hm : 1 ≤ m := by omega
  set r : ℝ := Real.exp (-(1 : ℝ) / (m : ℝ)) with hr_def
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_neg_of_neg_of_pos (by norm_num) this)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  set α : ℝ := ((k - 2 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) with hα_def
  set δ : ℝ := (n : ℝ) ^ (-α) with hδ_def
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos (-α)
  have hα_ge_half : (1 : ℝ) / 2 ≤ α := by
    rw [hα_def, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hδ_le : δ ≤ 1 / 4 := by
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    calc
      δ = (n : ℝ) ^ (-α) := rfl
      _ ≤ (n : ℝ) ^ (-((1 : ℝ) / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ ≤ (16 : ℝ) ^ (-((1 : ℝ) / 2)) := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) hn16 (by norm_num))
      _ = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsq]
        norm_num
  set F : ℝ → ℂ := fun t =>
    (1 - circlePt r t)⁻¹ ^ (k - j - 1) * rsPoly n (circlePt r t) ^ j *
      circlePt r t ^ (-(m : ℤ))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun t : ℝ => (1 - circlePt r t)⁻¹ ^ (k - j - 1)) :=
      ((continuous_const.sub (continuous_circlePt r)).inv₀
        (one_sub_circlePt_ne_zero hr0.le hr1)).pow (k - j - 1)
    have h2 : Continuous (fun t : ℝ => rsPoly n (circlePt r t) ^ j) := by
      simp_rw [← rsPolyPoly_eval n]
      exact ((continuous_eval_poly (rsPolyPoly n)).comp (continuous_circlePt r)).pow j
    have h3 : Continuous (fun t : ℝ => circlePt r t ^ (-(m : ℤ))) := by
      have : (fun t : ℝ => circlePt r t ^ (-(m : ℤ))) =
          fun t : ℝ => (r : ℂ) ^ (-(m : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
        funext t; exact circlePt_zpow r t (-(m : ℤ))
      rw [this]
      fun_prop
    exact (h1.mul h2).mul h3
  have hsplit :
      ∫ t in (0 : ℝ)..1, F t =
        (∫ t in (0 : ℝ)..δ, F t) + (∫ t in δ..(1 - δ), F t) + (∫ t in (1 - δ)..1, F t) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 δ)
      (hF_cont.intervalIntegrable (μ := volume) δ (1 - δ))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) 0 (1 - δ))
      (hF_cont.intervalIntegrable (μ := volume) (1 - δ) 1)
    rw [← h123, ← h12]
  rw [hsplit]
  set C : ℝ := 2 + 2 * Real.sqrt 2
  have hC_pos : 0 < C := by positivity
  have hrs : ∀ t : ℝ, ‖rsPoly n (circlePt r t) ^ j‖ ≤ C ^ j * (n : ℝ) ^ ((j : ℝ) / 2) := by
    intro t
    rw [norm_pow]
    have h1 : ‖rsPoly n (circlePt r t)‖ ≤ C * Real.sqrt (n : ℝ) :=
      norm_rsPoly_le_of_norm_le_one (by rw [norm_circlePt hr0.le]; exact hr1.le)
    calc
      ‖rsPoly n (circlePt r t)‖ ^ j ≤ (C * Real.sqrt (n : ℝ)) ^ j :=
        pow_le_pow_left₀ (norm_nonneg _) h1 j
      _ = C ^ j * Real.sqrt (n : ℝ) ^ j := mul_pow _ _ _
      _ = C ^ j * (n : ℝ) ^ ((j : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
        ring_nf
  have hmajor_pt : ∀ t : ℝ,
      ‖F t‖ ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) := by
    intro t
    have hinv : ‖(1 - circlePt r t)⁻¹‖ ≤ (n : ℝ) := by
      calc
        ‖(1 - circlePt r t)⁻¹‖ ≤ (1 - r)⁻¹ := inv_one_sub_norm_le_all hr0.le hr1 t
        _ ≤ (m : ℝ) + 1 := inv_one_sub_exp_le hm
        _ ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
    have hinv_pow : ‖(1 - circlePt r t)⁻¹ ^ (k - j - 1)‖ ≤ (n : ℝ) ^ (k - j - 1) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hinv _
    calc
      ‖F t‖ = ‖(1 - circlePt r t)⁻¹ ^ (k - j - 1)‖ * ‖rsPoly n (circlePt r t) ^ j‖ *
          ‖circlePt r t ^ (-(m : ℤ))‖ := by
        simp [F]
      _ ≤ (n : ℝ) ^ (k - j - 1) * (C ^ j * (n : ℝ) ^ ((j : ℝ) / 2)) * Real.exp 1 := by
        rw [norm_circlePt_neg_pow_eq_exp hm t]
        gcongr
        exact hrs t
      _ = Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) := by
        rw [Real.rpow_add hn_pos, Real.rpow_natCast]
        ring
  have hexp_major :
      ((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2 + (-α) ≤ ((k - 2 : ℕ) : ℝ) - 1 / 4 := by
    rw [hα_def]
    have hkj1 : ((k - j - 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hk5' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [hkj1, hk1, hk2]
    have hfrac : 1 - ((k : ℝ) - 2) / ((k : ℝ) - 1) = 1 / ((k : ℝ) - 1) := by
      field_simp; ring
    have hinv4 : 1 / ((k : ℝ) - 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hk1_pos (by norm_num)]; linarith
    linarith
  have hI1a :
      ‖∫ t in (0 : ℝ)..δ, F t‖ ≤
        Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := F) (a := 0) (b := δ)
      (C := Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2))
      (fun t _ => hmajor_pt t)
    calc
      ‖∫ t in (0 : ℝ)..δ, F t‖
          ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) * |δ - 0| :=
        hbound
      _ = Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2 + (-α)) := by
        rw [sub_zero, abs_of_pos hδ_pos, hδ_def, mul_assoc, ← Real.rpow_add hn_pos]
      _ ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by gcongr
  have hI1b :
      ‖∫ t in (1 - δ)..1, F t‖ ≤
        Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := F) (a := 1 - δ) (b := 1)
      (C := Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2))
      (fun t _ => hmajor_pt t)
    calc
      ‖∫ t in (1 - δ)..1, F t‖
          ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) *
              |1 - (1 - δ)| := hbound
      _ = Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2 + (-α)) := by
        rw [sub_sub_cancel, abs_of_pos hδ_pos, hδ_def, mul_assoc, ← Real.rpow_add hn_pos]
      _ ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by gcongr
  have hminor_pt : ∀ t ∈ Set.uIoc δ (1 - δ),
      ‖F t‖ ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have hinv : ‖(1 - circlePt r t)⁻¹‖ ≤ δ⁻¹ :=
      inv_one_sub_norm_le_minor hm hδ_pos ht.1.le ht.2
    have hinv_pow : ‖(1 - circlePt r t)⁻¹ ^ (k - j - 1)‖ ≤
        (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ)) := by
      rw [norm_pow]
      calc
        ‖(1 - circlePt r t)⁻¹‖ ^ (k - j - 1) ≤ (δ⁻¹) ^ (k - j - 1) :=
          pow_le_pow_left₀ (norm_nonneg _) hinv _
        _ = ((n : ℝ) ^ α) ^ (k - j - 1) := by
          rw [hδ_def, Real.rpow_neg hn_pos.le, inv_inv]
        _ = (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    calc
      ‖F t‖ = ‖(1 - circlePt r t)⁻¹ ^ (k - j - 1)‖ * ‖rsPoly n (circlePt r t) ^ j‖ *
          ‖circlePt r t ^ (-(m : ℤ))‖ := by
        simp [F]
      _ ≤ (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ)) * (C ^ j * (n : ℝ) ^ ((j : ℝ) / 2)) *
          Real.exp 1 := by
        rw [norm_circlePt_neg_pow_eq_exp hm t]
        gcongr
        exact hrs t
      _ = Real.exp 1 * C ^ j * (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) := by
        rw [Real.rpow_add hn_pos]
        ring
  have hexp_minor :
      α * ((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2 ≤ ((k - 2 : ℕ) : ℝ) - 1 / 4 := by
    rw [hα_def]
    have hkj1 : ((k - j - 1 : ℕ) : ℝ) = (k : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp; ring
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hk5' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [hkj1, hk1, hk2]
    have halg :
        ((k : ℝ) - 2) / ((k : ℝ) - 1) * ((k : ℝ) - 1 - (j : ℝ)) + (j : ℝ) / 2 =
          ((k : ℝ) - 2) - (j : ℝ) * (((k : ℝ) - 3) / (2 * ((k : ℝ) - 1))) := by
      field_simp
      ring
    rw [halg]
    have hfrac : (1 : ℝ) / 4 ≤ ((k : ℝ) - 3) / (2 * ((k : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    nlinarith
  have hI2 :
      ‖∫ t in δ..(1 - δ), F t‖ ≤
        Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := F) (a := δ) (b := 1 - δ)
      (C := Real.exp 1 * C ^ j * (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2))
      hminor_pt
    have hlen : |(1 - δ) - δ| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc
      ‖∫ t in δ..(1 - δ), F t‖
          ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) *
              |(1 - δ) - δ| := hbound
      _ ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) * 1 := by
        gcongr
      _ = Real.exp 1 * C ^ j * (n : ℝ) ^ (α * ((k - j - 1 : ℕ) : ℝ) + (j : ℝ) / 2) := mul_one _
      _ ≤ Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by gcongr
  calc
    ‖(∫ t in (0 : ℝ)..δ, F t) + (∫ t in δ..(1 - δ), F t) + (∫ t in (1 - δ)..1, F t)‖
        ≤ ‖(∫ t in (0 : ℝ)..δ, F t) + (∫ t in δ..(1 - δ), F t)‖ +
            ‖∫ t in (1 - δ)..1, F t‖ := norm_add_le _ _
    _ ≤ ‖∫ t in (0 : ℝ)..δ, F t‖ + ‖∫ t in δ..(1 - δ), F t‖ +
          ‖∫ t in (1 - δ)..1, F t‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 3 * Real.exp 1 * C ^ j * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by linarith

private lemma norm_remainder_k_le {k n : ℕ} (hk : 5 ≤ k) (hn : max (2 * k) 16 ≤ n) :
    ‖∫ t in (0 : ℝ)..1,
      (1 - circlePt (Real.exp (-(1 : ℝ) / ((n - k : ℕ) : ℝ))) t) *
        rsPoly n (circlePt (Real.exp (-(1 : ℝ) / ((n - k : ℕ) : ℝ))) t) ^ k *
        circlePt (Real.exp (-(1 : ℝ) / ((n - k : ℕ) : ℝ))) t ^ (-((n - k : ℕ) : ℤ))‖ ≤
      2 * Real.exp 1 * (2 + 2 * Real.sqrt 2) ^ k *
        (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by
  set m : ℕ := n - k
  have hm : 1 ≤ m := by omega
  set r : ℝ := Real.exp (-(1 : ℝ) / (m : ℝ))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_neg_of_neg_of_pos (by norm_num) this)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  set C : ℝ := 2 + 2 * Real.sqrt 2
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - circlePt r t) * rsPoly n (circlePt r t) ^ k * circlePt r t ^ (-(m : ℤ))‖ ≤
        2 * Real.exp 1 * C ^ k * (n : ℝ) ^ ((k : ℝ) / 2) := by
    intro t _
    have h1 : ‖1 - circlePt r t‖ ≤ 2 := by
      calc
        ‖1 - circlePt r t‖ ≤ ‖(1 : ℂ)‖ + ‖circlePt r t‖ := norm_sub_le _ _
        _ = 1 + r := by rw [norm_one, norm_circlePt hr0.le]
        _ ≤ 2 := by linarith
    have h2 : ‖rsPoly n (circlePt r t) ^ k‖ ≤ C ^ k * (n : ℝ) ^ ((k : ℝ) / 2) := by
      rw [norm_pow]
      have hbd : ‖rsPoly n (circlePt r t)‖ ≤ C * Real.sqrt (n : ℝ) :=
        norm_rsPoly_le_of_norm_le_one (by rw [norm_circlePt hr0.le]; exact hr1.le)
      calc
        ‖rsPoly n (circlePt r t)‖ ^ k ≤ (C * Real.sqrt (n : ℝ)) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) hbd k
        _ = C ^ k * Real.sqrt (n : ℝ) ^ k := mul_pow _ _ _
        _ = C ^ k * (n : ℝ) ^ ((k : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
          ring_nf
    calc
      ‖(1 - circlePt r t) * rsPoly n (circlePt r t) ^ k * circlePt r t ^ (-(m : ℤ))‖
          = ‖1 - circlePt r t‖ * ‖rsPoly n (circlePt r t) ^ k‖ * ‖circlePt r t ^ (-(m : ℤ))‖ := by
        simp
      _ ≤ 2 * (C ^ k * (n : ℝ) ^ ((k : ℝ) / 2)) * Real.exp 1 := by
        rw [norm_circlePt_neg_pow_eq_exp hm t]
        gcongr
      _ = 2 * Real.exp 1 * C ^ k * (n : ℝ) ^ ((k : ℝ) / 2) := by ring
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hexp : (k : ℝ) / 2 ≤ ((k - 2 : ℕ) : ℝ) - 1 / 4 := by
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
    have hk5' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  calc
    ‖∫ t in (0 : ℝ)..1,
      (1 - circlePt r t) * rsPoly n (circlePt r t) ^ k * circlePt r t ^ (-(m : ℤ))‖
        ≤ 2 * Real.exp 1 * C ^ k * (n : ℝ) ^ ((k : ℝ) / 2) * |(1 : ℝ) - 0| := hbound
    _ = 2 * Real.exp 1 * C ^ k * (n : ℝ) ^ ((k : ℝ) / 2) := by simp
    _ ≤ 2 * Real.exp 1 * C ^ k * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by gcongr

private lemma choose_lower_bound {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (n : ℝ) ^ (k - 2) / ((2 : ℝ) ^ (k - 2) * ((k - 2).factorial : ℝ)) ≤
      ((n - 2).choose (k - 2) : ℝ) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (n - 2) (k - 2)
  have hprod_le : ((n : ℝ) / 2) ^ (k - 2) ≤ (((n - 2).descFactorial (k - 2)) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc
      ((n : ℝ) / 2) ^ (k - 2) = ∏ _i ∈ Finset.range (k - 2), ((n : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range (k - 2), (((n - 2 - i : ℕ)) : ℝ) := by
        gcongr with i hi
        have hi' : i < k - 2 := Finset.mem_range.mp hi
        have hle : n ≤ 2 * (n - 2 - i) := by omega
        have hleR : (n : ℝ) ≤ 2 * ((n - 2 - i : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
  have hfac_pos : (0 : ℝ) < ((k - 2).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_iff₀ (by positivity)]
  have hcast : (((n - 2).descFactorial (k - 2)) : ℝ) =
      ((k - 2).factorial : ℝ) * ((n - 2).choose (k - 2) : ℝ) := by
    exact_mod_cast hdesc
  have hpow : ((n : ℝ) / 2) ^ (k - 2) = (n : ℝ) ^ (k - 2) / (2 : ℝ) ^ (k - 2) := by
    rw [div_pow]
  rw [hpow, div_le_iff₀ (by positivity), hcast] at hprod_le
  linarith

/-! ### Theorem 1: eventual strict monotonicity of $r(k, A, n)$ -/

/-- Theorem 1 (`main.tex:66-68`, `225`), explicit Rudin–Shapiro instance: for every $k > 4$,
there exists $n_0$ such that $r(k, A, n - 1) < r(k, A, n)$ for all $n > n_0$. -/
theorem theorem1_rsSet (k : ℕ) (hk : 4 < k) :
    ∃ n₀ : ℕ, ∀ n > n₀, repCount k rsSet (n - 1) < repCount k rsSet n := by
  have hk5 : 5 ≤ k := by omega
  set C : ℝ := 2 + 2 * Real.sqrt 2
  set K : ℝ :=
    (∑ j ∈ Finset.Icc 1 (k - 1), (k.choose j : ℝ) * (3 * Real.exp 1 * C ^ j)) +
      2 * Real.exp 1 * C ^ k
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ ∑ j ∈ Finset.Icc 1 (k - 1), (k.choose j : ℝ) * (3 * Real.exp 1 * C ^ j) :=
      Finset.sum_nonneg fun j _ => by positivity
    have h2 : 0 < 2 * Real.exp 1 * C ^ k := by positivity
    linarith
  set D : ℝ := (2 : ℝ) ^ (k - 2) * ((k - 2).factorial : ℝ)
  have hD_pos : 0 < D := by
    have : (0 : ℝ) < ((k - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((K * D) ^ 4)
  refine ⟨max (max (2 * k) 16) N, fun n hn => ?_⟩
  have hn_big : max (2 * k) 16 ≤ n := le_trans (le_max_left _ _) hn.le
  have hn_N : N < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn_gt : (K * D) ^ 4 < (n : ℝ) := lt_trans hN (Nat.cast_lt.mpr hn_N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℕ := n - k
  have hm : 1 ≤ m := by omega
  set r : ℝ := Real.exp (-(1 : ℝ) / (m : ℝ))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_neg_of_neg_of_pos (by norm_num) this)
  have hid := two_pow_mul_repCount_sub (k := k) (n := n) (by omega) (by omega) hr0 hr1
  set R_err : ℂ :=
    (∑ j ∈ Finset.Icc 1 (k - 1),
      (k.choose j : ℂ) *
        ∫ t in (0 : ℝ)..1,
          (1 - circlePt r t)⁻¹ ^ (k - j - 1) * rsPoly n (circlePt r t) ^ j *
            circlePt r t ^ (-(m : ℤ))) +
    ∫ t in (0 : ℝ)..1,
      (1 - circlePt r t) * rsPoly n (circlePt r t) ^ k * circlePt r t ^ (-(m : ℤ))
  have hR_bound : ‖R_err‖ ≤ K * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by
    have hsum_le :
        ‖∑ j ∈ Finset.Icc 1 (k - 1),
          (k.choose j : ℂ) *
            ∫ t in (0 : ℝ)..1,
              (1 - circlePt r t)⁻¹ ^ (k - j - 1) * rsPoly n (circlePt r t) ^ j *
                circlePt r t ^ (-(m : ℤ))‖ ≤
        (∑ j ∈ Finset.Icc 1 (k - 1), (k.choose j : ℝ) * (3 * Real.exp 1 * C ^ j)) *
          (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by
      rw [Finset.sum_mul]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
      simp only [Finset.mem_Icc] at hj
      rw [norm_mul, Complex.norm_natCast, mul_assoc]
      gcongr
      exact norm_remainder_j_le hk5 hn_big hj.1 hj.2
    have hk_le := norm_remainder_k_le hk5 hn_big
    calc
      ‖R_err‖ ≤
          ‖∑ j ∈ Finset.Icc 1 (k - 1),
            (k.choose j : ℂ) *
              ∫ t in (0 : ℝ)..1,
                (1 - circlePt r t)⁻¹ ^ (k - j - 1) * rsPoly n (circlePt r t) ^ j *
                  circlePt r t ^ (-(m : ℤ))‖ +
          ‖∫ t in (0 : ℝ)..1,
            (1 - circlePt r t) * rsPoly n (circlePt r t) ^ k * circlePt r t ^ (-(m : ℤ))‖ :=
        norm_add_le _ _
      _ ≤ (∑ j ∈ Finset.Icc 1 (k - 1), (k.choose j : ℝ) * (3 * Real.exp 1 * C ^ j)) *
            (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) +
          2 * Real.exp 1 * C ^ k * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by gcongr
      _ = K * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by ring
  have hmain_gt : K * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) < ((n - 2).choose (k - 2) : ℝ) := by
    have hKD_lt : K * D < (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : ((K * D) ^ 4) ^ ((1 : ℝ) / 4) < (n : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_lt_rpow (by positivity) hn_gt (by norm_num)
      have h2 : ((K * D) ^ 4) ^ ((1 : ℝ) / 4) = K * D := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hpow_eq :
        (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) =
          (n : ℝ) ^ (k - 2) := by
      rw [← Real.rpow_add hn_pos]
      have : ((k - 2 : ℕ) : ℝ) - 1 / 4 + 1 / 4 = ((k - 2 : ℕ) : ℝ) := by ring
      rw [this, Real.rpow_natCast]
    have hstrict :
        K * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) < (n : ℝ) ^ (k - 2) / D := by
      rw [lt_div_iff₀ hD_pos]
      calc
        K * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) * D
            = (K * D) * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by ring
        _ < (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (((k - 2 : ℕ) : ℝ) - 1 / 4) := by
          gcongr
        _ = (n : ℝ) ^ (k - 2) := by rw [mul_comm, hpow_eq]
    exact lt_of_lt_of_le hstrict
      (choose_lower_bound (by omega) (le_trans (le_max_left _ _) hn_big))
  have hre :
      ((2 : ℂ) ^ k * ((repCount k rsSet n : ℂ) - (repCount k rsSet (n - 1) : ℂ))).re =
        (2 : ℝ) ^ k * ((repCount k rsSet n : ℝ) - (repCount k rsSet (n - 1) : ℝ)) := by
    have h1 : (2 : ℂ) ^ k * ((repCount k rsSet n : ℂ) - (repCount k rsSet (n - 1) : ℂ)) =
        (((2 : ℝ) ^ k * ((repCount k rsSet n : ℝ) - (repCount k rsSet (n - 1) : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.ofReal_re]
  have hre_rhs :
      (((n - 2).choose (k - 2) : ℂ) + R_err).re =
        ((n - 2).choose (k - 2) : ℝ) + R_err.re := by
    simp
  have hre_eq :
      (2 : ℝ) ^ k * ((repCount k rsSet n : ℝ) - (repCount k rsSet (n - 1) : ℝ)) =
        ((n - 2).choose (k - 2) : ℝ) + R_err.re := by
    have hid' : (2 : ℂ) ^ k * ((repCount k rsSet n : ℂ) - (repCount k rsSet (n - 1) : ℂ)) =
        ((n - 2).choose (k - 2) : ℂ) + R_err := by
      rw [hid, add_assoc]
    have hcongr := congrArg Complex.re hid'
    rwa [hre, hre_rhs] at hcongr
  have hneg_R : -‖R_err‖ ≤ R_err.re := by
    linarith [Complex.abs_re_le_norm R_err, neg_abs_le R_err.re]
  have hpos_diff :
      0 < (2 : ℝ) ^ k * ((repCount k rsSet n : ℝ) - (repCount k rsSet (n - 1) : ℝ)) := by
    linarith
  have hlt_real : (repCount k rsSet (n - 1) : ℝ) < (repCount k rsSet n : ℝ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    nlinarith
  exact_mod_cast hlt_real

/-- Eventual strict monotonicity of `repCount k rsSet` on `{n | n₀ < n}` for every $k > 4$
(`main.tex:68`). -/
theorem theorem1_rsSet_strictMonoOn (k : ℕ) (hk : 4 < k) :
    ∃ n₀ : ℕ, StrictMonoOn (repCount k rsSet) {n : ℕ | n₀ < n} := by
  obtain ⟨n₀, hn₀⟩ := theorem1_rsSet k hk
  refine ⟨n₀, fun a ha b hb hab => ?_⟩
  simp only [Set.mem_ofPred_eq] at ha hb
  have hstep : ∀ d : ℕ, repCount k rsSet a < repCount k rsSet (a + d + 1) := by
    intro d
    induction d with
    | zero =>
      simpa using hn₀ (a + 1) (by omega)
    | succ d ih =>
      exact lt_trans ih (by simpa [Nat.add_assoc] using hn₀ (a + (d + 1) + 1) (by omega))
  have hba : b = a + (b - a - 1) + 1 := by omega
  rw [hba]
  exact hstep (b - a - 1)

/-- Theorem 1 (`main.tex:66-68`): there exists a subset $A \subseteq \mathbb{N}_{>0}$ of natural
density $1/2$ such that for every $k > 4$, $r(k, A, n)$ is strictly increasing for all
$n > n_0(k)$. -/
theorem theorem1 :
    ∃ A : Set ℕ, A ⊆ posNats ∧ HasNaturalDensity A (1 / 2) ∧
      ∀ k > 4, ∃ n₀ : ℕ,
        (∀ n > n₀, repCount k A (n - 1) < repCount k A n) ∧
        StrictMonoOn (repCount k A) {n : ℕ | n₀ < n} := by
  refine ⟨rsSet, rsSet_subset_posNats, rsSet_hasNaturalDensity, fun k hk => ?_⟩
  obtain ⟨n₀, hn₀⟩ := theorem1_rsSet k hk
  refine ⟨n₀, hn₀, fun a ha b hb hab => ?_⟩
  simp only [Set.mem_ofPred_eq] at ha hb
  have hstep : ∀ d : ℕ, repCount k rsSet a < repCount k rsSet (a + d + 1) := by
    intro d
    induction d with
    | zero => simpa using hn₀ (a + 1) (by omega)
    | succ d ih =>
      exact lt_trans ih (by simpa [Nat.add_assoc] using hn₀ (a + (d + 1) + 1) (by omega))
  have hba : b = a + (b - a - 1) + 1 := by omega
  rw [hba]
  exact hstep (b - a - 1)

/-- Concrete witness: $r(5, A, 5) = 1$, attained uniquely by $(1, 1, 1, 1, 1)$. -/
theorem repCount_five_rsSet_five : repCount 5 rsSet 5 = 1 := by
  rw [repCount_def, Set.orderedRep_def]
  have hset :
      {f : Fin 5 → ℕ | (∀ i, f i ∈ rsSet) ∧ ∑ i, f i = 5} = {fun _ => 1} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf, hsum⟩
      have hge : ∀ i : Fin 5, 1 ≤ f i := fun i => (hf i).1
      funext i
      by_contra hne
      have hgt : 2 ≤ f i := by have := hge i; omega
      have hsum_gt : 5 < ∑ j : Fin 5, f j := by
        have h1 : ∑ j ∈ Finset.univ.erase i, (1 : ℕ) ≤ ∑ j ∈ Finset.univ.erase i, f j :=
          Finset.sum_le_sum fun j _ => hge j
        have h2 : ∑ j : Fin 5, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
        omega
      omega
    · rintro rfl
      exact ⟨fun _ => one_mem_rsSet, by decide⟩
  rw [hset, Set.ncard_singleton]

end Papers.dombi_additive_properties_certain_sets_2002
