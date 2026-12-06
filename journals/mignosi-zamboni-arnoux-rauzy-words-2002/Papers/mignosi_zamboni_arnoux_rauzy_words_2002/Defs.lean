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

public import PaperLib.Combinatorics.Words.RightSpecial
public import PaperLib.Combinatorics.Words.SturmianWords
public import PaperLib.Combinatorics.Words.PalindromicClosure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Definitions for Arnoux–Rauzy Sequences, Words, Morphisms, and Generalized `ggcd`

This module defines the core objects from Mignosi and Zamboni (2002), "On the number of
Arnoux–Rauzy words":

* Left-extension sets, left-special factors, and bispecial factors of one-sided infinite words
  (`leftExtensions`, `IsLeftSpecial`, `leftSpecialFactorsOfLength`, `leftSpecialCount`,
  `IsBispecialInSeq`), complementing `PaperLib.Combinatorics.Words.RightSpecial`.
* Arnoux–Rauzy sequences (`IsArnouxRauzySeq`), the set of Arnoux–Rauzy words (`ArnouxRauzyWords`,
  `ArnouxRauzyWordsOfLength`), right-special factors of `AR` (`RightSpecialARWordsOfLength`,
  `rightSpecialARCount`), and bispecial factors (`BispecialARWordsOfLength`, `bispecialARCount`,
  as well as the literal condition `IsBispecialLiteralInAR` of Lemma 2).
* The Arnoux–Rauzy morphisms `tau a` (matching `List.justinLeft a`) and their action `tauInf a`
  on one-sided infinite words.
* The multidimensional Euclidean algorithm (`vecNorm`, `arStep`, `arLimit`, `ggcd`,
  `primitiveVectors`, `primitiveVectorsOfNorm`).
-/

public section

namespace Papers.mignosi_zamboni_arnoux_rauzy_words_2002

open InfiniteWord

/-! ### 1. Left-Special and Bispecial Factors of One-Sided Words -/

section LeftSpecial

variable {α : Type*}

/-- Left extensions `{a : α | a :: u ∈ oneSidedWordFactors w}` of a finite word `u` in `w`. -/
@[nolint defsWithUnderscore]
def leftExtensions (w : ℕ → α) (u : List α) : Set α :=
  {a : α | a :: u ∈ oneSidedWordFactors w}

theorem leftExtensions_def (w : ℕ → α) (u : List α) :
    leftExtensions w u = {a : α | a :: u ∈ oneSidedWordFactors w} := by
  unfold leftExtensions; rfl

@[simp]
theorem mem_leftExtensions_iff {w : ℕ → α} {u : List α} {a : α} :
    a ∈ leftExtensions w u ↔ a :: u ∈ oneSidedWordFactors w := by
  unfold leftExtensions; rfl

theorem leftExtensions_finite [Finite α] (w : ℕ → α) (u : List α) :
    (leftExtensions w u).Finite := Set.toFinite _

theorem leftExtensions_subset_of_isPrefix (w : ℕ → α) {u v : List α} (hpre : v <+: u) :
    leftExtensions w u ⊆ leftExtensions w v := by
  intro a ha
  rw [mem_leftExtensions_iff] at ha ⊢
  exact mem_oneSidedWordFactors_of_isInfix (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩).isInfix ha

/-- A finite word `u` is left-special in `w : ℕ → α` if there exist two distinct letters `a ≠ b`
such that both `a :: u` and `b :: u` occur as factors of `w`. -/
@[nolint defsWithUnderscore]
def IsLeftSpecial (w : ℕ → α) (u : List α) : Prop :=
  ∃ a b : α, a ≠ b ∧ a :: u ∈ oneSidedWordFactors w ∧ b :: u ∈ oneSidedWordFactors w

theorem isLeftSpecial_def (w : ℕ → α) (u : List α) : IsLeftSpecial w u =
    ∃ a b : α, a ≠ b ∧ a :: u ∈ oneSidedWordFactors w ∧ b :: u ∈ oneSidedWordFactors w := by
  unfold IsLeftSpecial; rfl

@[simp]
theorem isLeftSpecial_iff {w : ℕ → α} {u : List α} : IsLeftSpecial w u ↔
    ∃ a b : α, a ≠ b ∧ a :: u ∈ oneSidedWordFactors w ∧ b :: u ∈ oneSidedWordFactors w := by
  unfold IsLeftSpecial; rfl

theorem IsLeftSpecial.mem_oneSidedWordFactors {w : ℕ → α} {u : List α}
    (hu : IsLeftSpecial w u) : u ∈ oneSidedWordFactors w := by
  obtain ⟨a, _, _, ha, _⟩ := hu
  exact mem_oneSidedWordFactors_of_isInfix (List.suffix_cons a u).isInfix ha

theorem isLeftSpecial_iff_two_le_ncard [Finite α] {w : ℕ → α} {u : List α} :
    IsLeftSpecial w u ↔ 2 ≤ (leftExtensions w u).ncard := by
  rw [Nat.succ_le_iff, Set.one_lt_ncard_iff (leftExtensions_finite w u), isLeftSpecial_iff]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ => ⟨a, b, mem_leftExtensions_iff.mpr ha,
      mem_leftExtensions_iff.mpr hb, hab⟩,
    fun ⟨a, b, ha, hb, hab⟩ => ⟨a, b, hab, mem_leftExtensions_iff.mp ha,
      mem_leftExtensions_iff.mp hb⟩⟩

theorem IsLeftSpecial.of_isPrefix {w : ℕ → α} {u v : List α} (hpre : v <+: u)
    (hu : IsLeftSpecial w u) : IsLeftSpecial w v := by
  obtain ⟨a, b, hab, ha, hb⟩ := hu
  exact ⟨a, b, hab,
    leftExtensions_subset_of_isPrefix w hpre ha,
    leftExtensions_subset_of_isPrefix w hpre hb⟩

/-- The set of length-`n` left-special factors of `w : ℕ → α`. -/
@[nolint defsWithUnderscore]
def leftSpecialFactorsOfLength (w : ℕ → α) (n : ℕ) : Set (List α) :=
  {u ∈ oneSidedLanguageOfLength w n | IsLeftSpecial w u}

theorem leftSpecialFactorsOfLength_def (w : ℕ → α) (n : ℕ) :
    leftSpecialFactorsOfLength w n = {u ∈ oneSidedLanguageOfLength w n | IsLeftSpecial w u} := by
  unfold leftSpecialFactorsOfLength; rfl

@[simp]
theorem mem_leftSpecialFactorsOfLength_iff {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ leftSpecialFactorsOfLength w n ↔ u ∈ oneSidedLanguageOfLength w n ∧ IsLeftSpecial w u := by
  unfold leftSpecialFactorsOfLength; rfl

theorem mem_leftSpecialFactorsOfLength_iff_length {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ leftSpecialFactorsOfLength w n ↔ u.length = n ∧ IsLeftSpecial w u := by
  rw [mem_leftSpecialFactorsOfLength_iff]
  constructor
  · rintro ⟨hu, hls⟩
    exact ⟨length_eq_of_mem_oneSidedLanguageOfLength hu, hls⟩
  · rintro ⟨hlen, hls⟩
    refine ⟨?_, hls⟩
    obtain ⟨i, hi⟩ := hls.mem_oneSidedWordFactors
    rw [hlen] at hi
    exact ⟨i, hi⟩

theorem leftSpecialFactorsOfLength_subset (w : ℕ → α) (n : ℕ) :
    leftSpecialFactorsOfLength w n ⊆ oneSidedLanguageOfLength w n :=
  fun _ h => (mem_leftSpecialFactorsOfLength_iff.mp h).1

theorem leftSpecialFactorsOfLength_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (leftSpecialFactorsOfLength w n).Finite :=
  (oneSidedLanguageOfLength_finite w n).subset (leftSpecialFactorsOfLength_subset w n)

/-- Number of left-special factors of length `n` in `w : ℕ → α`. -/
@[nolint defsWithUnderscore]
noncomputable def leftSpecialCount (w : ℕ → α) (n : ℕ) : ℕ :=
  (leftSpecialFactorsOfLength w n).ncard

theorem leftSpecialCount_def (w : ℕ → α) (n : ℕ) :
    leftSpecialCount w n = (leftSpecialFactorsOfLength w n).ncard := by
  unfold leftSpecialCount; rfl

/-- A word `u` is bispecial in `w` if it is both right-special and left-special in `w`. -/
@[nolint defsWithUnderscore]
def IsBispecialInSeq (w : ℕ → α) (u : List α) : Prop :=
  IsRightSpecial w u ∧ IsLeftSpecial w u

theorem isBispecialInSeq_def (w : ℕ → α) (u : List α) :
    IsBispecialInSeq w u = (IsRightSpecial w u ∧ IsLeftSpecial w u) := by
  unfold IsBispecialInSeq; rfl

@[simp]
theorem isBispecialInSeq_iff {w : ℕ → α} {u : List α} :
    IsBispecialInSeq w u ↔ IsRightSpecial w u ∧ IsLeftSpecial w u := by
  unfold IsBispecialInSeq; rfl

theorem IsBispecialInSeq.mem_oneSidedWordFactors {w : ℕ → α} {u : List α}
    (hu : IsBispecialInSeq w u) : u ∈ oneSidedWordFactors w :=
  hu.1.mem_oneSidedWordFactors

end LeftSpecial

/-! ### 2. Arnoux–Rauzy Sequences and Words (Definition 1) -/

section ArnouxRauzyDefs

/-- Definition 1 (`main.tex:45-50`): A sequence `ω : ℕ → Fin k` with `k ≥ 2` is an
Arnoux–Rauzy sequence if it is recurrent, has complexity `(k - 1) * m + 1` for all `m`,
and has a unique right-special factor and a unique left-special factor of each length `m`. -/
@[nolint defsWithUnderscore]
def IsArnouxRauzySeq (k : ℕ) (ω : ℕ → Fin k) : Prop :=
  2 ≤ k ∧
    IsRecurrentOneSided ω ∧
    (∀ m : ℕ, oneSidedComplexity ω m = (k - 1) * m + 1) ∧
    (∀ m : ℕ, rightSpecialCount ω m = 1) ∧
    (∀ m : ℕ, leftSpecialCount ω m = 1)

/-- The set `AR_∞(k)` of all Arnoux–Rauzy sequences on `Fin k`. -/
@[nolint defsWithUnderscore]
def ArnouxRauzySeqs (k : ℕ) : Set (ℕ → Fin k) :=
  {ω | IsArnouxRauzySeq k ω}

/-- The set `AR(k)` of all Arnoux–Rauzy words on `Fin k` (factors of some `ω ∈ AR_∞(k)`). -/
@[nolint defsWithUnderscore]
def ArnouxRauzyWords (k : ℕ) : Set (List (Fin k)) :=
  {u | ∃ ω ∈ ArnouxRauzySeqs k, u ∈ oneSidedWordFactors ω}

/-- The set `AR_n(k)` of all Arnoux–Rauzy words of length `n` on `Fin k`. -/
@[nolint defsWithUnderscore]
def ArnouxRauzyWordsOfLength (k n : ℕ) : Set (List (Fin k)) :=
  {u ∈ ArnouxRauzyWords k | u.length = n}

/-- Right-special factors of `AR(k)` of length `n`. -/
@[nolint defsWithUnderscore]
def RightSpecialARWordsOfLength (k n : ℕ) : Set (List (Fin k)) :=
  {u ∈ ArnouxRauzyWordsOfLength k n |
    ∃ b c : Fin k, b ≠ c ∧ u ++ [b] ∈ ArnouxRauzyWords k ∧ u ++ [c] ∈ ArnouxRauzyWords k}

/-- Number `r(n)` of right-special factors of `AR(k)` of length `n`. -/
@[nolint defsWithUnderscore]
noncomputable def rightSpecialARCount (k n : ℕ) : ℕ :=
  (RightSpecialARWordsOfLength k n).ncard

/-- The literal bispecial condition on `u ∈ AR(k)` stated in Lemma 2 (`main.tex:94`):
`∃ a ≠ b, c ≠ d` such that `a :: u, b :: u, u ++ [c], u ++ [d] ∈ AR(k)`. -/
@[nolint defsWithUnderscore]
def IsBispecialLiteralInAR (k : ℕ) (u : List (Fin k)) : Prop :=
  u ∈ ArnouxRauzyWords k ∧
    ∃ a b c d : Fin k, a ≠ b ∧ c ≠ d ∧
      a :: u ∈ ArnouxRauzyWords k ∧ b :: u ∈ ArnouxRauzyWords k ∧
      u ++ [c] ∈ ArnouxRauzyWords k ∧ u ++ [d] ∈ ArnouxRauzyWords k

/-- The set `B(n)` of bispecial words of length `n` in `AR(k)`, i.e., length-`n` words that are
bispecial factors of some Arnoux–Rauzy sequence `ω ∈ AR_∞(k)`. -/
@[nolint defsWithUnderscore]
def BispecialARWordsOfLength (k n : ℕ) : Set (List (Fin k)) :=
  {u : List (Fin k) | u.length = n ∧ ∃ ω ∈ ArnouxRauzySeqs k, IsBispecialInSeq ω u}

/-- Number `b(n)` of bispecial words of length `n` in `AR(k)`. -/
@[nolint defsWithUnderscore]
noncomputable def bispecialARCount (k n : ℕ) : ℕ :=
  (BispecialARWordsOfLength k n).ncard

theorem isArnouxRauzySeq_iff {k : ℕ} {ω : ℕ → Fin k} :
    IsArnouxRauzySeq k ω ↔
      2 ≤ k ∧
        IsRecurrentOneSided ω ∧
        (∀ m : ℕ, oneSidedComplexity ω m = (k - 1) * m + 1) ∧
        (∀ m : ℕ, rightSpecialCount ω m = 1) ∧
        (∀ m : ℕ, leftSpecialCount ω m = 1) := by
  unfold IsArnouxRauzySeq; rfl

@[simp]
theorem mem_arnouxRauzySeqs_iff {k : ℕ} {ω : ℕ → Fin k} :
    ω ∈ ArnouxRauzySeqs k ↔ IsArnouxRauzySeq k ω := by
  unfold ArnouxRauzySeqs; rfl

@[simp]
theorem mem_arnouxRauzyWords_iff {k : ℕ} {u : List (Fin k)} :
    u ∈ ArnouxRauzyWords k ↔ ∃ ω ∈ ArnouxRauzySeqs k, u ∈ oneSidedWordFactors ω := by
  unfold ArnouxRauzyWords; rfl

theorem mem_arnouxRauzyWordsOfLength_iff {k n : ℕ} {u : List (Fin k)} :
    u ∈ ArnouxRauzyWordsOfLength k n ↔ u ∈ ArnouxRauzyWords k ∧ u.length = n := by
  unfold ArnouxRauzyWordsOfLength; rfl

theorem mem_rightSpecialARWordsOfLength_iff {k n : ℕ} {u : List (Fin k)} :
    u ∈ RightSpecialARWordsOfLength k n ↔
      u ∈ ArnouxRauzyWordsOfLength k n ∧
        ∃ b c : Fin k, b ≠ c ∧ u ++ [b] ∈ ArnouxRauzyWords k ∧ u ++ [c] ∈ ArnouxRauzyWords k := by
  unfold RightSpecialARWordsOfLength; rfl

theorem rightSpecialARCount_def (k n : ℕ) :
    rightSpecialARCount k n = (RightSpecialARWordsOfLength k n).ncard := by
  unfold rightSpecialARCount; rfl

theorem isBispecialLiteralInAR_iff {k : ℕ} {u : List (Fin k)} :
    IsBispecialLiteralInAR k u ↔
      u ∈ ArnouxRauzyWords k ∧
        ∃ a b c d : Fin k, a ≠ b ∧ c ≠ d ∧
          a :: u ∈ ArnouxRauzyWords k ∧ b :: u ∈ ArnouxRauzyWords k ∧
          u ++ [c] ∈ ArnouxRauzyWords k ∧ u ++ [d] ∈ ArnouxRauzyWords k := by
  unfold IsBispecialLiteralInAR; rfl

theorem mem_bispecialARWordsOfLength_iff {k n : ℕ} {u : List (Fin k)} :
    u ∈ BispecialARWordsOfLength k n ↔
      u.length = n ∧ ∃ ω ∈ ArnouxRauzySeqs k, IsBispecialInSeq ω u := by
  unfold BispecialARWordsOfLength; rfl

theorem bispecialARCount_def (k n : ℕ) :
    bispecialARCount k n = (BispecialARWordsOfLength k n).ncard := by
  unfold bispecialARCount; rfl

theorem arnouxRauzyWordsOfLength_finite (k n : ℕ) : (ArnouxRauzyWordsOfLength k n).Finite := by
  refine (Set.finite_range (List.ofFn : (Fin n → Fin k) → List (Fin k))).subset ?_
  rintro u ⟨_, rfl⟩
  exact ⟨fun i => u[i], List.ofFn_getElem⟩

theorem rightSpecialARWordsOfLength_finite (k n : ℕ) :
    (RightSpecialARWordsOfLength k n).Finite :=
  (arnouxRauzyWordsOfLength_finite k n).subset fun _ h => h.1

theorem bispecialARWordsOfLength_finite (k n : ℕ) :
    (BispecialARWordsOfLength k n).Finite := by
  refine (arnouxRauzyWordsOfLength_finite k n).subset ?_
  rintro u ⟨hlen, ω, hω, hbi⟩
  exact ⟨⟨ω, hω, hbi.mem_oneSidedWordFactors⟩, hlen⟩

end ArnouxRauzyDefs

/-! ### 3. The Morphisms `τ_a` on Words and Sequences -/

section MorphismTau

variable {α : Type*} [DecidableEq α]

/-- The Arnoux–Rauzy morphism `τ_a` on words (`main.tex:65`), defined by `τ_a(a) = [a]` and
`τ_a(b) = [a, b]` for `b ≠ a`. This coincides with `List.justinLeft a`. -/
@[nolint defsWithUnderscore]
def tau (a : α) (w : List α) : List α :=
  List.justinLeft a w

theorem tau_def (a : α) (w : List α) : tau a w = List.justinLeft a w := by
  unfold tau; rfl

@[simp]
theorem tau_nil (a : α) : tau a [] = [] := List.justinLeft_nil a

@[simp]
theorem tau_cons (a b : α) (w : List α) :
    tau a (b :: w) = (if b = a then [a] else [a, b]) ++ tau a w :=
  List.justinLeft_cons a b w

theorem tau_singleton (a b : α) :
    tau a [b] = if b = a then [a] else [a, b] :=
  List.justinLeft_singleton a b

@[simp]
theorem tau_append (a : α) (u v : List α) :
    tau a (u ++ v) = tau a u ++ tau a v :=
  List.justinLeft_append a u v

theorem tau_injective (a : α) : Function.Injective (tau (α := α) a) :=
  List.justinLeft_injective a

theorem length_le_tau (a : α) (w : List α) : w.length ≤ (tau a w).length :=
  List.length_le_justinLeft a w

/-- Cumulative block start index of `ω : ℕ → α` under `τ_a`. -/
@[nolint defsWithUnderscore]
def tauBlockStart (a : α) (ω : ℕ → α) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if ω i = a then 1 else 2

@[simp]
theorem tauBlockStart_zero (a : α) (ω : ℕ → α) : tauBlockStart a ω 0 = 0 := by
  simp [tauBlockStart]

@[simp]
theorem tauBlockStart_succ (a : α) (ω : ℕ → α) (n : ℕ) :
    tauBlockStart a ω (n + 1) = tauBlockStart a ω n + if ω n = a then 1 else 2 := by
  simp [tauBlockStart, Finset.sum_range_succ]

theorem tauBlockStart_strictMono (a : α) (ω : ℕ → α) : StrictMono (tauBlockStart a ω) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [tauBlockStart_succ]
  split_ifs <;> omega

theorem le_tauBlockStart (a : α) (ω : ℕ → α) (n : ℕ) : n ≤ tauBlockStart a ω n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tauBlockStart_succ]
    split_ifs <;> omega

theorem tauBlockStart_le_two_mul (a : α) (ω : ℕ → α) (n : ℕ) :
    tauBlockStart a ω n ≤ 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tauBlockStart_succ]
    split_ifs <;> omega

private lemma exists_lt_tauBlockStart (a : α) (ω : ℕ → α) (m : ℕ) :
    ∃ n, m < tauBlockStart a ω (n + 1) :=
  ⟨m, by have := le_tauBlockStart a ω (m + 1); omega⟩

/-- Block index `n` containing output position `m` in `τ_a(ω)`. -/
@[nolint defsWithUnderscore]
def tauBlockIndex (a : α) (ω : ℕ → α) (m : ℕ) : ℕ :=
  Nat.find (exists_lt_tauBlockStart a ω m)

theorem tauBlockStart_le_of_tauBlockIndex (a : α) (ω : ℕ → α) (m : ℕ) :
    tauBlockStart a ω (tauBlockIndex a ω m) ≤ m := by
  unfold tauBlockIndex
  rcases hk : Nat.find (exists_lt_tauBlockStart a ω m) with _ | n
  · simp
  · have := Nat.find_min (exists_lt_tauBlockStart a ω m) (m := n) (by omega)
    omega

theorem lt_tauBlockStart_succ_of_tauBlockIndex (a : α) (ω : ℕ → α) (m : ℕ) :
    m < tauBlockStart a ω (tauBlockIndex a ω m + 1) := by
  unfold tauBlockIndex
  exact Nat.find_spec (exists_lt_tauBlockStart a ω m)

/-- Action of `τ_a` on a one-sided infinite word `ω : ℕ → α`. -/
@[nolint defsWithUnderscore]
def tauInf (a : α) (ω : ℕ → α) (m : ℕ) : α :=
  if m = tauBlockStart a ω (tauBlockIndex a ω m) then a else ω (tauBlockIndex a ω m)

theorem tauInf_apply (a : α) (ω : ℕ → α) (m : ℕ) :
    tauInf a ω m =
      if m = tauBlockStart a ω (tauBlockIndex a ω m) then a else ω (tauBlockIndex a ω m) := by
  unfold tauInf; rfl

end MorphismTau

/-! ### 4. Multidimensional Euclidean Algorithm and Generalized `ggcd` -/

section GeneralizedPhi

/-- Coordinate sum `|z| = ∑ x_i` for `z : Fin k → ℕ` (`main.tex:152`). -/
@[expose, nolint defsWithUnderscore]
def vecNorm {k : ℕ} (z : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, z i

theorem vecNorm_def {k : ℕ} (z : Fin k → ℕ) : vecNorm z = ∑ i : Fin k, z i := by
  unfold vecNorm; rfl

/-- Least index `j : Fin k` minimizing `z j`. -/
@[expose, nolint defsWithUnderscore]
def arMinIdx {k : ℕ} (hk : 0 < k) (z : Fin k → ℕ) : Fin k :=
  let S : Finset (Fin k) := Finset.univ.filter fun j => ∀ i : Fin k, z j ≤ z i
  S.min' (by
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image z
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hj i (Finset.mem_univ _)⟩⟩)

theorem arMinIdx_le {k : ℕ} (hk : 0 < k) (z : Fin k → ℕ) (i : Fin k) :
    z (arMinIdx hk z) ≤ z i := by
  have hmem : arMinIdx hk z ∈ Finset.univ.filter fun j => ∀ i : Fin k, z j ≤ z i :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2 i

theorem arMinIdx_le_of_le {k : ℕ} (hk : 0 < k) (z : Fin k → ℕ) {j : Fin k}
    (hj : ∀ i : Fin k, z j ≤ z i) : arMinIdx hk z ≤ j := by
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-- One step `f(z)` of the multidimensional Euclidean algorithm (`main.tex:152-155`). -/
@[expose, nolint defsWithUnderscore]
def arStep {k : ℕ} (z : Fin k → ℕ) : Fin k → ℕ :=
  if hk : 0 < k then
    let j := arMinIdx hk z
    fun i => if i = j then z i else z i - z j
  else z

theorem arStep_of_pos {k : ℕ} (hk : 0 < k) (z : Fin k → ℕ) :
    arStep z = fun i => if i = arMinIdx hk z then z i else z i - z (arMinIdx hk z) := by
  unfold arStep
  split_ifs
  rfl

theorem arStep_eq_self_of_zero_dim {k : ℕ} (hk : ¬ 0 < k) (z : Fin k → ℕ) :
    arStep z = z := by
  unfold arStep
  split_ifs
  rfl

/-- Stable limit `f̃(z)` of `f^n(z)` (`main.tex:156`). -/
@[expose, nolint defsWithUnderscore]
def arLimit {k : ℕ} (z : Fin k → ℕ) : Fin k → ℕ :=
  arStep^[vecNorm z] z

theorem arLimit_def {k : ℕ} (z : Fin k → ℕ) : arLimit z = arStep^[vecNorm z] z := by
  unfold arLimit; rfl

/-- Generalized greatest common divisor `ggcd(z) = |f̃(z)|` (`main.tex:156-158`). -/
@[expose, nolint defsWithUnderscore]
def ggcd {k : ℕ} (z : Fin k → ℕ) : ℕ :=
  vecNorm (arLimit z)

theorem ggcd_def {k : ℕ} (z : Fin k → ℕ) : ggcd z = vecNorm (arLimit z) := by
  unfold ggcd; rfl

/-- The set `P` of vectors `z ∈ ℕ^k` with `ggcd(z) = 1` (`main.tex:164`). -/
@[nolint defsWithUnderscore]
def primitiveVectors (k : ℕ) : Set (Fin k → ℕ) :=
  {z | ggcd z = 1}

/-- The set `P(n)` of vectors `z ∈ P` with `|z| = n` (`main.tex:164`). -/
@[nolint defsWithUnderscore]
def primitiveVectorsOfNorm (k n : ℕ) : Set (Fin k → ℕ) :=
  {z | z ∈ primitiveVectors k ∧ vecNorm z = n}

@[simp]
theorem mem_primitiveVectors_iff {k : ℕ} {z : Fin k → ℕ} :
    z ∈ primitiveVectors k ↔ ggcd z = 1 := by
  unfold primitiveVectors; rfl

@[simp]
theorem mem_primitiveVectorsOfNorm_iff {k n : ℕ} {z : Fin k → ℕ} :
    z ∈ primitiveVectorsOfNorm k n ↔ ggcd z = 1 ∧ vecNorm z = n := by
  unfold primitiveVectorsOfNorm primitiveVectors; rfl

end GeneralizedPhi

end Papers.mignosi_zamboni_arnoux_rauzy_words_2002
