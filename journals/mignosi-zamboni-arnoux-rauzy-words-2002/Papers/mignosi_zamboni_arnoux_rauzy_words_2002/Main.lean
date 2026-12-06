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

public import Papers.mignosi_zamboni_arnoux_rauzy_words_2002.SpecialFactors
public import Papers.mignosi_zamboni_arnoux_rauzy_words_2002.GeneralizedPhi

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Counting Theorems for Arnoux–Rauzy and Sturmian Words

This module proves:
* **Theorem 1** (`theorem1`, `main.tex:166`): `b(n) = |P((k - 1) n + k)|` for all `k ≥ 2` and
  `n : ℕ`, via the canonical bijection `psiVec k : B(n) → P((k - 1) n + k)`.
* **Sturmian Equivalence** (`isSturmianOneSided_iff_isArnouxRauzySeq`): for `k = 2`,
  `IsSturmianOneSided ω ↔ IsArnouxRauzySeq 2 ω`.
* **Corollary 5** (`corollary5`, `main.tex:182`): `bispecialSturmianCount n = Nat.totient (n + 2)`.
* **Corollary 4** (`corollary4`, `main.tex:129-133`):
  `sturmianWordsCount n = 1 + ∑_{i=1}^n (n - i + 1) φ(i)`.
* **Corollary 6** (`corollary6`, `main.tex:197-200`): closed-form formula for `|AR_n|` in terms of
  `|P((k - 1) i + k)|` for `n ≥ 1`.
-/

public section

namespace Papers.mignosi_zamboni_arnoux_rauzy_words_2002

open InfiniteWord

/-! ### 1. The Vector Map `psiVec` and Longest Proper Bispecial Prefixes -/

section PsiVecSection

private def psiSuffixIndices (k : ℕ) (u : List (Fin k)) (i : Fin k) : Finset ℕ :=
  (Finset.range u.length).filter fun m => i :: u.take m <:+ u

private lemma mem_psiSuffixIndices_iff {k : ℕ} {u : List (Fin k)} {i : Fin k} {m : ℕ} :
    m ∈ psiSuffixIndices k u i ↔ m < u.length ∧ i :: u.take m <:+ u := by
  simp [psiSuffixIndices]

private lemma take_length_eq_of_isPrefix {α : Type*} {u v : List α} (h : v <+: u) :
    u.take v.length = v := by
  obtain ⟨r, rfl⟩ := h
  simp

private lemma eq_of_isSuffix_of_length_eq {α : Type*} {u s₁ s₂ : List α}
    (h₁ : s₁ <:+ u) (h₂ : s₂ <:+ u) (hlen : s₁.length = s₂.length) : s₁ = s₂ := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  have hp : p₁ ++ s₁ = p₂ ++ s₂ := hp₁.trans hp₂.symm
  have hplen : p₁.length = p₂.length := by
    have := congrArg List.length hp
    simp only [List.length_append] at this
    omega
  exact (List.append_inj hp hplen).2

private lemma isSuffix_of_isPrefix_palindrome {α : Type*} {u v : List α}
    (hu : u.Palindrome) (hv : v.Palindrome) (hpre : v <+: u) : v <:+ u := by
  have hrev := List.reverse_suffix.mpr hpre
  rwa [hu.reverse_eq, hv.reverse_eq] at hrev

private lemma cons_isSuffix_of_prefix_palindrome {α : Type*} {u v : List α} {i : α}
    (hu : u.Palindrome) (hv : v.Palindrome) (hpre : v ++ [i] <+: u) : i :: v <:+ u := by
  have hrev := List.reverse_suffix.mpr hpre
  rw [List.reverse_append, List.reverse_singleton, hu.reverse_eq, hv.reverse_eq] at hrev
  simpa [List.singleton_append] using hrev

private lemma prefix_cons_of_cons_isSuffix_palindrome {α : Type*} {u v : List α} {i : α}
    (hu : u.Palindrome) (hv : v.Palindrome) (hsuf : i :: v <:+ u) : v ++ [i] <+: u := by
  have hrev := List.reverse_prefix.mpr hsuf
  rw [List.reverse_cons, hu.reverse_eq, hv.reverse_eq] at hrev
  exact hrev

/-- The canonical vector `ψ(u) ∈ ℕ^k` associated with a bispecial factor `u` (`main.tex:168`):
for each `i : Fin k`, let `v` be the longest proper prefix of `u` such that `i :: v` is a suffix
of `u` (equivalently, right-special in any AR sequence containing `u` as a bispecial factor), and
set `(ψ(u))_i = |u| - |v|`; if no such proper prefix exists, set `(ψ(u))_i = |u| + 1`. -/
@[nolint defsWithUnderscore]
def psiVec (k : ℕ) (u : List (Fin k)) (i : Fin k) : ℕ :=
  let S := psiSuffixIndices k u i
  if h : S.Nonempty then u.length - S.max' h else u.length + 1

private lemma psiVec_def' (k : ℕ) (u : List (Fin k)) (i : Fin k) :
    psiVec k u i =
      if h : (psiSuffixIndices k u i).Nonempty then
        u.length - (psiSuffixIndices k u i).max' h
      else u.length + 1 := rfl

theorem psiVec_nil (k : ℕ) (i : Fin k) : psiVec k [] i = 1 := by
  simp [psiVec_def', psiSuffixIndices]

/-- Equivalence with the `ω`-dependent formulation in `main.tex:168`: whenever `u` is bispecial
in `ω ∈ AR_∞(k)`, `i :: v` (`v` proper prefix of `u`) is right-special in `ω` iff `i :: v <:+ u`. -/
theorem isRightSpecial_cons_take_iff_isSuffix {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {u : List (Fin k)} (hbi : IsBispecialInSeq ω u)
    {m : ℕ} (hm : m < u.length) (i : Fin k) :
    IsRightSpecial ω (i :: u.take m) ↔ i :: u.take m <:+ u := by
  have hurs : IsRightSpecial ω u := (isBispecialInSeq_iff.mp hbi).1
  constructor
  · intro hrs
    refine rightSpecial_suffix_of_le hω ?_ hrs hurs
    simp [List.length_take]; omega
  · intro hsuf
    exact hurs.of_isSuffix hsuf

theorem psiVec_pos {k : ℕ} (u : List (Fin k)) (i : Fin k) : 0 < psiVec k u i := by
  rw [psiVec_def']
  split_ifs with h
  · have hm : (psiSuffixIndices k u i).max' h < u.length :=
      (mem_psiSuffixIndices_iff.mp (Finset.max'_mem _ h)).1
    omega
  · omega

theorem psiVec_le_length_add_one {k : ℕ} (u : List (Fin k)) (i : Fin k) :
    psiVec k u i ≤ u.length + 1 := by
  rw [psiVec_def']
  split_ifs with h <;> omega

/-- Predicate capturing that `v` is the longest proper prefix of `u` that is bispecial in `ω`. -/
@[nolint defsWithUnderscore]
def IsLongestProperBispecialPrefix {k : ℕ} (ω : ℕ → Fin k) (u v : List (Fin k)) : Prop :=
  v.length < u.length ∧ v <+: u ∧ IsBispecialInSeq ω v ∧
    ∀ w : List (Fin k), v.length < w.length → w.length < u.length → w <+: u →
      ¬ IsBispecialInSeq ω w

private lemma exists_longestProperBispecialPrefix {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {u : List (Fin k)} (hne : u ≠ [])
    (hbi : IsBispecialInSeq ω u) :
    ∃ v : List (Fin k), ∃ i : Fin k,
      IsLongestProperBispecialPrefix ω u v ∧ v ++ [i] <+: u ∧ i :: v <:+ u := by
  classical
  let B : Finset ℕ := (Finset.range u.length).filter fun m => IsBispecialInSeq ω (u.take m)
  have h0 : 0 ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_range, List.length_pos_of_ne_nil hne,
      List.take_zero]
    exact ⟨trivial, isBispecialInSeq_nil hω⟩
  have hB : B.Nonempty := ⟨0, h0⟩
  let m₀ := B.max' hB
  have hm₀_mem : m₀ < u.length ∧ IsBispecialInSeq ω (u.take m₀) := by
    have hm := Finset.mem_filter.mp (Finset.max'_mem B hB)
    exact ⟨Finset.mem_range.mp hm.1, hm.2⟩
  let v := u.take m₀
  have hvlen : v.length = m₀ := List.length_take_of_le (le_of_lt hm₀_mem.1)
  have hlt : v.length < u.length := by rw [hvlen]; exact hm₀_mem.1
  have hpre_v : v <+: u := List.take_prefix m₀ u
  have hvbi : IsBispecialInSeq ω v := hm₀_mem.2
  have hmax : ∀ w : List (Fin k), v.length < w.length → w.length < u.length → w <+: u →
      ¬ IsBispecialInSeq ω w := by
    intro w hvw hwu hwpre hwbi
    have hw_take : u.take w.length = w := take_length_eq_of_isPrefix hwpre
    have hw_mem : w.length ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_range]
      exact ⟨hwu, hw_take.symm ▸ hwbi⟩
    have hle : w.length ≤ m₀ := Finset.le_max' B w.length hw_mem
    omega
  let i : Fin k := u[v.length]'hlt
  have hvi_pre : v ++ [i] <+: u := by
    have htake_v : u.take v.length = v := by simp [v, hvlen]
    have htake : u.take (v.length + 1) = v ++ [i] := by
      rw [List.take_succ_eq_append_getElem hlt, htake_v]
    rw [← htake]
    exact List.take_prefix (v.length + 1) u
  have hu_pal : u.Palindrome := isPalindrome_of_isBispecial u.length hω le_rfl hbi
  have hv_pal : v.Palindrome := isPalindrome_of_isBispecial v.length hω le_rfl hvbi
  have hiv_suf : i :: v <:+ u := cons_isSuffix_of_prefix_palindrome hu_pal hv_pal hvi_pre
  exact ⟨v, i, ⟨hlt, hpre_v, hvbi, hmax⟩, hvi_pre, hiv_suf⟩

private lemma psiVec_step_nonmin {k : ℕ} {ω : ℕ → Fin k} (hω : IsArnouxRauzySeq k ω)
    {u v : List (Fin k)} {i : Fin k} (hbi : IsBispecialInSeq ω u)
    (hlong : IsLongestProperBispecialPrefix ω u v) (hvi : v ++ [i] <+: u) :
    i :: v <:+ u ∧ psiVec k u i = u.length - v.length ∧
      ∀ j : Fin k, j ≠ i → psiVec k u j = (u.length - v.length) + psiVec k v j := by
  obtain ⟨hlt, hvpre, hvbi, hmax⟩ := hlong
  have hu_pal : u.Palindrome := isPalindrome_of_isBispecial u.length hω le_rfl hbi
  have hv_pal : v.Palindrome := isPalindrome_of_isBispecial v.length hω le_rfl hvbi
  have hiv_suf : i :: v <:+ u := cons_isSuffix_of_prefix_palindrome hu_pal hv_pal hvi
  have hvsuf : v <:+ u := isSuffix_of_isPrefix_palindrome hu_pal hv_pal hvpre
  have htake_v : u.take v.length = v := take_length_eq_of_isPrefix hvpre
  have hm_le_v : ∀ j : Fin k, ∀ m ∈ psiSuffixIndices k u j, m ≤ v.length := by
    intro j m hm
    obtain ⟨hm_lt, hm_suf⟩ := mem_psiSuffixIndices_iff.mp hm
    by_contra hgt
    have hv_lt_m : v.length < m := not_le.mp hgt
    have hwm_pre : u.take m <+: u := List.take_prefix m u
    have hwm_len : (u.take m).length = m := List.length_take_of_le (le_of_lt hm_lt)
    have hwm_ls : IsLeftSpecial ω (u.take m) :=
      IsLeftSpecial.of_isPrefix hwm_pre (isBispecialInSeq_iff.mp hbi).2
    have hwm_rs : IsRightSpecial ω (u.take m) :=
      (isBispecialInSeq_iff.mp hbi).1.of_isSuffix
        ((List.suffix_cons j (u.take m)).trans hm_suf)
    exact hmax (u.take m) (by omega) (by omega) hwm_pre (isBispecialInSeq_iff.mpr ⟨hwm_rs, hwm_ls⟩)
  have hpsi_i : psiVec k u i = u.length - v.length := by
    have hv_mem : v.length ∈ psiSuffixIndices k u i := by
      rw [mem_psiSuffixIndices_iff, htake_v]
      exact ⟨hlt, hiv_suf⟩
    have hne : (psiSuffixIndices k u i).Nonempty := ⟨v.length, hv_mem⟩
    have hmax_eq : (psiSuffixIndices k u i).max' hne = v.length :=
      le_antisymm (Finset.max'_le _ _ _ fun m hm => hm_le_v i m hm) (Finset.le_max' _ _ hv_mem)
    rw [psiVec_def', dite_eq_iff.mpr (Or.inl ⟨hne, rfl⟩), hmax_eq]
  refine ⟨hiv_suf, hpsi_i, ?_⟩
  intro j hji
  have hS_eq : psiSuffixIndices k u j = psiSuffixIndices k v j := by
    ext m
    rw [mem_psiSuffixIndices_iff, mem_psiSuffixIndices_iff]
    constructor
    · rintro ⟨hm_lt, hm_suf⟩
      have hm_le : m ≤ v.length := hm_le_v j m (mem_psiSuffixIndices_iff.mpr ⟨hm_lt, hm_suf⟩)
      have hm_ne : m ≠ v.length := by
        intro heq
        subst heq
        rw [htake_v] at hm_suf
        have heq_suf : j :: v = i :: v := eq_of_isSuffix_of_length_eq hm_suf hiv_suf rfl
        exact hji (List.cons.inj heq_suf).1
      have hm_lt_v : m < v.length := lt_of_le_of_ne hm_le hm_ne
      have htake_eq : u.take m = v.take m := by
        rw [← htake_v, List.take_take, min_eq_left (le_of_lt hm_lt_v)]
      rw [htake_eq] at hm_suf
      have hrs_jv : IsRightSpecial ω (j :: v.take m) :=
        (isBispecialInSeq_iff.mp hbi).1.of_isSuffix hm_suf
      have hsuf_v : j :: v.take m <:+ v := by
        refine rightSpecial_suffix_of_le hω ?_ hrs_jv (isBispecialInSeq_iff.mp hvbi).1
        simp [List.length_take]; omega
      exact ⟨hm_lt_v, hsuf_v⟩
    · rintro ⟨hm_lt_v, hm_suf_v⟩
      have hm_lt_u : m < u.length := lt_trans hm_lt_v hlt
      have htake_eq : u.take m = v.take m := by
        rw [← htake_v, List.take_take, min_eq_left (le_of_lt hm_lt_v)]
      rw [htake_eq]
      exact ⟨hm_lt_u, hm_suf_v.trans hvsuf⟩
  rw [psiVec_def', psiVec_def', hS_eq]
  split_ifs with hne
  · have hm_lt : (psiSuffixIndices k v j).max' hne < v.length :=
      (mem_psiSuffixIndices_iff.mp (Finset.max'_mem _ hne)).1
    omega
  · omega

end PsiVecSection

/-! ### 2. Desubstitution Formula for `psiVec` and Unique Bispecial Extension -/

section DesubstitutionPsi

private lemma psiVec_tau_append_decode_mem {k : ℕ} {ν : ℕ → Fin k} {v₀ : List (Fin k)}
    (hv₀_rs : IsRightSpecial ν v₀) (a i : Fin k) {m' : ℕ} (hm'_pos : 0 < m')
    (hm'_mem : m' ∈ psiSuffixIndices k (tau a v₀ ++ [a]) i) :
    ∃ m₀ ∈ psiSuffixIndices k v₀ i, m' = (tau a (v₀.take m₀) ++ [a]).length := by
  let v := tau a v₀ ++ [a]
  obtain ⟨hm'_lt, hm'_suf⟩ := mem_psiSuffixIndices_iff.mp hm'_mem
  have hv_rs : IsRightSpecial (tauInf a ν) v :=
    (isRightSpecial_tauInf_tau_append a ν v₀).mpr hv₀_rs
  have hiv_rs : IsRightSpecial (tauInf a ν) (i :: v.take m') := hv_rs.of_isSuffix hm'_suf
  have htake_pre : v.take m' <+: v := List.take_prefix m' v
  have htake_len : (v.take m').length = m' := List.length_take_of_le (le_of_lt hm'_lt)
  have htake_ne : v.take m' ≠ [] := by
    intro hnil
    have : (v.take m').length = 0 := by simp [hnil]
    omega
  obtain ⟨tv, htv⟩ := tau_append_singleton_head a v₀
  have htake_head : (v.take m').head htake_ne = a := by
    have h0_lt : 0 < (v.take m').length := List.length_pos_of_ne_nil htake_ne
    have hv_0_lt : 0 < v.length := by simp [v]
    rw [← List.getElem_zero h0_lt]
    have hv_take0 : (v.take m')[0]'h0_lt = v[0]'hv_0_lt := List.getElem_take
    rw [hv_take0]
    simp [v, htv]
  rcases decode_rightSpecial_tauInf a ν (List.cons_ne_nil i (v.take m')) hiv_rs with
    ⟨w, hw_eq, _, _⟩ | ⟨b, w', hba, hw_eq, _, _⟩
  · have hia : i = a := by
      obtain ⟨tw, htw⟩ := tau_append_singleton_head a w
      rw [htw] at hw_eq
      exact (List.cons.inj hw_eq).1
    have hw_ne : w ≠ [] := by
      intro hnil
      rw [hnil, tau_nil, List.nil_append] at hw_eq
      have hlen_w := congrArg List.length hw_eq
      simp only [List.length_cons, List.length_nil, htake_len] at hlen_w
      omega
    obtain ⟨y, w', rfl⟩ := List.exists_cons_of_ne_nil hw_ne
    have hya : y = a := by
      by_contra hne_ya
      rw [tau_cons] at hw_eq
      simp only [hne_ya, ↓reduceIte, List.cons_append] at hw_eq
      have htake_eq := (List.cons.inj hw_eq).2
      have hhd := congrArg List.head? htake_eq
      rw [List.head?_eq_some_head htake_ne, htake_head] at hhd
      exact hne_ya (Option.some.inj hhd).symm
    rw [hya, tau_cons] at hw_eq
    simp only [↓reduceIte, List.cons_append] at hw_eq
    have htake_eq : v.take m' = tau a w' ++ [a] := (List.cons.inj hw_eq).2
    have hcnt : w'.length + 1 ≤ v₀.length + 1 := by
      have hc := (htake_eq ▸ htake_pre).count_le a
      rwa [count_tau_append_singleton, count_tau_append_singleton] at hc
    have hw'_lt : w'.length < v₀.length := by
      refine lt_of_le_of_ne (by omega) ?_
      intro hlen_eq
      have heq_w' : w' = v₀ :=
        eq_of_tau_append_prefix_eq_length a (htake_eq ▸ htake_pre) hlen_eq
      have hlen_m' : m' = v.length := by rw [← htake_len, htake_eq, heq_w']
      rw [hlen_m'] at hm'_lt
      exact Nat.lt_irrefl _ hm'_lt
    have hw'_pre : w' <+: v₀ :=
      (tau_append_prefix_tau_append_iff a w' v₀ hw'_lt).mp (htake_eq ▸ htake_pre)
    have htake_w' : v₀.take w'.length = w' := take_length_eq_of_isPrefix hw'_pre
    have hsuf_w' : i :: w' <:+ v₀ := by
      rw [hia, ← tau_append_suffix_tau_append_iff a (a :: w') v₀]
      have : tau a (a :: w') ++ [a] = a :: v.take m' := by
        rw [tau_cons]
        simp [htake_eq]
      rw [this]
      rw [hia] at hm'_suf
      exact hm'_suf
    refine ⟨w'.length, mem_psiSuffixIndices_iff.mpr ⟨hw'_lt, ?_⟩, ?_⟩
    · rwa [htake_w']
    · rw [htake_w', ← htake_eq, htake_len]
  · have hia : i ≠ a ∧ b = i := by
      rw [tau_cons] at hw_eq
      simp only [hba, ↓reduceIte, List.cons_append] at hw_eq
      have htail := (List.cons.inj hw_eq).2
      have hbi : b = i := (List.cons.inj htail).1.symm
      exact ⟨hbi ▸ hba, hbi⟩
    rcases hia with ⟨hia, hbi⟩
    rw [hbi] at hba hw_eq
    rw [tau_cons] at hw_eq
    simp only [hia, ↓reduceIte, List.cons_append] at hw_eq
    have htake_eq : v.take m' = tau a w' ++ [a] := (List.cons.inj (List.cons.inj hw_eq).2).2
    have hcnt : w'.length + 1 ≤ v₀.length + 1 := by
      have hc := (htake_eq ▸ htake_pre).count_le a
      rwa [count_tau_append_singleton, count_tau_append_singleton] at hc
    have hw'_lt : w'.length < v₀.length := by
      refine lt_of_le_of_ne (by omega) ?_
      intro hlen_eq
      have heq_w' : w' = v₀ :=
        eq_of_tau_append_prefix_eq_length a (htake_eq ▸ htake_pre) hlen_eq
      have hlen_m' : m' = v.length := by rw [← htake_len, htake_eq, heq_w']
      rw [hlen_m'] at hm'_lt
      exact Nat.lt_irrefl _ hm'_lt
    have hw'_pre : w' <+: v₀ :=
      (tau_append_prefix_tau_append_iff a w' v₀ hw'_lt).mp (htake_eq ▸ htake_pre)
    have htake_w' : v₀.take w'.length = w' := take_length_eq_of_isPrefix hw'_pre
    have haiv_suf : a :: i :: v.take m' <:+ v := by
      obtain ⟨q, hq⟩ := hm'_suf
      have hq' : q ++ i :: v.take m' = v := hq
      have hq_ne : q ≠ [] := by
        intro hnil
        rw [hnil, List.nil_append] at hq'
        have hhd := congrArg List.head? hq'
        simp only [List.head?_cons, v, htv] at hhd
        exact hia (Option.some.inj hhd)
      have hv_fac : v ∈ oneSidedWordFactors (tauInf a ν) := hv_rs.mem_oneSidedWordFactors
      have hpairτ : ∀ m : ℕ, tauInf a ν m = a ∨ tauInf a ν (m + 1) = a := fun m =>
        by_cases (fun h : tauInf a ν m = a => Or.inl h)
          (fun h => Or.inr (tauInf_ne_a_adj a ν h).2.2)
      have hno : ∀ idx : ℕ, ∀ hi : idx + 1 < v.length,
          v[idx]'(by omega) ≠ a → v[idx + 1]'hi = a :=
        no_adj_ne_of_all_length_two hpairτ hv_fac
      have hq_last : q.getLast hq_ne = a := by
        by_contra hne_last
        have hq_pos : 0 < q.length := List.length_pos_of_ne_nil hq_ne
        have hv_len_eq := congrArg List.length hq'
        simp only [List.length_append, List.length_cons] at hv_len_eq
        have hi_lt : q.length - 1 + 1 < v.length := by omega
        have hq_idx : v[q.length - 1]'(by omega) = q.getLast hq_ne := by
          rw [List.getElem_of_eq hq'.symm, List.getElem_append_left (by omega),
            List.getLast_eq_getElem]
        have hv_next : v[q.length - 1 + 1]'hi_lt = i := by
          have hidx_eq : q.length - 1 + 1 = q.length := by omega
          have hveq : v[q.length - 1 + 1]'hi_lt = v[q.length]'(by omega) := by
            simp only [hidx_eq]
          rw [hveq, List.getElem_of_eq hq'.symm, List.getElem_append_right le_rfl]
          simp
        have ha_eq : v[q.length - 1 + 1]'hi_lt = a :=
          hno (q.length - 1) hi_lt (by rw [hq_idx]; exact hne_last)
        exact hia (hv_next.symm.trans ha_eq)
      obtain ⟨ql, qr, hqr⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hq_ne)
      have hq_eq : q = qr.reverse ++ [ql] := by
        have := congrArg List.reverse hqr
        simpa using this
      have hql_a : ql = a := by
        have hgl : (qr.reverse ++ [ql]).getLast (by simp) = a := by
          simpa [hq_eq] using hq_last
        simpa using hgl
      rw [hq_eq, hql_a, List.append_assoc, List.singleton_append] at hq'
      exact ⟨qr.reverse, hq'⟩
    have hsuf_w' : i :: w' <:+ v₀ := by
      rw [← tau_append_suffix_tau_append_iff a (i :: w') v₀]
      have : tau a (i :: w') ++ [a] = a :: i :: v.take m' := by
        rw [tau_cons]
        simp [hia, htake_eq]
      rwa [this]
    refine ⟨w'.length, mem_psiSuffixIndices_iff.mpr ⟨hw'_lt, ?_⟩, ?_⟩
    · rwa [htake_w']
    · rw [htake_w', ← htake_eq, htake_len]

private lemma psiVec_tau_append_encode_mem {k : ℕ} (a i : Fin k) (v₀ : List (Fin k))
    {m₀ : ℕ} (hm₀ : m₀ ∈ psiSuffixIndices k v₀ i) :
    (tau a (v₀.take m₀) ++ [a]).length ∈ psiSuffixIndices k (tau a v₀ ++ [a]) i := by
  obtain ⟨hm₀_lt, hm₀_suf⟩ := mem_psiSuffixIndices_iff.mp hm₀
  set x : Fin k := v₀[m₀]'hm₀_lt
  have htake1 : v₀.take (m₀ + 1) = v₀.take m₀ ++ [x] :=
    List.take_succ_eq_append_getElem hm₀_lt
  have hpre1 : v₀.take m₀ ++ [x] <+: v₀ := by
    rw [← htake1]
    exact List.take_prefix (m₀ + 1) v₀
  obtain ⟨r, hr⟩ := hpre1
  have hpre_tau : tau a (v₀.take m₀) ++ [a] <+: tau a v₀ := by
    have htau_eq : tau a v₀ = tau a (v₀.take m₀) ++ tau a [x] ++ tau a r := by
      conv_lhs => rw [← hr, tau_append, tau_append]
    rw [htau_eq]
    by_cases hvx : x = a
    · simp only [tau_singleton, hvx, ↓reduceIte]
      exact ⟨tau a r, by simp [List.append_assoc]⟩
    · simp only [tau_singleton, hvx, ↓reduceIte]
      exact ⟨[x] ++ tau a r, by simp [List.append_assoc]⟩
  have hlen_lt : (tau a (v₀.take m₀) ++ [a]).length < (tau a v₀ ++ [a]).length := by
    have := hpre_tau.length_le
    simp at this ⊢
    omega
  have hpre_v : tau a (v₀.take m₀) ++ [a] <+: tau a v₀ ++ [a] :=
    hpre_tau.trans (List.prefix_append _ _)
  have htake_eq : (tau a v₀ ++ [a]).take (tau a (v₀.take m₀) ++ [a]).length =
      tau a (v₀.take m₀) ++ [a] := take_length_eq_of_isPrefix hpre_v
  have hsuf_tau : tau a (i :: v₀.take m₀) ++ [a] <:+ tau a v₀ ++ [a] :=
    (tau_append_suffix_tau_append_iff a (i :: v₀.take m₀) v₀).mpr hm₀_suf
  rw [mem_psiSuffixIndices_iff, htake_eq]
  refine ⟨hlen_lt, ?_⟩
  by_cases hia : i = a
  · rw [hia, tau_cons] at hsuf_tau
    simp only [↓reduceIte, List.cons_append] at hsuf_tau
    rwa [hia]
  · rw [tau_cons] at hsuf_tau
    simp only [hia, ↓reduceIte, List.cons_append] at hsuf_tau
    exact (List.suffix_cons a _).trans hsuf_tau

private lemma psiVec_tau_append {k : ℕ} {ν : ℕ → Fin k} (_hν : IsArnouxRauzySeq k ν)
    {v₀ : List (Fin k)} (hv₀ : IsBispecialInSeq ν v₀) (a i : Fin k) :
    psiVec k (tau a v₀ ++ [a]) i =
      if h : (psiSuffixIndices k v₀ i).Nonempty then
        (tau a (v₀.drop ((psiSuffixIndices k v₀ i).max' h))).length
      else
        (tau a (i :: v₀)).length := by
  let v := tau a v₀ ++ [a]
  have hv₀_rs : IsRightSpecial ν v₀ := (isBispecialInSeq_iff.mp hv₀).1
  split_ifs with h0
  · set m₀ := (psiSuffixIndices k v₀ i).max' h0
    have hm₀_mem : m₀ ∈ psiSuffixIndices k v₀ i := Finset.max'_mem _ h0
    have hm₀_lt : m₀ < v₀.length := (mem_psiSuffixIndices_iff.mp hm₀_mem).1
    let m' := (tau a (v₀.take m₀) ++ [a]).length
    have hm'_mem : m' ∈ psiSuffixIndices k v i :=
      psiVec_tau_append_encode_mem a i v₀ hm₀_mem
    have hne : (psiSuffixIndices k v i).Nonempty := ⟨m', hm'_mem⟩
    have hm'_le : ∀ x ∈ psiSuffixIndices k v i, x ≤ m' := by
      intro x hx
      rcases Nat.eq_zero_or_pos x with rfl | hx_pos
      · omega
      · obtain ⟨m₁, hm₁_mem, rfl⟩ := psiVec_tau_append_decode_mem hv₀_rs a i hx_pos hx
        have hm₁_le : m₁ ≤ m₀ := Finset.le_max' _ m₁ hm₁_mem
        have hpre1 : v₀.take m₁ <+: v₀.take m₀ := by
          rw [show m₁ = min m₁ m₀ from (min_eq_left hm₁_le).symm, ← List.take_take]
          exact List.take_prefix m₁ _
        obtain ⟨r, hr⟩ := hpre1
        dsimp only [m']
        rw [← hr, tau_append]
        simp
    have hmax_eq : (psiSuffixIndices k v i).max' hne = m' :=
      le_antisymm (Finset.max'_le _ _ _ hm'_le) (Finset.le_max' _ _ hm'_mem)
    rw [psiVec_def', dite_eq_iff.mpr (Or.inl ⟨hne, rfl⟩), hmax_eq]
    have hsplit : v₀ = v₀.take m₀ ++ v₀.drop m₀ := (List.take_append_drop m₀ v₀).symm
    have ht : tau a v₀ = tau a (v₀.take m₀) ++ tau a (v₀.drop m₀) := by
      conv_lhs => rw [hsplit, tau_append]
    dsimp only [m', v]
    rw [ht]
    simp
    omega
  · by_cases hia : i = a
    · have hS_eq : psiSuffixIndices k v i = {0} := by
        ext x
        rw [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hx0
          obtain ⟨m₀, hm₀, _⟩ :=
            psiVec_tau_append_decode_mem hv₀_rs a i (Nat.pos_of_ne_zero hx0) hx
          exact h0 ⟨m₀, hm₀⟩
        · rintro rfl
          rw [mem_psiSuffixIndices_iff, hia]
          exact ⟨by simp [v], ⟨tau a v₀, by simp [v]⟩⟩
      have hne : (psiSuffixIndices k v i).Nonempty := by rw [hS_eq]; exact ⟨0, by simp⟩
      have h0_mem : 0 ∈ psiSuffixIndices k v i := hS_eq ▸ Finset.mem_singleton_self 0
      have hmax0 : (psiSuffixIndices k v i).max' hne = 0 :=
        le_antisymm
          (Finset.max'_le _ _ _ fun x hx => by
            have hx0 : x ∈ ({0} : Finset ℕ) := hS_eq ▸ hx
            rw [Finset.mem_singleton] at hx0; omega)
          (Finset.le_max' _ _ h0_mem)
      rw [psiVec_def', dite_eq_iff.mpr (Or.inl ⟨hne, rfl⟩), hmax0, Nat.sub_zero, hia, tau_cons]
      simp
    · have hS_eq : psiSuffixIndices k v i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Nat.eq_zero_or_pos x with rfl | hx_pos
        · obtain ⟨_, hsuf⟩ := mem_psiSuffixIndices_iff.mp hx
          rw [List.take_zero] at hsuf
          obtain ⟨q, hq⟩ := hsuf
          have hrev := congrArg List.reverse hq
          simp only [v, List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
          exact hia (List.cons.inj hrev).1
        · obtain ⟨m₀, hm₀, _⟩ := psiVec_tau_append_decode_mem hv₀_rs a i hx_pos hx
          exact h0 ⟨m₀, hm₀⟩
      have hne : ¬ (psiSuffixIndices k v i).Nonempty := by rw [hS_eq]; simp
      rw [psiVec_def', dite_eq_iff.mpr (Or.inr ⟨hne, rfl⟩), tau_cons]
      simp [hia]

private lemma psiVec_min_eq_diff :
    ∀ n : ℕ, ∀ {k : ℕ} {ω : ℕ → Fin k}, IsArnouxRauzySeq k ω →
      ∀ {u v : List (Fin k)} {i : Fin k}, u.length ≤ n →
        IsBispecialInSeq ω u → IsLongestProperBispecialPrefix ω u v → v ++ [i] <+: u →
        u.length - v.length = psiVec k v i
  | 0, k, ω, hω, u, v, i, hn, _, hlong, _ => by
      have := hlong.1
      omega
  | n + 1, k, ω, hω, u, v, i, hn, hu, hlong, hvi => by
      obtain ⟨hlt, hvpre, hvbi, hmax⟩ := hlong
      by_cases hv_nil : v = []
      · subst hv_nil
        rw [List.nil_append] at hvi
        obtain ⟨a, ha, _, _, _, _⟩ := exists_unique_bispecial_letter hω
        have h1 : u.length = 1 := by
          rcases u with _ | ⟨c, t⟩
          · simp only [List.length_nil] at hlt; omega
          · have hhead : (c :: t).head (List.cons_ne_nil c t) = a :=
              (bispecial_head_getLast_of_ne_nil hω ha (List.cons_ne_nil c t) hu).1
            simp only [List.head_cons] at hhead
            subst hhead
            by_contra hne1
            have h1lt : 1 < (c :: t).length := by simp only [List.length_cons] at *; omega
            exact hmax [c] (by simp) h1lt ⟨t, rfl⟩ ha
        rw [h1, List.length_nil, Nat.sub_zero, psiVec_nil]
      · obtain ⟨a, ν, ha, hν, hfac⟩ := desubstitute_arnouxRauzySeq hω
        have hune : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨hu_head, hu_last⟩ := bispecial_head_getLast_of_ne_nil hω ha hune hu
        obtain ⟨hv_head, hv_last⟩ := bispecial_head_getLast_of_ne_nil hω ha hv_nil hvbi
        have huτ : IsBispecialInSeq (tauInf a ν) u :=
          (isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac u).mp hu
        have hvτ : IsBispecialInSeq (tauInf a ν) v :=
          (isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac v).mp hvbi
        have hpairτ : ∀ m : ℕ, tauInf a ν m = a ∨ tauInf a ν (m + 1) = a := fun m =>
          by_cases (fun h : tauInf a ν m = a => Or.inl h)
            (fun h => Or.inr (tauInf_ne_a_adj a ν h).2.2)
        obtain ⟨u₀, hu₀_eq, hu₀_len, hu₀_bi⟩ :=
          decode_bispecial_tauInf hpairτ hune hu_head hu_last huτ
        obtain ⟨v₀, hv₀_eq, hv₀_len, hv₀_bi⟩ :=
          decode_bispecial_tauInf hpairτ hv_nil hv_head hv_last hvτ
        have hv₀_le_u₀ : v₀.length ≤ u₀.length := by
          have hc := hvpre.count_le a
          rw [hv₀_eq, hu₀_eq, count_tau_append_singleton, count_tau_append_singleton] at hc
          omega
        have hv₀_lt_u₀ : v₀.length < u₀.length := by
          refine lt_of_le_of_ne hv₀_le_u₀ ?_
          intro hlen_eq
          have hpre_tau : tau a v₀ ++ [a] <+: tau a u₀ ++ [a] := by rwa [← hv₀_eq, ← hu₀_eq]
          have heq₀ := eq_of_tau_append_prefix_eq_length a hpre_tau hlen_eq
          have heq : v = u := by rw [hv₀_eq, hu₀_eq, heq₀]
          rw [heq] at hlt
          omega
        have hv₀_pre : v₀ <+: u₀ := by
          refine (tau_append_prefix_tau_append_iff a v₀ u₀ hv₀_lt_u₀).mp ?_
          rwa [← hv₀_eq, ← hu₀_eq]
        have hlong₀ : IsLongestProperBispecialPrefix ν u₀ v₀ := by
          refine ⟨hv₀_lt_u₀, hv₀_pre, hv₀_bi, ?_⟩
          intro w₀ hvw₀ hwu₀ hw₀_pre hw₀_bi
          let w := tau a w₀ ++ [a]
          have hw_bi : IsBispecialInSeq ω w := by
            rw [isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac w]
            exact isBispecialInSeq_iff.mpr
              ⟨(isRightSpecial_tauInf_tau_append a ν w₀).mpr (isBispecialInSeq_iff.mp hw₀_bi).1,
                (isLeftSpecial_tauInf_tau_append a ν w₀).mpr (isBispecialInSeq_iff.mp hw₀_bi).2⟩
          have hw_pre : w <+: u := by
            rw [hu₀_eq]
            exact (tau_append_prefix_tau_append_iff a w₀ u₀ hwu₀).mpr hw₀_pre
          have hvw_len : v.length < w.length := by
            have hv₀_pre_w₀ : v₀ <+: w₀ := by
              have htake_u₀ : u₀.take w₀.length = w₀ := take_length_eq_of_isPrefix hw₀_pre
              have htake_v₀ : u₀.take v₀.length = v₀ := take_length_eq_of_isPrefix hv₀_pre
              rw [← htake_v₀, ← htake_u₀,
                show v₀.length = min v₀.length w₀.length from (min_eq_left (le_of_lt hvw₀)).symm,
                ← List.take_take]
              exact List.take_prefix v₀.length _
            obtain ⟨t, ht⟩ := hv₀_pre_w₀
            have ht_ne : t ≠ [] := by
              intro hnil
              rw [hnil, List.append_nil] at ht
              have := congrArg List.length ht
              omega
            have htau_pos : 0 < (tau a t).length :=
              lt_of_lt_of_le (List.length_pos_of_ne_nil ht_ne) (length_le_tau a t)
            dsimp only [w]
            rw [hv₀_eq, ← ht, tau_append]
            simp; omega
          have hwu_len : w.length < u.length := by
            obtain ⟨t, ht⟩ := hw₀_pre
            have ht_ne : t ≠ [] := by
              intro hnil
              rw [hnil, List.append_nil] at ht
              have := congrArg List.length ht
              omega
            have htau_pos : 0 < (tau a t).length :=
              lt_of_lt_of_le (List.length_pos_of_ne_nil ht_ne) (length_le_tau a t)
            dsimp only [w]
            rw [hu₀_eq, ← ht, tau_append]
            simp; omega
          exact hmax w hvw_len hwu_len hw_pre hw_bi
        obtain ⟨r₀, hr₀⟩ := hv₀_pre
        have hr₀_ne : r₀ ≠ [] := by
          intro hnil
          rw [hnil, List.append_nil] at hr₀
          have := congrArg List.length hr₀
          omega
        obtain ⟨i₀, r₀', rfl⟩ := List.exists_cons_of_ne_nil hr₀_ne
        have hvi₀ : v ++ [i₀] <+: u := by
          rw [hu₀_eq, ← hr₀, tau_append, show i₀ :: r₀' = [i₀] ++ r₀' from rfl, tau_append]
          by_cases hi₀a : i₀ = a
          · obtain ⟨tr, htr⟩ := tau_append_singleton_head a r₀'
            refine ⟨tr, ?_⟩
            rw [hv₀_eq, hi₀a, tau_singleton]
            simp only [↓reduceIte, List.append_assoc]
            simp [htr]
          · refine ⟨tau a r₀' ++ [a], ?_⟩
            rw [hv₀_eq, tau_singleton]
            simp only [hi₀a, ↓reduceIte, List.append_assoc, List.cons_append,
              List.nil_append]
        have hii₀ : i = i₀ := by
          obtain ⟨q₁, hq₁⟩ := hvi
          obtain ⟨q₂, hq₂⟩ := hvi₀
          have hq : v ++ [i] ++ q₁ = v ++ [i₀] ++ q₂ := hq₁.trans hq₂.symm
          have hvq₁ : (v ++ [i] ++ q₁)[v.length]'(by simp) = i := by simp
          have hvq₂ : (v ++ [i₀] ++ q₂)[v.length]'(by simp) = i₀ := by simp
          have hget : (v ++ [i] ++ q₁)[v.length]'(by simp) =
              (v ++ [i₀] ++ q₂)[v.length]'(by simp) := by
            simp_rw [hq]
          exact hvq₁.symm.trans (hget.trans hvq₂)
        subst hii₀
        have hv₀_i_pre : v₀ ++ [i] <+: u₀ :=
          ⟨r₀', by rw [← hr₀, List.append_assoc, List.singleton_append]⟩
        have hIH := psiVec_min_eq_diff n hν (by omega) hu₀_bi hlong₀ hv₀_i_pre
        have hstep₀ := psiVec_step_nonmin hν hu₀_bi hlong₀ hv₀_i_pre
        have hdiff_len : u.length - v.length = (tau a (i :: r₀')).length := by
          have hu_len : u.length = (tau a v₀ ++ [a]).length + (tau a (i :: r₀')).length := by
            rw [hu₀_eq, ← hr₀, tau_append]
            simp only [List.length_append, List.length_singleton]
            omega
          rw [hv₀_eq, hu_len]
          omega
        conv_rhs => rw [hv₀_eq, psiVec_tau_append hν hv₀_bi a i]
        rw [hdiff_len]
        have hu₀_pal : u₀.Palindrome := isPalindrome_of_isBispecial u₀.length hν le_rfl hu₀_bi
        have hv₀_pal : v₀.Palindrome := isPalindrome_of_isBispecial v₀.length hν le_rfl hv₀_bi
        have hv₀_suf : v₀ <:+ u₀ :=
          isSuffix_of_isPrefix_palindrome hu₀_pal hv₀_pal ⟨i :: r₀', hr₀⟩
        have hir₀_len : (i :: r₀').length = psiVec k v₀ i := by
          have h1 : (i :: r₀').length = u₀.length - v₀.length := by
            have := congrArg List.length hr₀
            simp only [List.length_append, List.length_cons] at this
            simp only [List.length_cons]
            omega
          rw [h1, hIH]
        split_ifs with h0
        · set m₀ := (psiSuffixIndices k v₀ i).max' h0
          have hir₀_eq : i :: r₀' = v₀.drop m₀ := by
            refine eq_of_isSuffix_of_length_eq (u := u₀) ?_ ?_ ?_
            · exact ⟨v₀, by rw [hr₀]⟩
            · exact (List.drop_suffix m₀ v₀).trans hv₀_suf
            · rw [hir₀_len, List.length_drop, psiVec_def', dite_eq_iff.mpr (Or.inl ⟨h0, rfl⟩)]
          rw [hir₀_eq]
        · have hir₀_eq : i :: r₀' = i :: v₀ := by
            refine eq_of_isSuffix_of_length_eq (u := u₀) ?_ hstep₀.1 ?_
            · exact ⟨v₀, by rw [hr₀]⟩
            · rw [hir₀_len, psiVec_def', dite_eq_iff.mpr (Or.inr ⟨h0, rfl⟩)]; simp
          rw [hir₀_eq]

theorem exists_unique_bispecial_extension {k : ℕ} (_hk : 2 ≤ k) :
    ∀ n : ℕ, ∀ {v : List (Fin k)}, v.length ≤ n →
      (∃ ω ∈ ArnouxRauzySeqs k, IsBispecialInSeq ω v) →
      ∀ i : Fin k,
        ∃! u : List (Fin k),
          v ++ [i] <+: u ∧
          ∃ ω ∈ ArnouxRauzySeqs k, IsBispecialInSeq ω u ∧ IsLongestProperBispecialPrefix ω u v := by
  intro n
  induction n with
  | zero =>
      intro v hvlen hv i
      have hv_nil : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hvlen)
      subst hv_nil
      obtain ⟨ω₀, hω₀, hv₀⟩ := hv
      obtain ⟨ω, hω, _, hrs⟩ := lemma3 0 hω₀ le_rfl hv₀ i
      rw [mem_arnouxRauzySeqs_iff] at hω
      obtain ⟨a, ha, hrs1, _, _, _⟩ := exists_unique_bispecial_letter hω
      have hi_mem : [i] ∈ rightSpecialFactorsOfLength ω 1 :=
        mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hrs⟩
      rw [hrs1, Set.mem_singleton_iff] at hi_mem
      have hi_bi : IsBispecialInSeq ω [i] := hi_mem ▸ ha
      refine ⟨[i], ⟨List.prefix_refl [i], ω, mem_arnouxRauzySeqs_iff.mpr hω, hi_bi, ?_⟩, ?_⟩
      · refine ⟨by simp, List.nil_prefix, isBispecialInSeq_nil hω, ?_⟩
        intro w hw1 hw2
        simp only [List.length_nil, List.length_singleton] at hw1 hw2
        omega
      · rintro u' ⟨hpre', ω', hω', hu'bi, hlong'⟩
        rw [mem_arnouxRauzySeqs_iff] at hω'
        have hlen := psiVec_min_eq_diff u'.length hω' le_rfl hu'bi hlong' hpre'
        rw [psiVec_nil, List.length_nil, Nat.sub_zero] at hlen
        obtain ⟨q, hq⟩ := hpre'
        have hq0 : q = [] := List.eq_nil_of_length_eq_zero
          (by have := congrArg List.length hq; simp at this; omega)
        simp [← hq, hq0]
  | succ n ih =>
      intro v hvlen hv i
      obtain ⟨ω₀, hω₀, hv₀⟩ := hv
      obtain ⟨ω, hω, hvbi, hiv_rs⟩ := lemma3 v.length hω₀ le_rfl hv₀ i
      rw [mem_arnouxRauzySeqs_iff] at hω
      have hex_m :
          ∃ m : ℕ, v.length < m ∧ ∃ u : List (Fin k), u.length = m ∧ IsBispecialInSeq ω u := by
        obtain ⟨u, hlt, hubi⟩ := exists_bispecial_strictly_longer v.length hω le_rfl hvbi
        exact ⟨u.length, hlt, u, rfl, hubi⟩
      classical
      let m := Nat.find hex_m
      have hm_spec := Nat.find_spec hex_m
      obtain ⟨u, hu_len, hubi⟩ := hm_spec.2
      have hv_lt_u : v.length < u.length := by rw [hu_len]; exact hm_spec.1
      have hv_pre_u : v <+: u :=
        leftSpecial_prefix_of_le hω (le_of_lt hv_lt_u)
          (isBispecialInSeq_iff.mp hvbi).2 (isBispecialInSeq_iff.mp hubi).2
      have hmax : ∀ w : List (Fin k), v.length < w.length → w.length < u.length → w <+: u →
          ¬ IsBispecialInSeq ω w := by
        intro w hvw hwu _ hwbi
        have hmin := Nat.find_min hex_m (by rw [← hu_len]; exact hwu)
        exact hmin ⟨hvw, w, rfl, hwbi⟩
      have hlong : IsLongestProperBispecialPrefix ω u v := ⟨hv_lt_u, hv_pre_u, hvbi, hmax⟩
      have hiv_suf : i :: v <:+ u :=
        rightSpecial_suffix_of_le hω (by simp; omega) hiv_rs (isBispecialInSeq_iff.mp hubi).1
      have hu_pal : u.Palindrome := isPalindrome_of_isBispecial u.length hω le_rfl hubi
      have hv_pal : v.Palindrome := isPalindrome_of_isBispecial v.length hω le_rfl hvbi
      have hvi_pre : v ++ [i] <+: u := prefix_cons_of_cons_isSuffix_palindrome hu_pal hv_pal hiv_suf
      refine ⟨u, ⟨hvi_pre, ω, mem_arnouxRauzySeqs_iff.mpr hω, hubi, hlong⟩, ?_⟩
      rintro u' ⟨hvi_pre', ω', hω', hu'bi, hlong'⟩
      rw [mem_arnouxRauzySeqs_iff] at hω'
      by_cases hv_nil : v = []
      · subst hv_nil
        have hl1 := psiVec_min_eq_diff u.length hω le_rfl hubi hlong hvi_pre
        have hl2 := psiVec_min_eq_diff u'.length hω' le_rfl hu'bi hlong' hvi_pre'
        rw [psiVec_nil, List.length_nil, Nat.sub_zero] at hl1 hl2
        obtain ⟨q₁, hq₁⟩ := hvi_pre
        obtain ⟨q₂, hq₂⟩ := hvi_pre'
        have hq₁0 : q₁ = [] := List.eq_nil_of_length_eq_zero
          (by have := congrArg List.length hq₁; simp at this; omega)
        have hq₂0 : q₂ = [] := List.eq_nil_of_length_eq_zero
          (by have := congrArg List.length hq₂; simp at this; omega)
        simp [← hq₁, ← hq₂, hq₁0, hq₂0]
      · obtain ⟨a, ν, ha, hν, hfac⟩ := desubstitute_arnouxRauzySeq hω
        obtain ⟨a', ν', ha', hν', hfac'⟩ := desubstitute_arnouxRauzySeq hω'
        have ha_eq : a = a' := by
          have h1 := (bispecial_head_getLast_of_ne_nil hω ha hv_nil hvbi).1
          have h2 := (bispecial_head_getLast_of_ne_nil hω' ha' hv_nil hlong'.2.2.1).1
          exact h1.symm.trans h2
        subst ha_eq
        have hune : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hu'ne : u' ≠ [] := List.ne_nil_of_length_pos (by have := hlong'.1; omega)
        obtain ⟨hu_head, hu_last⟩ := bispecial_head_getLast_of_ne_nil hω ha hune hubi
        obtain ⟨hv_head, hv_last⟩ := bispecial_head_getLast_of_ne_nil hω ha hv_nil hvbi
        obtain ⟨hu'_head, hu'_last⟩ := bispecial_head_getLast_of_ne_nil hω' ha' hu'ne hu'bi
        have hpairτ : ∀ m : ℕ, tauInf a ν m = a ∨ tauInf a ν (m + 1) = a := fun m =>
          by_cases (fun h : tauInf a ν m = a => Or.inl h)
            (fun h => Or.inr (tauInf_ne_a_adj a ν h).2.2)
        have hpairτ' : ∀ m : ℕ, tauInf a ν' m = a ∨ tauInf a ν' (m + 1) = a := fun m =>
          by_cases (fun h : tauInf a ν' m = a => Or.inl h)
            (fun h => Or.inr (tauInf_ne_a_adj a ν' h).2.2)
        obtain ⟨u₀, hu₀_eq, _, hu₀_bi⟩ := decode_bispecial_tauInf hpairτ hune hu_head hu_last
          ((isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac u).mp hubi)
        obtain ⟨v₀, hv₀_eq, hv₀_len, hv₀_bi⟩ :=
          decode_bispecial_tauInf hpairτ hv_nil hv_head hv_last
            ((isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac v).mp hvbi)
        obtain ⟨u'₀, hu'₀_eq, _, hu'₀_bi⟩ := decode_bispecial_tauInf hpairτ' hu'ne hu'_head hu'_last
          ((isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac' u').mp hu'bi)
        obtain ⟨v'₀, hv'₀_eq, _, hv'₀_bi⟩ := decode_bispecial_tauInf hpairτ' hv_nil hv_head hv_last
          ((isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac' v).mp hlong'.2.2.1)
        have hv₀_eq' : v₀ = v'₀ := tau_append_singleton_inj (hv₀_eq.symm.trans hv'₀_eq)
        subst hv₀_eq'
        have lift_cond : ∀ (ω₁ ν₁ : ℕ → Fin k), IsArnouxRauzySeq k ω₁ → IsArnouxRauzySeq k ν₁ →
            oneSidedWordFactors ω₁ = oneSidedWordFactors (tauInf a ν₁) →
            ∀ u₁ u₁₀ : List (Fin k),
              IsBispecialInSeq ω₁ u₁ → IsLongestProperBispecialPrefix ω₁ u₁ v →
              v ++ [i] <+: u₁ → u₁ = tau a u₁₀ ++ [a] → IsBispecialInSeq ν₁ u₁₀ →
              IsBispecialInSeq ν₁ v₀ →
              v₀ ++ [i] <+: u₁₀ ∧ IsLongestProperBispecialPrefix ν₁ u₁₀ v₀ := by
          intro ω₁ ν₁ _ _ hfac₁ u₁ u₁₀ _ hlong₁ hvi₁ hu₁_eq _ hv₀₁_bi
          have hv₀_lt : v₀.length < u₁₀.length := by
            have hc := hlong₁.2.1.count_le a
            rw [hv₀_eq, hu₁_eq, count_tau_append_singleton, count_tau_append_singleton] at hc
            refine lt_of_le_of_ne (by omega) ?_
            intro heq
            have hpre_tau : tau a v₀ ++ [a] <+: tau a u₁₀ ++ [a] := by
              rw [← hv₀_eq, ← hu₁_eq]; exact hlong₁.2.1
            have h1 := eq_of_tau_append_prefix_eq_length a hpre_tau heq
            have h2 : v = u₁ := by rw [hv₀_eq, hu₁_eq, h1]
            have := hlong₁.1; rw [h2] at this; omega
          have hv₀_pre : v₀ <+: u₁₀ := by
            refine (tau_append_prefix_tau_append_iff a v₀ u₁₀ hv₀_lt).mp ?_
            rw [← hv₀_eq, ← hu₁_eq]; exact hlong₁.2.1
          have hlong₁₀ : IsLongestProperBispecialPrefix ν₁ u₁₀ v₀ := by
            refine ⟨hv₀_lt, hv₀_pre, hv₀₁_bi, ?_⟩
            intro w₀ hvw₀ hwu₀ hw₀_pre hw₀_bi
            let w := tau a w₀ ++ [a]
            have hw_bi : IsBispecialInSeq ω₁ w := by
              rw [isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac₁ w]
              exact isBispecialInSeq_iff.mpr
                ⟨(isRightSpecial_tauInf_tau_append a ν₁ w₀).mpr (isBispecialInSeq_iff.mp hw₀_bi).1,
                  (isLeftSpecial_tauInf_tau_append a ν₁ w₀).mpr (isBispecialInSeq_iff.mp hw₀_bi).2⟩
            have hw_pre : w <+: u₁ := by
              rw [hu₁_eq]
              exact (tau_append_prefix_tau_append_iff a w₀ u₁₀ hwu₀).mpr hw₀_pre
            have hvw_len : v.length < w.length := by
              have hpre_vw : v₀ <+: w₀ := by
                have htu := take_length_eq_of_isPrefix hw₀_pre
                have htv := take_length_eq_of_isPrefix hv₀_pre
                rw [← htv, ← htu,
                  show v₀.length = min v₀.length w₀.length from (min_eq_left (le_of_lt hvw₀)).symm,
                  ← List.take_take]
                exact List.take_prefix v₀.length _
              obtain ⟨t, ht⟩ := hpre_vw
              have ht_ne : t ≠ [] := fun h => by
                rw [h, List.append_nil] at ht; have := congrArg List.length ht; omega
              have htau_pos : 0 < (tau a t).length :=
                lt_of_lt_of_le (List.length_pos_of_ne_nil ht_ne) (length_le_tau a t)
              dsimp only [w]
              rw [hv₀_eq, ← ht, tau_append]; simp; omega
            have hwu_len : w.length < u₁.length := by
              obtain ⟨t, ht⟩ := hw₀_pre
              have ht_ne : t ≠ [] := fun h => by
                rw [h, List.append_nil] at ht; have := congrArg List.length ht; omega
              have htau_pos : 0 < (tau a t).length :=
                lt_of_lt_of_le (List.length_pos_of_ne_nil ht_ne) (length_le_tau a t)
              dsimp only [w]
              rw [hu₁_eq, ← ht, tau_append]; simp; omega
            exact hlong₁.2.2.2 w hvw_len hwu_len hw_pre hw_bi
          obtain ⟨r₀, hr₀⟩ := hv₀_pre
          have hr₀_ne : r₀ ≠ [] := fun h => by
            rw [h, List.append_nil] at hr₀; have := congrArg List.length hr₀; omega
          obtain ⟨i₀, r₀', rfl⟩ := List.exists_cons_of_ne_nil hr₀_ne
          have hvi₀ : v ++ [i₀] <+: u₁ := by
            rw [hu₁_eq, ← hr₀, tau_append, show i₀ :: r₀' = [i₀] ++ r₀' from rfl, tau_append]
            by_cases hi₀a : i₀ = a
            · obtain ⟨tr, htr⟩ := tau_append_singleton_head a r₀'
              refine ⟨tr, ?_⟩
              rw [hv₀_eq, hi₀a, tau_singleton]
              simp only [↓reduceIte, List.append_assoc]
              simp [htr]
            · refine ⟨tau a r₀' ++ [a], ?_⟩
              rw [hv₀_eq, tau_singleton]
              simp only [hi₀a, ↓reduceIte, List.append_assoc, List.cons_append,
                List.nil_append]
          have hii₀ : i = i₀ := by
            obtain ⟨q₁, hq₁⟩ := hvi₁
            obtain ⟨q₂, hq₂⟩ := hvi₀
            have hq : v ++ [i] ++ q₁ = v ++ [i₀] ++ q₂ := hq₁.trans hq₂.symm
            have hvq₁ : (v ++ [i] ++ q₁)[v.length]'(by simp) = i := by simp
            have hvq₂ : (v ++ [i₀] ++ q₂)[v.length]'(by simp) = i₀ := by simp
            have hget : (v ++ [i] ++ q₁)[v.length]'(by simp) =
                (v ++ [i₀] ++ q₂)[v.length]'(by simp) := by simp_rw [hq]
            exact hvq₁.symm.trans (hget.trans hvq₂)
          subst hii₀
          exact ⟨⟨r₀', by rw [← hr₀, List.append_assoc, List.singleton_append]⟩, hlong₁₀⟩
        obtain ⟨hvi₀, hlong₀⟩ :=
          lift_cond ω ν hω hν hfac u u₀ hubi hlong hvi_pre hu₀_eq hu₀_bi hv₀_bi
        obtain ⟨hv'i₀, hlong'₀⟩ :=
          lift_cond ω' ν' hω' hν' hfac' u' u'₀ hu'bi hlong' hvi_pre' hu'₀_eq hu'₀_bi hv'₀_bi
        have huniq₀ := ih (v := v₀) (by omega) ⟨ν, mem_arnouxRauzySeqs_iff.mpr hν, hv₀_bi⟩ i
        have hu₀_eq_u'₀ : u'₀ = u₀ := by
          obtain ⟨w₀, _, hw₀_uniq⟩ := huniq₀
          have h1 := hw₀_uniq u₀ ⟨hvi₀, ν, mem_arnouxRauzySeqs_iff.mpr hν, hu₀_bi, hlong₀⟩
          have h2 := hw₀_uniq u'₀ ⟨hv'i₀, ν', mem_arnouxRauzySeqs_iff.mpr hν', hu'₀_bi, hlong'₀⟩
          exact h2.trans h1.symm
        rw [hu'₀_eq, hu₀_eq, hu₀_eq_u'₀]

end DesubstitutionPsi

/-! ### 3. Theorem 1: Bijection Between `B(n)` and `P((k - 1)n + k)` -/

section Theorem1Section

private lemma psiVec_bijOn {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, Set.BijOn (psiVec k) (BispecialARWordsOfLength k n)
      (primitiveVectorsOfNorm k ((k - 1) * n + k)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hB0 : BispecialARWordsOfLength k 0 = {[]} := bispecialARWordsOfLength_zero hk
      have hP0 : primitiveVectorsOfNorm k ((k - 1) * 0 + k) = {fun _ => 1} := by
        ext z
        simpa using primitiveVectorsOfNorm_zero hk z
      rw [hB0, hP0]
      refine ⟨fun _ h => ?_, ?_, ?_⟩
      · simp only [Set.mem_singleton_iff] at h ⊢
        subst h
        ext i
        exact psiVec_nil k i
      · intro x hx y hy _
        simp only [Set.mem_singleton_iff] at hx hy
        exact hx.trans hy.symm
      · intro z hz
        simp only [Set.mem_singleton_iff] at hz
        refine ⟨[], rfl, ?_⟩
        ext i
        rw [hz, psiVec_nil]
    · have hstep : ∀ {ω : ℕ → Fin k} {u v : List (Fin k)} {i : Fin k},
          IsArnouxRauzySeq k ω → u.length = n → IsBispecialInSeq ω u →
          IsLongestProperBispecialPrefix ω u v → v ++ [i] <+: u →
          (∀ j : Fin k, j ≠ i → psiVec k u i < psiVec k u j) ∧
            arMinIdx (by omega) (psiVec k u) = i ∧
            arStep (psiVec k u) = psiVec k v ∧
            psiVec k u i = n - v.length := by
        intro ω u v i hω hul hu hlong hvi
        obtain ⟨_, hpi, hpj⟩ := psiVec_step_nonmin hω hu hlong hvi
        have hlt_j : ∀ j : Fin k, j ≠ i → psiVec k u i < psiVec k u j := by
          intro j hji
          rw [hpi, hpj j hji]
          have hpos := psiVec_pos v j
          omega
        have harg : arMinIdx (by omega) (psiVec k u) = i := by
          by_contra hne
          have hle1 : psiVec k u (arMinIdx (by omega) (psiVec k u)) ≤ psiVec k u i :=
            arMinIdx_le (by omega) (psiVec k u) i
          have hlt1 : psiVec k u i < psiVec k u (arMinIdx (by omega) (psiVec k u)) :=
            hlt_j _ hne
          omega
        have har : arStep (psiVec k u) = psiVec k v := by
          ext j
          rw [arStep_of_pos (by omega), harg]
          dsimp only
          split_ifs with hj
          · subst hj
            rw [hpi, psiVec_min_eq_diff u.length hω le_rfl hu hlong hvi]
          · rw [hpj j hj, hpi]
            omega
        exact ⟨hlt_j, harg, har, by rw [hpi, hul]⟩
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        obtain ⟨hul, ω, hω, hubi⟩ := mem_bispecialARWordsOfLength_iff.mp hu
        rw [mem_arnouxRauzySeqs_iff] at hω
        have hune : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨v, i, hlong, hvi, _⟩ := exists_longestProperBispecialPrefix hω hune hubi
        obtain ⟨_, harg, har, hpi⟩ := hstep hω hul hubi hlong hvi
        have hv_mem : v ∈ BispecialARWordsOfLength k v.length :=
          mem_bispecialARWordsOfLength_iff.mpr ⟨rfl, ω, mem_arnouxRauzySeqs_iff.mpr hω, hlong.2.2.1⟩
        have hv_lt_n : v.length < n := by rw [← hul]; exact hlong.1
        have hv_prim := (ih v.length hv_lt_n).mapsTo hv_mem
        rw [mem_primitiveVectorsOfNorm_iff] at hv_prim ⊢
        rw [← har] at hv_prim
        refine ⟨?_, ?_⟩
        · rw [← ggcd_arStep hk]
          exact hv_prim.1
        · have hnorm_sub := vecNorm_arStep_eq_sub (by omega : 0 < k) (psiVec k u)
          rw [harg, hpi, hv_prim.2] at hnorm_sub
          rw [← hnorm_sub]
          calc
            (k - 1) * v.length + k + (k - 1) * (n - v.length) =
                (k - 1) * (v.length + (n - v.length)) + k := by ring
            _ = (k - 1) * n + k := by rw [Nat.add_sub_of_le (le_of_lt hv_lt_n)]
      · intro u₁ hu₁ u₂ hu₂ hpsi
        obtain ⟨hu₁l, ω₁, hω₁, hu₁bi⟩ := mem_bispecialARWordsOfLength_iff.mp hu₁
        obtain ⟨hu₂l, ω₂, hω₂, hu₂bi⟩ := mem_bispecialARWordsOfLength_iff.mp hu₂
        rw [mem_arnouxRauzySeqs_iff] at hω₁ hω₂
        have hu₁ne : u₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hu₂ne : u₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨v₁, i₁, hlong₁, hvi₁, _⟩ := exists_longestProperBispecialPrefix hω₁ hu₁ne hu₁bi
        obtain ⟨v₂, i₂, hlong₂, hvi₂, _⟩ := exists_longestProperBispecialPrefix hω₂ hu₂ne hu₂bi
        obtain ⟨_, harg₁, har₁, hpi₁⟩ := hstep hω₁ hu₁l hu₁bi hlong₁ hvi₁
        obtain ⟨_, harg₂, har₂, hpi₂⟩ := hstep hω₂ hu₂l hu₂bi hlong₂ hvi₂
        have hi_eq : i₁ = i₂ := by rw [← harg₁, ← harg₂, hpsi]
        subst hi_eq
        have hv_psi : psiVec k v₁ = psiVec k v₂ := by rw [← har₁, ← har₂, hpsi]
        have hv₁_lt : v₁.length < n := by rw [← hu₁l]; exact hlong₁.1
        have hv₂_lt : v₂.length < n := by rw [← hu₂l]; exact hlong₂.1
        have hv_len : v₁.length = v₂.length := by
          have := hpi₁.symm.trans (by rw [hpsi, hpi₂] : psiVec k u₁ i₁ = n - v₂.length)
          omega
        have hv₁_mem : v₁ ∈ BispecialARWordsOfLength k v₁.length :=
          mem_bispecialARWordsOfLength_iff.mpr
            ⟨rfl, ω₁, mem_arnouxRauzySeqs_iff.mpr hω₁, hlong₁.2.2.1⟩
        have hv₂_mem : v₂ ∈ BispecialARWordsOfLength k v₁.length :=
          mem_bispecialARWordsOfLength_iff.mpr
            ⟨hv_len.symm, ω₂, mem_arnouxRauzySeqs_iff.mpr hω₂, hlong₂.2.2.1⟩
        have hv_eq : v₁ = v₂ := (ih v₁.length hv₁_lt).injOn hv₁_mem hv₂_mem hv_psi
        subst hv_eq
        obtain ⟨w, _, hw_uniq⟩ := exists_unique_bispecial_extension hk v₁.length le_rfl
          ⟨ω₁, mem_arnouxRauzySeqs_iff.mpr hω₁, hlong₁.2.2.1⟩ i₁
        have h1 := hw_uniq u₁ ⟨hvi₁, ω₁, mem_arnouxRauzySeqs_iff.mpr hω₁, hu₁bi, hlong₁⟩
        have h2 := hw_uniq u₂ ⟨hvi₂, ω₂, mem_arnouxRauzySeqs_iff.mpr hω₂, hu₂bi, hlong₂⟩
        exact h1.trans h2.symm
      · intro z hz
        let i := arMinIdx (by omega : 0 < k) z
        obtain ⟨hz_min, hzi_ge, hzi_le, har_mem⟩ :=
          unique_argmin_of_primitiveVectorsOfNorm hk hn_pos hz
        have hzi_le' : z i ≤ n := hzi_le
        obtain ⟨v, hv_mem, hv_psi⟩ := (ih (n - z i) (Nat.sub_lt hn_pos hzi_ge)).surjOn har_mem
        obtain ⟨hv_len, ω₀, hω₀, hv₀_bi⟩ := mem_bispecialARWordsOfLength_iff.mp hv_mem
        have hv_len' : v.length = n - z i := hv_len
        obtain ⟨u, ⟨hvi, ω, hω, hubi, hlong⟩, _⟩ :=
          exists_unique_bispecial_extension hk v.length le_rfl ⟨ω₀, hω₀, hv₀_bi⟩ i
        rw [mem_arnouxRauzySeqs_iff] at hω
        have hdiff := psiVec_min_eq_diff u.length hω le_rfl hubi hlong hvi
        have hu_len : u.length = n := by
          have hvi_val : psiVec k v i = z i := by
            rw [hv_psi, arStep_of_pos (by omega)]
            dsimp only
            simp [i]
          have hv_lt_u : v.length < u.length := hlong.1
          omega
        obtain ⟨hpsi_min, _, har_u, _⟩ := hstep hω hu_len hubi hlong hvi
        have hpsi_eq : psiVec k u = z :=
          eq_of_arStep_eq_of_unique_argmin (by omega) hpsi_min hz_min (har_u.trans hv_psi)
        exact ⟨u, mem_bispecialARWordsOfLength_iff.mpr
          ⟨hu_len, ω, mem_arnouxRauzySeqs_iff.mpr hω, hubi⟩, hpsi_eq⟩

/-- **Theorem 1** (`main.tex:166`): For every `k ≥ 2` and `n : ℕ`, the number `b(n)` of bispecial
Arnoux–Rauzy words of length `n` equals `|P((k - 1) n + k)|`. -/
theorem theorem1 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    bispecialARCount k n = (primitiveVectorsOfNorm k ((k - 1) * n + k)).ncard := by
  rw [bispecialARCount_def]
  exact Set.ncard_congr (fun u _ => psiVec k u)
    (fun _ hu => (psiVec_bijOn hk n).mapsTo hu)
    (fun _ _ hx hy h => (psiVec_bijOn hk n).injOn hx hy h)
    (fun _ hy => by simpa using (psiVec_bijOn hk n).surjOn hy)

end Theorem1Section

/-! ### 4. Sturmian Specialization (`k = 2`) and Corollaries 4, 5, 6 -/

section Corollaries456

/-- The set of Sturmian sequences on the binary alphabet `Fin 2`. -/
@[nolint defsWithUnderscore]
def SturmianSeqs : Set (ℕ → Fin 2) :=
  {ω | IsSturmianOneSided ω}

@[simp]
theorem mem_sturmianSeqs_iff {ω : ℕ → Fin 2} : ω ∈ SturmianSeqs ↔ IsSturmianOneSided ω := by
  unfold SturmianSeqs; rfl

/-- The set of Sturmian words on `Fin 2` (`main.tex:32`). -/
@[nolint defsWithUnderscore]
def SturmianWords : Set (List (Fin 2)) :=
  {u | ∃ ω ∈ SturmianSeqs, u ∈ oneSidedWordFactors ω}

@[simp]
theorem mem_sturmianWords_iff {u : List (Fin 2)} :
    u ∈ SturmianWords ↔ ∃ ω ∈ SturmianSeqs, u ∈ oneSidedWordFactors ω := by
  unfold SturmianWords; rfl

/-- The set of Sturmian words of length `n` (`main.tex:32`). -/
@[nolint defsWithUnderscore]
def SturmianWordsOfLength (n : ℕ) : Set (List (Fin 2)) :=
  {u ∈ SturmianWords | u.length = n}

theorem mem_sturmianWordsOfLength_iff {n : ℕ} {u : List (Fin 2)} :
    u ∈ SturmianWordsOfLength n ↔ u ∈ SturmianWords ∧ u.length = n := by
  unfold SturmianWordsOfLength; rfl

/-- The number `St_n` of Sturmian words of length `n` (`main.tex:32`). -/
@[nolint defsWithUnderscore]
noncomputable def sturmianWordsCount (n : ℕ) : ℕ :=
  (SturmianWordsOfLength n).ncard

theorem sturmianWordsCount_def (n : ℕ) :
    sturmianWordsCount n = (SturmianWordsOfLength n).ncard := by
  unfold sturmianWordsCount; rfl

/-- The set of bispecial Sturmian words of length `n`. -/
@[nolint defsWithUnderscore]
def BispecialSturmianWordsOfLength (n : ℕ) : Set (List (Fin 2)) :=
  {u : List (Fin 2) | u.length = n ∧ ∃ ω ∈ SturmianSeqs, IsBispecialInSeq ω u}

theorem mem_bispecialSturmianWordsOfLength_iff {n : ℕ} {u : List (Fin 2)} :
    u ∈ BispecialSturmianWordsOfLength n ↔
      u.length = n ∧ ∃ ω ∈ SturmianSeqs, IsBispecialInSeq ω u := by
  unfold BispecialSturmianWordsOfLength; rfl

/-- The number of bispecial Sturmian words of length `n` (`main.tex:182`). -/
@[nolint defsWithUnderscore]
noncomputable def bispecialSturmianCount (n : ℕ) : ℕ :=
  (BispecialSturmianWordsOfLength n).ncard

theorem bispecialSturmianCount_def (n : ℕ) :
    bispecialSturmianCount n = (BispecialSturmianWordsOfLength n).ncard := by
  unfold bispecialSturmianCount; rfl

private lemma leftSpecialCount_of_isSturmianOneSided {ω : ℕ → Fin 2}
    (hω : IsSturmianOneSided ω) (m : ℕ) : leftSpecialCount ω m = 1 := by
  classical
  have hrec := hω.isRecurrentOneSided
  have hcomp := isSturmianOneSided_iff.mp hω
  have hL0 := oneSidedLanguageOfLength_finite ω m
  have hsplit : ∀ v : List (Fin 2), v ∈ oneSidedLanguageOfLength ω (m + 1) ↔
      ∃ u ∈ oneSidedLanguageOfLength ω m, ∃ a ∈ leftExtensions ω u, a :: u = v := by
    intro v
    rw [mem_oneSidedLanguageOfLength_iff]
    constructor
    · rintro ⟨i, rfl⟩
      have hsp : infSlice ω i (m + 1) = ω i :: infSlice ω (i + 1) m := by
        have h1 : infSlice ω i (1 + m) = infSlice ω i 1 ++ infSlice ω (i + 1) m :=
          infSlice_add ω i 1 m
        rw [Nat.add_comm 1 m] at h1
        simpa using h1
      refine ⟨infSlice ω (i + 1) m, ⟨i + 1, rfl⟩, ω i, ?_, hsp.symm⟩
      rw [mem_leftExtensions_iff, mem_oneSidedWordFactors_iff, ← hsp]
      exact ⟨i, by simp⟩
    · rintro ⟨u, ⟨i, rfl⟩, a, ha, rfl⟩
      rw [mem_leftExtensions_iff, mem_oneSidedWordFactors_iff] at ha
      obtain ⟨j, hj⟩ := ha
      rw [List.length_cons, length_infSlice] at hj
      exact ⟨j, hj⟩
  have hne : ∀ u ∈ oneSidedLanguageOfLength ω m, 1 ≤ (leftExtensions ω u).ncard := by
    intro u ⟨i, hi⟩
    have hu_fac : u ∈ oneSidedWordFactors ω := ⟨i, by rw [← hi, length_infSlice]⟩
    obtain ⟨j, hjge, hj⟩ := hrec u hu_fac 1
    refine (Set.ncard_pos (leftExtensions_finite ω u)).2 ⟨ω (j - 1), ?_⟩
    rw [mem_leftExtensions_iff, mem_oneSidedWordFactors_iff]
    refine ⟨j - 1, ?_⟩
    have hsp : infSlice ω (j - 1) (u.length + 1) =
        infSlice ω (j - 1) 1 ++ infSlice ω j u.length := by
      have := infSlice_add ω (j - 1) 1 u.length
      rw [Nat.add_comm 1 u.length, Nat.sub_add_cancel hjge] at this
      exact this
    rw [List.length_cons, hsp, infSlice_one, hj]
    rfl
  have hle2 : ∀ u : List (Fin 2), (leftExtensions ω u).ncard ≤ 2 := by
    intro u
    calc
      (leftExtensions ω u).ncard ≤ (Set.univ : Set (Fin 2)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = 2 := by rw [Set.ncard_univ, Nat.card_fin]
  have hL1_eq : oneSidedLanguageOfLength ω (m + 1) =
      ↑((hL0.toFinset).biUnion
        (fun u => ((leftExtensions_finite ω u).toFinset).image (fun a => a :: u))) := by
    ext v
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
      Finset.coe_image, Set.mem_image]
    constructor
    · intro hv
      obtain ⟨u, hu, a, ha, rfl⟩ := (hsplit v).1 hv
      exact ⟨u, hu, a, ha, rfl⟩
    · rintro ⟨u, hu, a, ha, rfl⟩
      exact (hsplit _).2 ⟨u, hu, a, ha, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑hL0.toFinset : Set (List (Fin 2)))
      (fun u => ((leftExtensions_finite ω u).toFinset).image (fun a => a :: u)) := by
    intro u₁ _ u₂ _ hne_u
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hv₁ hv₂
    obtain ⟨_, _, rfl⟩ := hv₁
    obtain ⟨_, _, h2⟩ := hv₂
    exact hne_u (List.cons.inj h2).2.symm
  have hcard_L1 : oneSidedComplexity ω (m + 1) =
      ∑ u ∈ hL0.toFinset, (leftExtensions ω u).ncard := by
    rw [oneSidedComplexity, hL1_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1),
      Set.ncard_eq_toFinset_card (leftExtensions ω u) (leftExtensions_finite ω u)]
  have hsum_split : ∑ u ∈ hL0.toFinset, (leftExtensions ω u).ncard =
      oneSidedComplexity ω m + ∑ u ∈ hL0.toFinset, ((leftExtensions ω u).ncard - 1) := by
    have h1 : ∀ u ∈ hL0.toFinset,
        (leftExtensions ω u).ncard = 1 + ((leftExtensions ω u).ncard - 1) :=
      fun u hu => by have := hne u (hL0.mem_toFinset.1 hu); omega
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      oneSidedComplexity, Set.ncard_eq_toFinset_card (oneSidedLanguageOfLength ω m) hL0]
  have hsum_ls : ∑ u ∈ hL0.toFinset, ((leftExtensions ω u).ncard - 1) = leftSpecialCount ω m := by
    have hind : ∀ u ∈ hL0.toFinset,
        ((leftExtensions ω u).ncard - 1) = if IsLeftSpecial ω u then 1 else 0 := by
      intro u _
      by_cases hls : IsLeftSpecial ω u
      · simp only [hls, ↓reduceIte]
        rw [isLeftSpecial_iff_two_le_ncard] at hls
        have := hle2 u
        omega
      · simp only [hls, ↓reduceIte]
        rw [isLeftSpecial_iff_two_le_ncard] at hls
        omega
    rw [Finset.sum_congr rfl hind, Finset.sum_boole, Nat.cast_id]
    rw [leftSpecialCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [Set.Finite.mem_toFinset]
  rw [hsum_split, hsum_ls, hcomp m, hcomp (m + 1)] at hcard_L1
  omega

/-- For `k = 2`, Sturmian sequences coincide with Arnoux–Rauzy sequences (`main.tex:52`). -/
theorem isSturmianOneSided_iff_isArnouxRauzySeq (ω : ℕ → Fin 2) :
    IsSturmianOneSided ω ↔ IsArnouxRauzySeq 2 ω := by
  constructor
  · intro hω
    rw [isArnouxRauzySeq_iff]
    refine ⟨le_rfl, hω.isRecurrentOneSided, ?_, ?_, leftSpecialCount_of_isSturmianOneSided hω⟩
    · intro m
      rw [isSturmianOneSided_iff.mp hω m]
      omega
    · intro m
      have hsucc := oneSidedComplexity_succ_eq_add_rightSpecialCount_of_card_eq_two
        ω m (Fintype.card_fin 2)
      have hm := isSturmianOneSided_iff.mp hω m
      have hm1 := isSturmianOneSided_iff.mp hω (m + 1)
      omega
  · intro hω
    rw [isSturmianOneSided_iff]
    intro m
    have hm := (isArnouxRauzySeq_iff.mp hω).2.2.1 m
    omega

theorem sturmianSeqs_eq_arnouxRauzySeqs : SturmianSeqs = ArnouxRauzySeqs 2 := by
  ext ω
  rw [mem_sturmianSeqs_iff, mem_arnouxRauzySeqs_iff]
  exact isSturmianOneSided_iff_isArnouxRauzySeq ω

theorem sturmianWords_eq_arnouxRauzyWords : SturmianWords = ArnouxRauzyWords 2 := by
  ext u
  simp only [mem_sturmianWords_iff, mem_arnouxRauzyWords_iff, sturmianSeqs_eq_arnouxRauzySeqs]

theorem sturmianWordsOfLength_eq_arnouxRauzyWordsOfLength (n : ℕ) :
    SturmianWordsOfLength n = ArnouxRauzyWordsOfLength 2 n := by
  ext u
  simp only [mem_sturmianWordsOfLength_iff, mem_arnouxRauzyWordsOfLength_iff,
    sturmianWords_eq_arnouxRauzyWords]

theorem bispecialSturmianWordsOfLength_eq_bispecialARWordsOfLength (n : ℕ) :
    BispecialSturmianWordsOfLength n = BispecialARWordsOfLength 2 n := by
  ext u
  simp only [mem_bispecialSturmianWordsOfLength_iff, mem_bispecialARWordsOfLength_iff,
    sturmianSeqs_eq_arnouxRauzySeqs]

/-- **Corollary 5** (`main.tex:182`): The number of bispecial Sturmian words of length `n` equals
`Nat.totient (n + 2)`. -/
theorem corollary5 (n : ℕ) : bispecialSturmianCount n = Nat.totient (n + 2) := by
  rw [bispecialSturmianCount_def, bispecialSturmianWordsOfLength_eq_bispecialARWordsOfLength,
    ← bispecialARCount_def, theorem1 (by omega : 2 ≤ 2) n]
  simp only [show 2 - 1 = 1 from rfl, one_mul]
  exact ncard_primitiveVectorsOfNorm_fin2 n

/-- **Corollary 4** (`main.tex:129-133`): The number `St_n` of Sturmian words of length `n` equals
`1 + ∑_{i=1}^n (n - i + 1) φ(i)`. -/
theorem corollary4 (n : ℕ) :
    sturmianWordsCount n = 1 + ∑ i ∈ Finset.Icc 1 n, (n - i + 1) * Nat.totient i := by
  rw [sturmianWordsCount_def, sturmianWordsOfLength_eq_arnouxRauzyWordsOfLength]
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn_gt1
  · have hn0' : n = 0 := by omega
    subst hn0'
    rw [ncard_arnouxRauzyWordsOfLength_zero (by omega)]
    have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc0, Finset.sum_empty]
    rfl
  · rw [ncard_arnouxRauzyWordsOfLength_one (by omega)]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton, Nat.totient_one]
  · have hcor3 := corollary3 (k := 2) (n := n) (by omega) (by omega)
    simp only [show 2 - 1 = 1 from rfl, one_mul, mul_one, one_pow] at hcor3
    have hbij : ∀ m : ℕ, 2 ≤ m →
        ∑ i ∈ Finset.Icc 1 (m - 2), (m - i - 1) * bispecialARCount 2 i =
          ∑ j ∈ Finset.Icc 3 m, (m - j + 1) * Nat.totient j := by
      intro m hm
      refine Finset.sum_bij (fun i _ => i + 2) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Icc] at hi ⊢
        omega
      · intro a _ b _ hab
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨j - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        rw [bispecialARCount_def, ← bispecialSturmianWordsOfLength_eq_bispecialARWordsOfLength,
          ← bispecialSturmianCount_def, corollary5 i]
        congr 1
        omega
    rw [hcor3, hbij n hn_gt1]
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn_ge3
    · have hIcc32 : Finset.Icc 3 2 = ∅ := by decide
      have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc32, hIcc12, Finset.sum_empty, Finset.sum_pair (by decide),
        Nat.totient_one, Nat.totient_two]
      norm_num
    · have hIcc : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : 1 ∉ insert 2 (Finset.Icc 3 n) := by simp
      have hnot2 : 2 ∉ Finset.Icc 3 n := by simp
      rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
        Nat.totient_one, Nat.totient_two]
      omega

/-- **Corollary 6** (`main.tex:197-200`): For `k ≥ 2` and `n ≥ 1`,
`|AR_n| = k + (n - 1) k (k - 1) + (k - 1)^2 * ∑_{i=1}^{n-2} (n - i - 1) |P((k - 1) i + k)|`. -/
theorem corollary6 {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (ArnouxRauzyWordsOfLength k n).ncard =
      k + (n - 1) * k * (k - 1) +
        (k - 1) ^ 2 *
          ∑ i ∈ Finset.Icc 1 (n - 2),
            (n - i - 1) * (primitiveVectorsOfNorm k ((k - 1) * i + k)).ncard := by
  rw [corollary3 hk hn]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [theorem1 hk i]

end Corollaries456

end Papers.mignosi_zamboni_arnoux_rauzy_words_2002
