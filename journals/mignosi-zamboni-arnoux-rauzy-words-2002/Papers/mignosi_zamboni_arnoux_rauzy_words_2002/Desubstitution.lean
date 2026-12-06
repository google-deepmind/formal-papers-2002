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

public import Papers.mignosi_zamboni_arnoux_rauzy_words_2002.CanonicalAR

import Mathlib.Tactic.Linarith

/-!
# Desubstitution, Unique Bispecial Letters, and Palindromicity for AR Sequences

This module proves that every Arnoux–Rauzy sequence `ω : ℕ → Fin k` (`k ≥ 2`) has a unique
bispecial letter `a : Fin k` of length `1`, that every length-`2` factor of `ω` contains `a`,
that shifting `ω` to the first occurrence of `a` yields `tauInf a ν` for an Arnoux–Rauzy
sequence `ν` with the same language of factors (transferred via helper lemmas such as
`isRightSpecial_iff_of_oneSidedWordFactors_eq`), and that every bispecial factor of `ω` is a
palindrome.
-/

public section

namespace Papers.mignosi_zamboni_arnoux_rauzy_words_2002

open InfiniteWord

/-! ### 1. Special-Factor Structure of `IsArnouxRauzySeq` -/

section ARSeqStructure

theorem hasARPrefix_of_isArnouxRauzySeq {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) (N : ℕ) : HasARPrefix k N ω :=
  (isArnouxRauzySeq_iff_forall_hasARPrefix k ω).mp hω N

theorem rightExtensions_eq_univ_of_isRightSpecial {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {r : List (Fin k)} (hr : IsRightSpecial ω r) :
    rightExtensions ω r = Set.univ := by
  have hmem : r ∈ rightSpecialFactorsOfLength ω r.length :=
    mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hr⟩
  exact rightExtensions_eq_univ_of_hasARPrefix
    (hasARPrefix_of_isArnouxRauzySeq hω (r.length + 1)) (Nat.lt_succ_self _) hmem

theorem leftExtensions_eq_univ_of_isLeftSpecial {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {l : List (Fin k)} (hl : IsLeftSpecial ω l) :
    leftExtensions ω l = Set.univ := by
  have hmem : l ∈ leftSpecialFactorsOfLength ω l.length :=
    mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hl⟩
  exact leftExtensions_eq_univ_of_hasARPrefix
    (hasARPrefix_of_isArnouxRauzySeq hω (l.length + 1)) (Nat.lt_succ_self _) hmem

theorem rightSpecial_unique_of_length {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {n : ℕ} {r₁ r₂ : List (Fin k)}
    (hr₁ : r₁ ∈ rightSpecialFactorsOfLength ω n)
    (hr₂ : r₂ ∈ rightSpecialFactorsOfLength ω n) : r₁ = r₂ := by
  have hcard := (isArnouxRauzySeq_iff.mp hω).2.2.2.1 n
  rw [rightSpecialCount_def, Set.ncard_eq_one] at hcard
  obtain ⟨r, hr⟩ := hcard
  rw [hr] at hr₁ hr₂
  exact (Set.mem_singleton_iff.mp hr₁).trans (Set.mem_singleton_iff.mp hr₂).symm

theorem leftSpecial_unique_of_length {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {n : ℕ} {l₁ l₂ : List (Fin k)}
    (hl₁ : l₁ ∈ leftSpecialFactorsOfLength ω n)
    (hl₂ : l₂ ∈ leftSpecialFactorsOfLength ω n) : l₁ = l₂ := by
  have hcard := (isArnouxRauzySeq_iff.mp hω).2.2.2.2 n
  rw [leftSpecialCount_def, Set.ncard_eq_one] at hcard
  obtain ⟨l, hl⟩ := hcard
  rw [hl] at hl₁ hl₂
  exact (Set.mem_singleton_iff.mp hl₁).trans (Set.mem_singleton_iff.mp hl₂).symm

theorem exists_rightSpecial_of_length {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) (n : ℕ) :
    ∃ r : List (Fin k), r.length = n ∧ IsRightSpecial ω r := by
  have hcard := (isArnouxRauzySeq_iff.mp hω).2.2.2.1 n
  rw [rightSpecialCount_def, Set.ncard_eq_one] at hcard
  obtain ⟨r, hr⟩ := hcard
  have hrmem : r ∈ rightSpecialFactorsOfLength ω n := by rw [hr]; exact Set.mem_singleton r
  exact ⟨r, (mem_rightSpecialFactorsOfLength_iff_length.mp hrmem).1,
    (mem_rightSpecialFactorsOfLength_iff.mp hrmem).2⟩

theorem exists_leftSpecial_of_length {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) (n : ℕ) :
    ∃ l : List (Fin k), l.length = n ∧ IsLeftSpecial ω l := by
  have hcard := (isArnouxRauzySeq_iff.mp hω).2.2.2.2 n
  rw [leftSpecialCount_def, Set.ncard_eq_one] at hcard
  obtain ⟨l, hl⟩ := hcard
  have hlmem : l ∈ leftSpecialFactorsOfLength ω n := by rw [hl]; exact Set.mem_singleton l
  exact ⟨l, (mem_leftSpecialFactorsOfLength_iff_length.mp hlmem).1,
    (mem_leftSpecialFactorsOfLength_iff.mp hlmem).2⟩

theorem rightSpecial_suffix_of_le {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {r₁ r₂ : List (Fin k)} (hle : r₁.length ≤ r₂.length)
    (hr₁ : IsRightSpecial ω r₁) (hr₂ : IsRightSpecial ω r₂) : r₁ <:+ r₂ := by
  have hdrop_len : (r₂.drop (r₂.length - r₁.length)).length = r₁.length := by simp; omega
  have hdrop_rs : IsRightSpecial ω (r₂.drop (r₂.length - r₁.length)) :=
    hr₂.of_isSuffix (List.drop_suffix _ _)
  have heq := rightSpecial_unique_of_length hω
    (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hr₁⟩)
    (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨hdrop_len, hdrop_rs⟩)
  rw [heq]
  exact List.drop_suffix _ _

theorem leftSpecial_prefix_of_le {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {l₁ l₂ : List (Fin k)} (hle : l₁.length ≤ l₂.length)
    (hl₁ : IsLeftSpecial ω l₁) (hl₂ : IsLeftSpecial ω l₂) : l₁ <+: l₂ := by
  have htake_len : (l₂.take l₁.length).length = l₁.length := by simp; omega
  have htake_ls : IsLeftSpecial ω (l₂.take l₁.length) :=
    hl₂.of_isPrefix (List.take_prefix _ _)
  have heq := leftSpecial_unique_of_length hω
    (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hl₁⟩)
    (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨htake_len, htake_ls⟩)
  rw [heq]
  exact List.take_prefix _ _

theorem isBispecialInSeq_nil {k : ℕ} {ω : ℕ → Fin k} (hω : IsArnouxRauzySeq k ω) :
    IsBispecialInSeq ω [] := by
  obtain ⟨r, hrlen, hr⟩ := exists_rightSpecial_of_length hω 0
  obtain ⟨l, hllen, hl⟩ := exists_leftSpecial_of_length hω 0
  rw [List.eq_nil_of_length_eq_zero hrlen] at hr
  rw [List.eq_nil_of_length_eq_zero hllen] at hl
  exact isBispecialInSeq_iff.mpr ⟨hr, hl⟩

theorem letter_mem_oneSidedWordFactors_of_isArnouxRauzySeq {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) (b : Fin k) : [b] ∈ oneSidedWordFactors ω := by
  have hrs0 := (isBispecialInSeq_iff.mp (isBispecialInSeq_nil hω)).1
  have huniv := rightExtensions_eq_univ_of_isRightSpecial hω hrs0
  have hb : b ∈ rightExtensions ω [] := huniv ▸ Set.mem_univ b
  simpa [mem_rightExtensions_iff] using hb

theorem isRightSpecial_iff_of_oneSidedWordFactors_eq {α : Type*} {ω₁ ω₂ : ℕ → α}
    (hfac : oneSidedWordFactors ω₁ = oneSidedWordFactors ω₂) (u : List α) :
    IsRightSpecial ω₁ u ↔ IsRightSpecial ω₂ u := by
  simp [IsRightSpecial, hfac]

theorem isLeftSpecial_iff_of_oneSidedWordFactors_eq {α : Type*} {ω₁ ω₂ : ℕ → α}
    (hfac : oneSidedWordFactors ω₁ = oneSidedWordFactors ω₂) (u : List α) :
    IsLeftSpecial ω₁ u ↔ IsLeftSpecial ω₂ u := by
  simp [isLeftSpecial_iff, hfac]

theorem isBispecialInSeq_iff_of_oneSidedWordFactors_eq {α : Type*} {ω₁ ω₂ : ℕ → α}
    (hfac : oneSidedWordFactors ω₁ = oneSidedWordFactors ω₂) (u : List α) :
    IsBispecialInSeq ω₁ u ↔ IsBispecialInSeq ω₂ u := by
  rw [isBispecialInSeq_iff, isBispecialInSeq_iff,
    isRightSpecial_iff_of_oneSidedWordFactors_eq hfac,
    isLeftSpecial_iff_of_oneSidedWordFactors_eq hfac]

theorem exists_unique_bispecial_letter {k : ℕ} {ω : ℕ → Fin k} (hω : IsArnouxRauzySeq k ω) :
    ∃ a : Fin k, IsBispecialInSeq ω [a] ∧
      rightSpecialFactorsOfLength ω 1 = {[a]} ∧
      leftSpecialFactorsOfLength ω 1 = {[a]} ∧
      (∀ b : Fin k, IsBispecialInSeq ω [b] → b = a) ∧
      (∀ i : ℕ, ω i = a ∨ ω (i + 1) = a) := by
  obtain ⟨r, hrlen, hrs⟩ := exists_rightSpecial_of_length hω 1
  obtain ⟨l, hllen, hls⟩ := exists_leftSpecial_of_length hω 1
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hrlen
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hllen
  subst ha hb
  have hba : b = a := by
    by_contra hne
    have hrext_a := rightExtensions_eq_univ_of_isRightSpecial hω hrs
    have hnot_ls : ∀ d : Fin k, d ≠ b → ¬ IsLeftSpecial ω [d] := by
      intro d hdb hdls
      have hd_eq : [d] = [b] := leftSpecial_unique_of_length hω
        (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hdls⟩)
        (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hls⟩)
      exact hdb (List.singleton_inj.mp hd_eq)
    have hstep_b : ∀ j : ℕ, ω j = b → ω (j + 1) = b := by
      intro j hj
      by_contra hnext
      have hj_fac : [b, ω (j + 1)] ∈ oneSidedWordFactors ω := by
        rw [mem_oneSidedWordFactors_iff]
        refine ⟨j, ?_⟩
        simp only [List.length_cons, List.length_nil]
        rw [show (0 + 1 + 1 : ℕ) = 1 + 1 from rfl, infSlice_add, infSlice_one, infSlice_one, hj]
        rfl
      have hleft_a : [a, ω (j + 1)] ∈ oneSidedWordFactors ω := by
        have ha_ext : ω (j + 1) ∈ rightExtensions ω [a] := hrext_a ▸ Set.mem_univ _
        simpa [mem_rightExtensions_iff] using ha_ext
      have hls_next : IsLeftSpecial ω [ω (j + 1)] :=
        isLeftSpecial_iff.mpr ⟨a, b, Ne.symm hne, hleft_a, hj_fac⟩
      exact hnot_ls (ω (j + 1)) hnext hls_next
    obtain ⟨i₀, hi₀⟩ := letter_mem_oneSidedWordFactors_of_isArnouxRauzySeq hω b
    have hwi0 : ω i₀ = b := by simpa using hi₀
    have hconst : ∀ t : ℕ, ω (i₀ + t) = b := by
      intro t
      induction t with
      | zero => simpa using hwi0
      | succ t ih => exact hstep_b (i₀ + t) ih
    obtain ⟨m, hmi0, hm⟩ := (isArnouxRauzySeq_iff.mp hω).2.1 [a]
      (letter_mem_oneSidedWordFactors_of_isArnouxRauzySeq hω a) i₀
    have hwm : ω m = a := by simpa using hm
    have hmt := hconst (m - i₀)
    rw [Nat.add_sub_cancel' hmi0, hwm] at hmt
    exact hne hmt.symm
  subst b
  have hrs_set : rightSpecialFactorsOfLength ω 1 = {[a]} := by
    ext u
    exact ⟨fun hu => rightSpecial_unique_of_length hω hu
      (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hrs⟩),
      fun hu => hu ▸ mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hrs⟩⟩
  have hls_set : leftSpecialFactorsOfLength ω 1 = {[a]} := by
    ext u
    exact ⟨fun hu => leftSpecial_unique_of_length hω hu
      (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hls⟩),
      fun hu => hu ▸ mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hls⟩⟩
  have huniq : ∀ b : Fin k, IsBispecialInSeq ω [b] → b = a := by
    intro b hb
    have hmem : [b] ∈ rightSpecialFactorsOfLength ω 1 :=
      mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, (isBispecialInSeq_iff.mp hb).1⟩
    rw [hrs_set] at hmem
    exact List.singleton_inj.mp (Set.mem_singleton_iff.mp hmem)
  have hpair : ∀ i : ℕ, ω i = a ∨ ω (i + 1) = a := by
    intro i
    by_cases hia : ω i = a
    · exact Or.inl hia
    · refine Or.inr ?_
      have hnot_rs : ¬ IsRightSpecial ω [ω i] := by
        intro hrsi
        have hmem : [ω i] ∈ rightSpecialFactorsOfLength ω 1 :=
          mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hrsi⟩
        rw [hrs_set] at hmem
        exact hia (List.singleton_inj.mp (Set.mem_singleton_iff.mp hmem))
      have hlext_a := leftExtensions_eq_univ_of_isLeftSpecial hω hls
      have ha_ext : [ω i, a] ∈ oneSidedWordFactors ω := by
        have : ω i ∈ leftExtensions ω [a] := hlext_a ▸ Set.mem_univ _
        simpa [mem_leftExtensions_iff] using this
      have hnext_ext : [ω i, ω (i + 1)] ∈ oneSidedWordFactors ω := by
        rw [mem_oneSidedWordFactors_iff]
        refine ⟨i, ?_⟩
        simp only [List.length_cons, List.length_nil]
        rw [show (0 + 1 + 1 : ℕ) = 1 + 1 from rfl, infSlice_add, infSlice_one, infSlice_one]
        rfl
      by_contra hne_next
      exact hnot_rs ⟨ω (i + 1), a, hne_next, hnext_ext, ha_ext⟩
  exact ⟨a, isBispecialInSeq_iff.mpr ⟨hrs, hls⟩, hrs_set, hls_set, huniq, hpair⟩

theorem bispecial_head_getLast_of_ne_nil {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {a : Fin k} (ha : IsBispecialInSeq ω [a])
    {u : List (Fin k)} (hne : u ≠ []) (hu : IsBispecialInSeq ω u) :
    u.head hne = a ∧ u.getLast hne = a := by
  have hhu := isBispecialInSeq_iff.mp hu
  have hha := isBispecialInSeq_iff.mp ha
  have hhead_ls : IsLeftSpecial ω [u.head hne] := by
    have hpre : [u.head hne] <+: u := by
      cases u with
      | nil => contradiction
      | cons x t => exact ⟨t, rfl⟩
    exact hhu.2.of_isPrefix hpre
  have hlast_rs : IsRightSpecial ω [u.getLast hne] := by
    have hsuf : [u.getLast hne] <:+ u :=
      ⟨u.dropLast, List.dropLast_append_getLast hne⟩
    exact hhu.1.of_isSuffix hsuf
  have hhead_eq : [u.head hne] = [a] := leftSpecial_unique_of_length hω
    (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hhead_ls⟩)
    (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hha.2⟩)
  have hlast_eq : [u.getLast hne] = [a] := rightSpecial_unique_of_length hω
    (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hlast_rs⟩)
    (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hha.1⟩)
  exact ⟨List.singleton_inj.mp hhead_eq, List.singleton_inj.mp hlast_eq⟩

theorem no_adj_ne_of_all_length_two {α : Type*} {ω : ℕ → α} {a : α}
    (hpair : ∀ i : ℕ, ω i = a ∨ ω (i + 1) = a)
    {w : List α} (hw : w ∈ oneSidedWordFactors ω) :
    ∀ i : ℕ, ∀ hi : i + 1 < w.length, w[i]'(by omega) ≠ a → w[i + 1]'hi = a := by
  obtain ⟨m, hm⟩ := hw
  intro i hi hne
  have hg0 := congrArg (fun l : List α => l[i]?) hm
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice,
    List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg0
  have hg1 := congrArg (fun l : List α => l[i + 1]?) hm
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice,
    List.getElem?_eq_getElem hi, Option.some.injEq] at hg1
  rcases hpair (m + i) with h0 | h1
  · exact absurd (hg0.symm.trans h0) hne
  · rw [← hg1, show m + (i + 1) = m + i + 1 by omega]; exact h1

end ARSeqStructure

/-! ### 2. Desubstitution, Bispecial Decoding, and Palindromicity -/

section TauDesubstitution

variable {α : Type*} [DecidableEq α]

theorem count_tau (a : α) (w : List α) : (tau a w).count a = w.length := by
  induction w with
  | nil => simp
  | cons b w' ih =>
    rw [tau_cons, List.count_append]
    by_cases hba : b = a
    · simp [hba, ih]; omega
    · simp [hba, ih, Ne.symm hba]; omega

theorem count_tau_append_singleton (a : α) (w : List α) :
    (tau a w ++ [a]).count a = w.length + 1 := by
  rw [List.count_append, count_tau]
  simp

theorem count_ge_of_no_adj_ne {a : α} :
    ∀ m : ℕ, ∀ w : List α, 2 * m ≤ w.length →
      (∀ i : ℕ, ∀ hi : i + 1 < w.length, w[i]'(by omega) ≠ a → w[i + 1]'hi = a) →
      m ≤ w.count a := by
  intro m
  induction m with
  | zero => intro _ _ _; omega
  | succ m ih =>
    intro w hw hnoadj
    cases w with
    | nil => simp at hw
    | cons x w' =>
      cases w' with
      | nil => simp at hw; omega
      | cons y w'' =>
        have hlen : 2 * m ≤ w''.length := by simp at hw; omega
        have hnoadj'' : ∀ i : ℕ, ∀ hi : i + 1 < w''.length,
            w''[i]'(by omega) ≠ a → w''[i + 1]'hi = a := by
          intro i hi hne
          exact hnoadj (i + 2) (by simp; omega) (by simpa using hne)
        have ihm := ih w'' hlen hnoadj''
        by_cases hxa : x = a
        · have hy : (x :: y :: w'').count a = 1 + (if y = a then 1 else 0) + w''.count a := by
            simp [List.count_cons, hxa]
            split_ifs <;> omega
          omega
        · have hya : y = a := by
            have := hnoadj 0 (by simp) (by simpa using hxa)
            simpa using this
          have hxy : (x :: y :: w'').count a = 1 + w''.count a := by
            simp [hxa, hya]
            omega
          omega

theorem eq_of_tau_append_suffix_eq_length (a : α) {v₁ v₂ : List α}
    (hsuf : tau a v₁ ++ [a] <:+ tau a v₂ ++ [a]) (hlen : v₁.length = v₂.length) :
    v₁ = v₂ := by
  obtain ⟨q, hq⟩ := hsuf
  have hcnt := congrArg (List.count a) hq
  rw [List.count_append, count_tau_append_singleton, count_tau_append_singleton, hlen] at hcnt
  have hq0 : q.count a = 0 := by omega
  have hq_nil : q = [] := by
    by_contra hqne
    obtain ⟨t, ht⟩ := tau_append_singleton_head a v₂
    have hq_head : q.head hqne = a := by
      cases q with
      | nil => contradiction
      | cons c q' =>
        rw [ht] at hq
        simp only [List.cons_append, List.cons.injEq] at hq
        exact hq.1
    cases q with
    | nil => contradiction
    | cons c q' =>
      simp only [List.head_cons] at hq_head
      subst hq_head
      simp at hq0
  rw [hq_nil, List.nil_append] at hq
  exact tau_append_singleton_inj (a := a) hq

theorem eq_of_tau_append_prefix_eq_length (a : α) {v₁ v₂ : List α}
    (hpre : tau a v₁ ++ [a] <+: tau a v₂ ++ [a]) (hlen : v₁.length = v₂.length) :
    v₁ = v₂ := by
  obtain ⟨q, hq⟩ := hpre
  have hcnt := congrArg (List.count a) hq
  rw [List.count_append, count_tau_append_singleton, count_tau_append_singleton, hlen] at hcnt
  have hq0 : q.count a = 0 := by omega
  have hq_nil : q = [] := by
    by_contra hqne
    have hq_last : q.getLast hqne = a := by
      have h1 := congrArg List.getLast? hq
      rw [← List.dropLast_append_getLast hqne, ← List.append_assoc,
        List.getLast?_concat, List.getLast?_concat] at h1
      exact Option.some.inj h1
    have hmem : a ∈ q := by rw [← hq_last]; exact List.getLast_mem hqne
    have hpos : 0 < q.count a := List.count_pos_iff.mpr hmem
    omega
  rw [hq_nil, List.append_nil] at hq
  exact tau_append_singleton_inj (a := a) hq

theorem tau_append_prefix_tau_append_iff (a : α) :
    ∀ u v : List α, u.length < v.length →
      (tau a u ++ [a] <+: tau a v ++ [a] ↔ u <+: v) := by
  intro u
  induction u with
  | nil =>
    intro v hv
    simp only [tau_nil, List.nil_append, List.nil_prefix, iff_true]
    cases v with
    | nil => simp at hv
    | cons b v' =>
      rw [tau_cons]
      by_cases hba : b = a
      · exact ⟨tau a v' ++ [a], by simp [hba]⟩
      · exact ⟨[b] ++ tau a v' ++ [a], by simp [hba]⟩
  | cons x u' ih =>
    intro v hv
    cases v with
    | nil => simp at hv
    | cons y v' =>
      have huv : u'.length < v'.length := by simp at hv; omega
      rw [tau_cons, tau_cons]
      by_cases hxa : x = a <;> by_cases hya : y = a
      · rw [hxa, hya]
        simp only [↓reduceIte, List.cons_append, List.nil_append, List.cons_prefix_cons,
          true_and]
        exact ih v' huv
      · simp only [hxa, hya, ↓reduceIte, List.cons_append, List.nil_append]
        constructor
        · intro hpre
          obtain ⟨t, ht⟩ := tau_append_singleton_head a u'
          rw [ht] at hpre
          have := (List.cons_prefix_cons.mp hpre).2
          have := (List.cons_prefix_cons.mp this).1
          exact absurd this.symm hya
        · intro hpre
          rw [List.cons_prefix_cons] at hpre
          exact absurd (hxa ▸ hpre.1.symm) hya
      · simp only [hxa, hya, ↓reduceIte, List.cons_append, List.nil_append]
        constructor
        · intro hpre
          obtain ⟨t, ht⟩ := tau_append_singleton_head a v'
          rw [ht] at hpre
          have := (List.cons_prefix_cons.mp hpre).2
          have := (List.cons_prefix_cons.mp this).1
          exact absurd this hxa
        · intro hpre
          rw [List.cons_prefix_cons] at hpre
          exact absurd (hya ▸ hpre.1) hxa
      · simp only [hxa, hya, ↓reduceIte, List.cons_append, List.nil_append]
        rw [List.cons_prefix_cons, List.cons_prefix_cons, List.cons_prefix_cons]
        constructor
        · rintro ⟨_, hxy, hpre⟩
          exact ⟨hxy, (ih v' huv).mp hpre⟩
        · rintro ⟨hxy, hpre⟩
          exact ⟨rfl, hxy, (ih v' huv).mpr hpre⟩

theorem tau_append_suffix_tau_append_iff (a : α) :
    ∀ u v : List α,
      (tau a u ++ [a] <:+ tau a v ++ [a] ↔ u <:+ v) := by
  intro u v
  constructor
  · intro hsuf
    obtain ⟨q, hq⟩ := hsuf
    have hq_suff : ∀ w₁ w₂ q' : List α, q' ++ (tau a w₁ ++ [a]) = tau a w₂ ++ [a] →
        w₁ <:+ w₂ := by
      intro w₁ w₂
      induction w₂ generalizing w₁ with
      | nil =>
        intro q' h
        have hlen := congrArg List.length h
        have hle := length_le_tau a w₁
        simp only [tau_nil, List.nil_append, List.length_append, List.length_singleton] at hlen
        have hw1 : w₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hw1]
      | cons y w₂' ih =>
        intro q' h
        cases q' with
        | nil =>
          rw [List.nil_append] at h
          have heq := tau_append_singleton_inj (a := a) h
          rw [heq]
        | cons c q'' =>
          rw [tau_cons] at h
          by_cases hya : y = a
          · simp only [hya, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h
            exact (ih w₁ q'' h.2).trans (List.suffix_cons y w₂')
          · simp only [hya, ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at h
            cases q'' with
            | nil =>
              simp only [List.nil_append] at h
              obtain ⟨t, ht⟩ := tau_append_singleton_head a w₁
              rw [ht] at h
              have := congrArg List.head? h.2
              simp at this
              exact absurd this.symm hya
            | cons d q''' =>
              simp only [List.cons_append, List.cons.injEq] at h
              exact (ih w₁ q''' h.2.2).trans (List.suffix_cons y w₂')
    exact hq_suff u v q hq
  · rintro ⟨q, rfl⟩
    refine ⟨tau a q, ?_⟩
    rw [tau_append, List.append_assoc]

theorem isRecurrentOneSided_of_tauInf (a : α) {ν : ℕ → α}
    (hrec : IsRecurrentOneSided (tauInf a ν)) : IsRecurrentOneSided ν := by
  intro v hv N
  have htau : tau a v ++ [a] ∈ oneSidedWordFactors (tauInf a ν) :=
    tau_append_mem_factors_of_mem a ν hv
  obtain ⟨m, hmN, hm⟩ := hrec _ htau (tauBlockStart a ν N)
  have hma : tauInf a ν m = a := by
    obtain ⟨t, ht⟩ := tau_append_singleton_head a v
    have hg := congrArg (fun l : List α => l[0]?) hm
    rw [List.getElem?_eq_getElem (by simp), getElem_infSlice] at hg
    have hg2 : (tau a v ++ [a])[0]? = some a := by rw [ht]; simp
    rw [hg2] at hg
    exact Option.some.inj hg
  rw [tauInf_eq_a_iff] at hma
  set i := tauBlockIndex a ν m
  have hiN : N ≤ i := by
    by_contra hlt
    have h1 : i < N := not_le.mp hlt
    have hst := (tauBlockStart_strictMono a ν) h1
    omega
  rw [hma] at hm
  refine ⟨i, hiN, ?_⟩
  clear hrec htau hmN hma hiN
  -- reuse the local block decoder via `tau_append_mem_factors_iff` proof pattern:
  have hinj : ∀ w : List α, ∀ j : ℕ,
      infSlice (tauInf a ν) (tauBlockStart a ν j) (tau a w ++ [a]).length =
        tau a w ++ [a] →
      infSlice ν j w.length = w := by
    intro w
    induction w with
    | nil => intro j _; simp
    | cons b w' ihw =>
      intro j hslice
      have h1 : (tau a (b :: w') ++ [a])[1]? = some (if b = a then a else b) := by
        rw [tau_cons]
        obtain ⟨t, ht⟩ := tau_append_singleton_head a w'
        by_cases hba : b = a <;> simp [hba, ht]
      have hlen1 : 1 < (tau a (b :: w') ++ [a]).length := by
        rw [tau_cons]; by_cases hba : b = a <;> simp [hba]
      have hget1 : tauInf a ν (tauBlockStart a ν j + 1) = if b = a then a else b := by
        have hg := congrArg (fun l : List α => l[1]?) hslice
        rw [List.getElem?_eq_getElem (by simpa using hlen1), getElem_infSlice, h1] at hg
        exact Option.some.inj hg
      by_cases hba : b = a
      · rw [hba] at hget1 hslice ⊢
        simp only [↓reduceIte] at hget1
        have hwa : ν j = a := by
          by_contra hne
          have := tauInf_tauBlockStart_add_one a ν j hne
          rw [this] at hget1
          exact hne hget1
        have hsucc : tauBlockStart a ν (j + 1) = tauBlockStart a ν j + 1 := by
          rw [tauBlockStart_succ]; simp [hwa]
        have hdrop : infSlice (tauInf a ν) (tauBlockStart a ν (j + 1)) (tau a w' ++ [a]).length =
            tau a w' ++ [a] := by
          have hdrop1 := congrArg (List.drop 1) hslice
          rw [infSlice_drop, ← hsucc] at hdrop1
          have hdrop2 : (tau a (a :: w') ++ [a]).drop 1 = tau a w' ++ [a] := by
            rw [tau_cons]; simp
          have hlen_eq : (tau a (a :: w') ++ [a]).length - 1 = (tau a w' ++ [a]).length := by
            rw [tau_cons]; simp
          rwa [hdrop2, hlen_eq] at hdrop1
        have hsp : infSlice ν j (a :: w').length =
            infSlice ν j 1 ++ infSlice ν (j + 1) w'.length := by
          simpa [Nat.add_comm 1 w'.length] using infSlice_add ν j 1 w'.length
        rw [hsp, infSlice_one, hwa, ihw (j + 1) hdrop]
        rfl
      · simp only [hba, ↓reduceIte] at hget1
        have hne : ν j ≠ a := by
          intro hweq
          have hsucc : tauBlockStart a ν (j + 1) = tauBlockStart a ν j + 1 := by
            rw [tauBlockStart_succ]; simp [hweq]
          rw [← hsucc, tauInf_tauBlockStart] at hget1
          exact hba hget1.symm
        have hwb : ν j = b := by
          rw [tauInf_tauBlockStart_add_one a ν j hne] at hget1
          exact hget1
        have hsucc : tauBlockStart a ν (j + 1) = tauBlockStart a ν j + 2 := by
          rw [tauBlockStart_succ]; simp [hne]
        have hdrop : infSlice (tauInf a ν) (tauBlockStart a ν (j + 1)) (tau a w' ++ [a]).length =
            tau a w' ++ [a] := by
          have hdrop2 := congrArg (List.drop 2) hslice
          rw [infSlice_drop, ← hsucc] at hdrop2
          have hdrop_rhs : (tau a (b :: w') ++ [a]).drop 2 = tau a w' ++ [a] := by
            rw [tau_cons]; simp [hba]
          have hlen_eq : (tau a (b :: w') ++ [a]).length - 2 = (tau a w' ++ [a]).length := by
            rw [tau_cons]; simp [hba]
          rwa [hdrop_rhs, hlen_eq] at hdrop2
        have hsp : infSlice ν j (b :: w').length =
            infSlice ν j 1 ++ infSlice ν (j + 1) w'.length := by
          simpa [Nat.add_comm 1 w'.length] using infSlice_add ν j 1 w'.length
        rw [hsp, infSlice_one, hwb, ihw (j + 1) hdrop]
        rfl
  exact hinj v i hm

theorem isArnouxRauzySeq_of_tauInf {k : ℕ} (a : Fin k) {ν : ℕ → Fin k}
    (hτ : IsArnouxRauzySeq k (tauInf a ν)) : IsArnouxRauzySeq k ν := by
  have hk : 2 ≤ k := (isArnouxRauzySeq_iff.mp hτ).1
  have hrec : IsRecurrentOneSided ν :=
    isRecurrentOneSided_of_tauInf a (isArnouxRauzySeq_iff.mp hτ).2.1
  have hpair_tau : ∀ i : ℕ, tauInf a ν i = a ∨ tauInf a ν (i + 1) = a := by
    intro i
    by_cases hia : tauInf a ν i = a
    · exact Or.inl hia
    · exact Or.inr (tauInf_ne_a_adj a ν hia).2.2
  have hrs_uniq : ∀ m : ℕ, ∀ v₁ v₂ : List (Fin k),
      v₁ ∈ rightSpecialFactorsOfLength ν m → v₂ ∈ rightSpecialFactorsOfLength ν m → v₁ = v₂ := by
    intro m v₁ v₂ hv₁ hv₂
    have hlen₁ := (mem_rightSpecialFactorsOfLength_iff_length.mp hv₁).1
    have hlen₂ := (mem_rightSpecialFactorsOfLength_iff_length.mp hv₂).1
    have hrs₁ := (isRightSpecial_tauInf_tau_append a ν v₁).mpr
      (mem_rightSpecialFactorsOfLength_iff.mp hv₁).2
    have hrs₂ := (isRightSpecial_tauInf_tau_append a ν v₂).mpr
      (mem_rightSpecialFactorsOfLength_iff.mp hv₂).2
    rcases le_or_gt (tau a v₁ ++ [a]).length (tau a v₂ ++ [a]).length with hle | hlt
    · exact eq_of_tau_append_suffix_eq_length a
        (rightSpecial_suffix_of_le hτ hle hrs₁ hrs₂) (hlen₁.trans hlen₂.symm)
    · exact (eq_of_tau_append_suffix_eq_length a
        (rightSpecial_suffix_of_le hτ hlt.le hrs₂ hrs₁) (hlen₂.trans hlen₁.symm)).symm
  have hls_uniq : ∀ m : ℕ, ∀ v₁ v₂ : List (Fin k),
      v₁ ∈ leftSpecialFactorsOfLength ν m → v₂ ∈ leftSpecialFactorsOfLength ν m → v₁ = v₂ := by
    intro m v₁ v₂ hv₁ hv₂
    have hlen₁ := (mem_leftSpecialFactorsOfLength_iff_length.mp hv₁).1
    have hlen₂ := (mem_leftSpecialFactorsOfLength_iff_length.mp hv₂).1
    have hls₁ := (isLeftSpecial_tauInf_tau_append a ν v₁).mpr
      (mem_leftSpecialFactorsOfLength_iff.mp hv₁).2
    have hls₂ := (isLeftSpecial_tauInf_tau_append a ν v₂).mpr
      (mem_leftSpecialFactorsOfLength_iff.mp hv₂).2
    rcases le_or_gt (tau a v₁ ++ [a]).length (tau a v₂ ++ [a]).length with hle | hlt
    · exact eq_of_tau_append_prefix_eq_length a
        (leftSpecial_prefix_of_le hτ hle hls₁ hls₂) (hlen₁.trans hlen₂.symm)
    · exact (eq_of_tau_append_prefix_eq_length a
        (leftSpecial_prefix_of_le hτ hlt.le hls₂ hls₁) (hlen₂.trans hlen₁.symm)).symm
  have hrs_ex : ∀ m : ℕ, ∃ v : List (Fin k), v.length = m ∧ IsRightSpecial ν v := by
    intro m
    obtain ⟨R, hRlen, hRrs⟩ := exists_rightSpecial_of_length hτ (2 * m + 2)
    have hRne : R ≠ [] := by intro hnil; simp [hnil] at hRlen
    have hR_cnt : m + 1 ≤ R.count a := by
      apply count_ge_of_no_adj_ne (m + 1) R (by omega)
      exact no_adj_ne_of_all_length_two hpair_tau hRrs.mem_oneSidedWordFactors
    obtain ⟨W, hWlen, hWrs⟩ : ∃ W : List (Fin k), m ≤ W.length ∧ IsRightSpecial ν W := by
      rcases decode_rightSpecial_tauInf a ν hRne hRrs with
        ⟨v, hv, _, hvrs⟩ | ⟨b, v, _, hbv, _, hbvrs⟩
      · have hcnt := congrArg (List.count a) hv
        rw [count_tau_append_singleton] at hcnt
        exact ⟨v, by omega, hvrs⟩
      · have hcnt := congrArg (List.count a) hbv
        rw [List.count_cons, count_tau_append_singleton] at hcnt
        simp only [beq_self_eq_true, ↓reduceIte] at hcnt
        exact ⟨b :: v, by omega, hbvrs⟩
    refine ⟨W.drop (W.length - m), by simp; omega, hWrs.of_isSuffix (List.drop_suffix _ _)⟩
  have hls_ex : ∀ m : ℕ, ∃ v : List (Fin k), v.length = m ∧ IsLeftSpecial ν v := by
    intro m
    obtain ⟨L, hLlen, hLls⟩ := exists_leftSpecial_of_length hτ (2 * m + 2)
    have hLne : L ≠ [] := by intro hnil; simp [hnil] at hLlen
    have hL_cnt : m + 1 ≤ L.count a := by
      apply count_ge_of_no_adj_ne (m + 1) L (by omega)
      exact no_adj_ne_of_all_length_two hpair_tau hLls.mem_oneSidedWordFactors
    obtain ⟨W, hWlen, hWls⟩ : ∃ W : List (Fin k), m ≤ W.length ∧ IsLeftSpecial ν W := by
      rcases decode_leftSpecial_tauInf a ν hLne hLls with
        ⟨v, hv, _, hvls⟩ | ⟨b, v, _, hbv, _, hbvls⟩
      · have hcnt := congrArg (List.count a) hv
        rw [count_tau_append_singleton] at hcnt
        exact ⟨v, by omega, hvls⟩
      · have hcnt := congrArg (List.count a) hbv
        rw [List.count_append, List.count_singleton, count_tau_append_singleton] at hcnt
        simp only [beq_self_eq_true, ↓reduceIte] at hcnt
        exact ⟨v ++ [b], by omega, hbvls⟩
    refine ⟨W.take m, by simp; omega, hWls.of_isPrefix (List.take_prefix _ _)⟩
  have hrs_cnt : ∀ m : ℕ, rightSpecialCount ν m = 1 := by
    intro m
    obtain ⟨r₀, hr0len, hr0⟩ := hrs_ex m
    have hset : rightSpecialFactorsOfLength ν m = {r₀} := by
      ext v
      exact ⟨fun hv => hrs_uniq m v r₀ hv
        (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨hr0len, hr0⟩),
        fun hv => hv ▸ mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨hr0len, hr0⟩⟩
    rw [rightSpecialCount_def, hset, Set.ncard_singleton]
  have hls_cnt : ∀ m : ℕ, leftSpecialCount ν m = 1 := by
    intro m
    obtain ⟨l₀, hl0len, hl0⟩ := hls_ex m
    have hset : leftSpecialFactorsOfLength ν m = {l₀} := by
      ext v
      exact ⟨fun hv => hls_uniq m v l₀ hv
        (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨hl0len, hl0⟩),
        fun hv => hv ▸ mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨hl0len, hl0⟩⟩
    rw [leftSpecialCount_def, hset, Set.ncard_singleton]
  have hcomp : ∀ m : ℕ, oneSidedComplexity ν m = (k - 1) * m + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := oneSidedComplexity_succ_eq_sum_rightSpecial_sub_one ν m
      obtain ⟨r, hrlen, hr⟩ := hrs_ex m
      have hrmem : r ∈ rightSpecialFactorsOfLength ν m :=
        mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨hrlen, hr⟩
      have hset : rightSpecialFactorsOfLength ν m = {r} := by
        ext v
        exact ⟨fun hv => hrs_uniq m v r hv hrmem, fun hv => hv ▸ hrmem⟩
      have htsum : ∑' u : rightSpecialFactorsOfLength ν m, ((rightExtensions ν u.1).ncard - 1) =
          (rightExtensions ν r).ncard - 1 := by
        rw [tsum_eq_single (⟨r, hrmem⟩ : rightSpecialFactorsOfLength ν m)]
        intro x hx
        exfalso
        apply hx
        apply Subtype.ext
        have hmem : (x : List (Fin k)) ∈ ({r} : Set (List (Fin k))) := hset ▸ x.2
        exact Set.mem_singleton_iff.mp hmem
      have hext : (rightExtensions ν r).ncard = k := by
        rw [← rightExtensions_tauInf_tau_append a ν r,
          rightExtensions_eq_univ_of_isRightSpecial hτ
            ((isRightSpecial_tauInf_tau_append a ν r).mpr hr),
          Set.ncard_univ, Nat.card_fin]
      rw [hstep, htsum, hext, ih]
      have : (k - 1) * (m + 1) + 1 = (k - 1) * m + 1 + (k - 1) := by ring
      omega
  exact isArnouxRauzySeq_iff.mpr ⟨hk, hrec, hcomp, hrs_cnt, hls_cnt⟩

private lemma oneSidedWordFactors_shift {α : Type*} {ω : ℕ → α}
    (hrec : IsRecurrentOneSided ω) (p : ℕ) :
    oneSidedWordFactors (fun n => ω (p + n)) = oneSidedWordFactors ω := by
  ext u
  simp only [mem_oneSidedWordFactors_iff]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨p + i, ?_⟩
    simpa [infSlice, Nat.add_assoc] using hi
  · intro hu
    obtain ⟨m, hm, hm_eq⟩ := hrec u hu p
    refine ⟨m - p, ?_⟩
    have heq : infSlice (fun n => ω (p + n)) (m - p) u.length = infSlice ω m u.length := by
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      rw [length_infSlice] at hj
      rw [getElem_infSlice, getElem_infSlice]
      congr 1; omega
    rwa [heq]

private lemma isRecurrentOneSided_shift {α : Type*} {ω : ℕ → α}
    (hrec : IsRecurrentOneSided ω) (p : ℕ) :
    IsRecurrentOneSided (fun n => ω (p + n)) := by
  intro u hu N
  rw [oneSidedWordFactors_shift hrec p] at hu
  obtain ⟨m, hm, hm_eq⟩ := hrec u hu (p + N)
  refine ⟨m - p, by omega, ?_⟩
  have heq : infSlice (fun n => ω (p + n)) (m - p) u.length = infSlice ω m u.length := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    rw [length_infSlice] at hj
    rw [getElem_infSlice, getElem_infSlice]
    congr 1; omega
  rwa [heq]

private def decodedBlockPos (a : α) (ω : ℕ → α) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let q := decodedBlockPos a ω n
    if ω (q + 1) = a then q + 1 else q + 2

private lemma decodedBlockPos_spec (a : α) {ω : ℕ → α}
    (h0 : ω 0 = a) (hpair : ∀ i : ℕ, ω i = a ∨ ω (i + 1) = a) (n : ℕ) :
    ω (decodedBlockPos a ω n) = a := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    simp only [decodedBlockPos]
    split_ifs with h
    · exact h
    · rcases hpair (decodedBlockPos a ω n + 1) with h1 | h2
      · exact absurd h1 h
      · simpa [Nat.add_assoc] using h2

private lemma decodedBlockPos_strictMono (a : α) (ω : ℕ → α) :
    StrictMono (decodedBlockPos a ω) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [decodedBlockPos]
  split_ifs <;> omega

theorem desubstitute_arnouxRauzySeq {k : ℕ} {ω : ℕ → Fin k} (hω : IsArnouxRauzySeq k ω) :
    ∃ a : Fin k, ∃ ν : ℕ → Fin k,
      IsBispecialInSeq ω [a] ∧
      IsArnouxRauzySeq k ν ∧
      oneSidedWordFactors ω = oneSidedWordFactors (tauInf a ν) := by
  obtain ⟨a, ha, _, _, _, hpair⟩ := exists_unique_bispecial_letter hω
  obtain ⟨p, hp⟩ := letter_mem_oneSidedWordFactors_of_isArnouxRauzySeq hω a
  have hwp : ω p = a := by simpa using hp
  let ω' : ℕ → Fin k := fun n => ω (p + n)
  have hrec_orig : IsRecurrentOneSided ω := (isArnouxRauzySeq_iff.mp hω).2.1
  have hfac' : oneSidedWordFactors ω' = oneSidedWordFactors ω :=
    oneSidedWordFactors_shift hrec_orig p
  have hω'_ar : IsArnouxRauzySeq k ω' := by
    have hk := (isArnouxRauzySeq_iff.mp hω).1
    have hrec' := isRecurrentOneSided_shift hrec_orig p
    have hcomp' : ∀ m, oneSidedComplexity ω' m = (k - 1) * m + 1 := by
      intro m
      have hlang : oneSidedLanguageOfLength ω' m = oneSidedLanguageOfLength ω m := by
        ext u
        simp only [mem_oneSidedLanguageOfLength_iff]
        constructor
        · rintro ⟨i, rfl⟩
          have : infSlice ω' i m ∈ oneSidedWordFactors ω := by
            rw [← hfac']; exact ⟨i, by simp⟩
          obtain ⟨j, hj⟩ := this
          rw [length_infSlice] at hj
          exact ⟨j, hj⟩
        · rintro ⟨i, rfl⟩
          have : infSlice ω i m ∈ oneSidedWordFactors ω' := by
            rw [hfac']; exact ⟨i, by simp⟩
          obtain ⟨j, hj⟩ := this
          rw [length_infSlice] at hj
          exact ⟨j, hj⟩
      rw [oneSidedComplexity, hlang]
      exact (isArnouxRauzySeq_iff.mp hω).2.2.1 m
    have hrs' : ∀ m, rightSpecialCount ω' m = 1 := by
      intro m
      have hset : rightSpecialFactorsOfLength ω' m = rightSpecialFactorsOfLength ω m := by
        ext u
        rw [mem_rightSpecialFactorsOfLength_iff_length,
          mem_rightSpecialFactorsOfLength_iff_length,
          isRightSpecial_iff_of_oneSidedWordFactors_eq hfac']
      rw [rightSpecialCount_def, hset]
      exact (isArnouxRauzySeq_iff.mp hω).2.2.2.1 m
    have hls' : ∀ m, leftSpecialCount ω' m = 1 := by
      intro m
      have hset : leftSpecialFactorsOfLength ω' m = leftSpecialFactorsOfLength ω m := by
        ext u
        rw [mem_leftSpecialFactorsOfLength_iff_length,
          mem_leftSpecialFactorsOfLength_iff_length,
          isLeftSpecial_iff_of_oneSidedWordFactors_eq hfac']
      rw [leftSpecialCount_def, hset, ← leftSpecialCount_def]
      exact (isArnouxRauzySeq_iff.mp hω).2.2.2.2 m
    exact isArnouxRauzySeq_iff.mpr ⟨hk, hrec', hcomp', hrs', hls'⟩
  have h0' : ω' 0 = a := by simpa [ω'] using hwp
  have hpair' : ∀ i : ℕ, ω' i = a ∨ ω' (i + 1) = a := fun i => by
    simpa [ω', Nat.add_assoc] using hpair (p + i)
  let ν : ℕ → Fin k := fun n => ω' (decodedBlockPos a ω' n + 1)
  have hpos_eq : ∀ n : ℕ, tauBlockStart a ν n = decodedBlockPos a ω' n := by
    intro n
    induction n with
    | zero => unfold decodedBlockPos; exact tauBlockStart_zero a ν
    | succ n ih =>
      rw [tauBlockStart_succ, ih]
      simp only [decodedBlockPos, ν]
      split_ifs <;> omega
  have htau_eq : tauInf a ν = ω' := by
    ext m
    rw [tauInf_apply]
    set n := tauBlockIndex a ν m
    have hle : decodedBlockPos a ω' n ≤ m := by
      rw [← hpos_eq]; exact tauBlockStart_le_of_tauBlockIndex a ν m
    have hlt : m < decodedBlockPos a ω' (n + 1) := by
      rw [← hpos_eq]; exact lt_tauBlockStart_succ_of_tauBlockIndex a ν m
    rw [hpos_eq]
    split_ifs with hm
    · rw [hm]
      exact congrArg Fin.val (decodedBlockPos_spec a h0' hpair' n).symm
    · have hlt_succ : decodedBlockPos a ω' (n + 1) = decodedBlockPos a ω' n + 2 := by
        simp only [decodedBlockPos] at hlt ⊢
        split_ifs at hlt ⊢ with h
        · omega
        · rfl
      have hm1 : m = decodedBlockPos a ω' n + 1 := by omega
      rw [hm1]
  have hν : IsArnouxRauzySeq k ν := isArnouxRauzySeq_of_tauInf a (by rwa [htau_eq])
  exact ⟨a, ν, ha, hν, hfac'.symm.trans (by rw [htau_eq])⟩

theorem decode_bispecial_tauInf {a : α} {ν : ℕ → α}
    (hpair : ∀ i : ℕ, tauInf a ν i = a ∨ tauInf a ν (i + 1) = a)
    {u : List α} (hne : u ≠ []) (hhead : u.head hne = a) (hlast : u.getLast hne = a)
    (hbi : IsBispecialInSeq (tauInf a ν) u) :
    ∃ v : List α, u = tau a v ++ [a] ∧ v.length < u.length ∧ IsBispecialInSeq ν v := by
  have ht : ∃ t, u = a :: t := by
    cases u with
    | nil => contradiction
    | cons x t => exact ⟨t, by simpa using hhead⟩
  have hp : ∃ p, u = p ++ [a] :=
    ⟨u.dropLast, by rw [← hlast, List.dropLast_append_getLast hne]⟩
  obtain ⟨v, hv⟩ := exists_tau_append_of_no_adj_ne u.length u le_rfl ht hp
    (no_adj_ne_of_all_length_two hpair hbi.mem_oneSidedWordFactors)
  refine ⟨v, hv, ?_, ?_⟩
  · have := length_le_tau a v
    have hlen := congrArg List.length hv
    simp at hlen
    omega
  · rw [hv] at hbi
    have hbi' := isBispecialInSeq_iff.mp hbi
    exact isBispecialInSeq_iff.mpr
      ⟨(isRightSpecial_tauInf_tau_append a ν v).mp hbi'.1,
       (isLeftSpecial_tauInf_tau_append a ν v).mp hbi'.2⟩

theorem isPalindrome_of_isBispecial :
    ∀ n : ℕ, ∀ {k : ℕ} {ω : ℕ → Fin k}, IsArnouxRauzySeq k ω →
      ∀ {u : List (Fin k)}, u.length ≤ n → IsBispecialInSeq ω u → u.Palindrome := by
  intro n
  induction n with
  | zero =>
    intro k ω _ u hlen _
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    exact List.Palindrome.nil
  | succ n ih =>
    intro k ω hω u hlen hbi
    by_cases hnil : u = []
    · subst hnil; exact List.Palindrome.nil
    · obtain ⟨a, ν, ha, hν, hfac⟩ := desubstitute_arnouxRauzySeq hω
      obtain ⟨hhead, hlast⟩ := bispecial_head_getLast_of_ne_nil hω ha hnil hbi
      have hbi_tau : IsBispecialInSeq (tauInf a ν) u :=
        (isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac u).mp hbi
      have hpair : ∀ i : ℕ, tauInf a ν i = a ∨ tauInf a ν (i + 1) = a := by
        intro i
        by_cases hia : tauInf a ν i = a
        · exact Or.inl hia
        · exact Or.inr (tauInf_ne_a_adj a ν hia).2.2
      obtain ⟨v, hv, hvlen, hvbi⟩ := decode_bispecial_tauInf hpair hnil hhead hlast hbi_tau
      have hvpal : v.Palindrome := ih hν (by omega) hvbi
      rw [hv, tau_def, List.palindrome_justinLeft_append_iff]
      exact hvpal

theorem exists_bispecial_strictly_longer :
    ∀ n : ℕ, ∀ {k : ℕ} {ω : ℕ → Fin k}, IsArnouxRauzySeq k ω →
      ∀ {v : List (Fin k)}, v.length ≤ n → IsBispecialInSeq ω v →
      ∃ u : List (Fin k), v.length < u.length ∧ IsBispecialInSeq ω u := by
  intro n
  induction n with
  | zero =>
    intro k ω hω v hlen _
    obtain ⟨a, ha, _, _, _, _⟩ := exists_unique_bispecial_letter hω
    refine ⟨[a], ?_, ha⟩
    simp only [List.length_singleton]
    omega
  | succ n ih =>
    intro k ω hω v hlen hvbi
    by_cases hnil : v = []
    · obtain ⟨a, ha, _, _, _, _⟩ := exists_unique_bispecial_letter hω
      refine ⟨[a], ?_, ha⟩
      simp [hnil]
    · obtain ⟨a, ν, ha, hν, hfac⟩ := desubstitute_arnouxRauzySeq hω
      obtain ⟨hhead, hlast⟩ := bispecial_head_getLast_of_ne_nil hω ha hnil hvbi
      have hvbi_tau : IsBispecialInSeq (tauInf a ν) v :=
        (isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac v).mp hvbi
      have hpair : ∀ i : ℕ, tauInf a ν i = a ∨ tauInf a ν (i + 1) = a := by
        intro i
        by_cases hia : tauInf a ν i = a
        · exact Or.inl hia
        · exact Or.inr (tauInf_ne_a_adj a ν hia).2.2
      obtain ⟨v₀, hv₀, hv0len, hv0bi⟩ := decode_bispecial_tauInf hpair hnil hhead hlast hvbi_tau
      obtain ⟨u₀, hu0len, hu0bi⟩ := ih hν (by omega) hv0bi
      have hu_pre : v₀ <+: u₀ :=
        leftSpecial_prefix_of_le hν hu0len.le (isBispecialInSeq_iff.mp hv0bi).2
          (isBispecialInSeq_iff.mp hu0bi).2
      have htau_pre : tau a v₀ ++ [a] <+: tau a u₀ ++ [a] :=
        (tau_append_prefix_tau_append_iff a v₀ u₀ hu0len).mpr hu_pre
      have htau_ne : tau a v₀ ++ [a] ≠ tau a u₀ ++ [a] := by
        intro heq
        have heq_len := congrArg List.length (tau_append_singleton_inj heq)
        omega
      have htau_len : (tau a v₀ ++ [a]).length < (tau a u₀ ++ [a]).length := by
        obtain ⟨q, hq⟩ := htau_pre
        have hqne : q ≠ [] := by
          intro hnilq; rw [hnilq, List.append_nil] at hq; exact htau_ne hq
        have hlen_q := congrArg List.length hq
        have hpos_q := List.length_pos_of_ne_nil hqne
        rw [List.length_append] at hlen_q
        omega
      refine ⟨tau a u₀ ++ [a], by rw [hv₀]; exact htau_len, ?_⟩
      rw [isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac]
      have hu0bi' := isBispecialInSeq_iff.mp hu0bi
      exact isBispecialInSeq_iff.mpr
        ⟨(isRightSpecial_tauInf_tau_append a ν u₀).mpr hu0bi'.1,
         (isLeftSpecial_tauInf_tau_append a ν u₀).mpr hu0bi'.2⟩

end TauDesubstitution

end Papers.mignosi_zamboni_arnoux_rauzy_words_2002
