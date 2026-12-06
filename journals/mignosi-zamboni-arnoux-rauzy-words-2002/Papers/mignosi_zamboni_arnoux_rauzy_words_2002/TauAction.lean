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

import Mathlib.Tactic.IntervalCases

/-!
# Word-Level and Infinite-Word Action of the Morphisms `τ_a`

This module establishes the local parsing and factor, extension, and recurrence correspondence
between a one-sided sequence `ω` and `tauInf a ω`.
-/

public section

namespace Papers.mignosi_zamboni_arnoux_rauzy_words_2002

open InfiniteWord

/-! ### 1. Word-Level `τ_a` Helpers -/

section TauWordHelpers

variable {α : Type*} [DecidableEq α]

theorem tau_append_singleton_head (a : α) (v : List α) :
    ∃ t : List α, tau a v ++ [a] = a :: t := by
  cases v with
  | nil => exact ⟨[], by simp⟩
  | cons b v' =>
    rw [tau_cons]
    by_cases h : b = a
    · simp [h]
    · simp [h]

theorem tau_head_of_ne_nil (a : α) {v : List α} (hv : v ≠ []) :
    ∃ t : List α, tau a v = a :: t := by
  cases v with
  | nil => contradiction
  | cons b v' =>
    rw [tau_cons]
    by_cases h : b = a
    · simp [h]
    · simp [h]

theorem tau_append_singleton_length_gt {a : α} {v : List α} (b : α) (hb : b ≠ a)
    (hv : ∃ t, v = b :: t) : v.length + 1 < (tau a v ++ [a]).length := by
  obtain ⟨t, rfl⟩ := hv
  have hle : t.length ≤ (tau a t).length := length_le_tau a t
  rw [tau_cons]
  simp only [hb, ↓reduceIte, List.cons_append, List.nil_append, List.length_append,
    List.length_cons, List.length_nil]
  omega

theorem tau_append_singleton_inj {a : α} {u v : List α}
    (h : tau a u ++ [a] = tau a v ++ [a]) : u = v :=
  tau_injective a (List.append_cancel_right h)

/-- A word `w` starting and ending with `a` and having no two consecutive non-`a` letters is of
the form `tau a v ++ [a]`. -/
theorem exists_tau_append_of_no_adj_ne {a : α} :
    ∀ n : ℕ, ∀ w : List α, w.length ≤ n →
      (∃ t, w = a :: t) → (∃ p, w = p ++ [a]) →
      (∀ i : ℕ, ∀ hi : i + 1 < w.length, w[i]'(by omega) ≠ a → w[i + 1]'hi = a) →
      ∃ v : List α, w = tau a v ++ [a] := by
  intro n
  induction n with
  | zero =>
    intro w hw ⟨t, ht⟩ _ _
    subst ht
    simp at hw
  | succ n ih =>
    intro w hw ⟨t, ht⟩ ⟨p, hp⟩ hnoadj
    cases t with
    | nil =>
      subst ht
      exact ⟨[], by simp⟩
    | cons x t' =>
      subst ht
      by_cases hxa : x = a
      · rw [hxa] at hp hw hnoadj ⊢
        have hlen : (a :: t').length ≤ n := by
          simp only [List.length_cons] at hw ⊢; omega
        have hp' : ∃ p', a :: t' = p' ++ [a] := by
          cases p with
          | nil => simp at hp
          | cons y p' =>
            simp only [List.cons_append, List.cons.injEq] at hp
            exact ⟨p', hp.2⟩
        have hnoadj' : ∀ i : ℕ, ∀ hi : i + 1 < (a :: t').length,
            (a :: t')[i]'(by omega) ≠ a → (a :: t')[i + 1]'hi = a := by
          intro i hi hne
          have hi' : (i + 1) + 1 < (a :: a :: t').length := by
            simp only [List.length_cons] at hi ⊢; omega
          exact hnoadj (i + 1) hi' hne
        obtain ⟨v, hv⟩ := ih (a :: t') hlen ⟨t', rfl⟩ hp' hnoadj'
        refine ⟨a :: v, ?_⟩
        rw [tau_cons]
        simp [hv]
      · have hxlen : t' ≠ [] := by
          intro hnil
          subst hnil
          cases p with
          | nil => simp at hp
          | cons y p' =>
            simp only [List.cons_append, List.cons.injEq] at hp
            cases p' with
            | nil => simp only [List.nil_append, List.cons.injEq, and_true] at hp; exact hxa hp.2
            | cons z p'' =>
              simp only [List.cons_append, List.cons.injEq] at hp
              have := congrArg List.length hp.2.2
              simp at this
        have hhead : t'.head hxlen = a := by
          have h1 : 1 + 1 < (a :: x :: t').length := by
            cases t' with
            | nil => contradiction
            | cons y t'' => simp
          have hget := hnoadj 1 h1 (by simpa using hxa)
          cases t' with
          | nil => contradiction
          | cons y t'' => simpa using hget
        obtain ⟨t'', ht''⟩ : ∃ t'', t' = a :: t'' := by
          cases t' with
          | nil => contradiction
          | cons y t'' => exact ⟨t'', by simp_all⟩
        subst ht''
        have hlen : (a :: t'').length ≤ n := by
          simp only [List.length_cons] at hw ⊢; omega
        have hp' : ∃ p', a :: t'' = p' ++ [a] := by
          cases p with
          | nil => simp at hp
          | cons y p' =>
            cases p' with
            | nil => simp at hp
            | cons z p'' =>
              simp only [List.cons_append, List.cons.injEq] at hp
              exact ⟨p'', hp.2.2⟩
        have hnoadj' : ∀ i : ℕ, ∀ hi : i + 1 < (a :: t'').length,
            (a :: t'')[i]'(by omega) ≠ a → (a :: t'')[i + 1]'hi = a := by
          intro i hi hne
          have hi' : (i + 2) + 1 < (a :: x :: a :: t'').length := by
            simp only [List.length_cons] at hi ⊢; omega
          exact hnoadj (i + 2) hi' hne
        obtain ⟨v, hv⟩ := ih (a :: t'') hlen ⟨t'', rfl⟩ hp' hnoadj'
        refine ⟨x :: v, ?_⟩
        rw [tau_cons]
        simp [hxa, hv]

end TauWordHelpers

/-! ### 2. Local Structure and Factor Correspondence for `tauInf` -/

section TauInfFactors

variable {α : Type*} [DecidableEq α]

theorem tauBlockIndex_tauBlockStart (a : α) (ω : ℕ → α) (n : ℕ) :
    tauBlockIndex a ω (tauBlockStart a ω n) = n := by
  have hle := tauBlockStart_le_of_tauBlockIndex a ω (tauBlockStart a ω n)
  have hlt := lt_tauBlockStart_succ_of_tauBlockIndex a ω (tauBlockStart a ω n)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : tauBlockIndex a ω (tauBlockStart a ω n) + 1 ≤ n := h
    have hmono := (tauBlockStart_strictMono a ω).monotone h1
    omega
  · have hmono := tauBlockStart_strictMono a ω h
    omega

theorem tauBlockIndex_tauBlockStart_add_one (a : α) (ω : ℕ → α) (n : ℕ) (hne : ω n ≠ a) :
    tauBlockIndex a ω (tauBlockStart a ω n + 1) = n := by
  have hle := tauBlockStart_le_of_tauBlockIndex a ω (tauBlockStart a ω n + 1)
  have hlt := lt_tauBlockStart_succ_of_tauBlockIndex a ω (tauBlockStart a ω n + 1)
  have hsucc : tauBlockStart a ω (n + 1) = tauBlockStart a ω n + 2 := by
    rw [tauBlockStart_succ]; simp [hne]
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with h | h
  · have h1 : tauBlockIndex a ω (tauBlockStart a ω n + 1) + 1 ≤ n := h
    have hmono := (tauBlockStart_strictMono a ω).monotone h1
    omega
  · have h1 : n + 1 ≤ tauBlockIndex a ω (tauBlockStart a ω n + 1) := h
    have hmono := (tauBlockStart_strictMono a ω).monotone h1
    omega

@[simp]
theorem tauInf_tauBlockStart (a : α) (ω : ℕ → α) (n : ℕ) :
    tauInf a ω (tauBlockStart a ω n) = a := by
  rw [tauInf_apply, tauBlockIndex_tauBlockStart]
  simp only [↓reduceIte]

theorem tauInf_tauBlockStart_add_one (a : α) (ω : ℕ → α) (n : ℕ) (hne : ω n ≠ a) :
    tauInf a ω (tauBlockStart a ω n + 1) = ω n := by
  rw [tauInf_apply, tauBlockIndex_tauBlockStart_add_one a ω n hne]
  have hne_s : tauBlockStart a ω n + 1 ≠ tauBlockStart a ω n := by omega
  simp only [hne_s, ↓reduceIte]

theorem tauInf_zero (a : α) (ω : ℕ → α) : tauInf a ω 0 = a := by
  simpa using tauInf_tauBlockStart a ω 0

theorem tauInf_eq_a_iff (a : α) (ω : ℕ → α) (m : ℕ) :
    tauInf a ω m = a ↔ m = tauBlockStart a ω (tauBlockIndex a ω m) := by
  rw [tauInf_apply]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · refine ⟨fun hwa => ?_, fun hm => absurd hm h⟩
    have hle := tauBlockStart_le_of_tauBlockIndex a ω m
    have hlt := lt_tauBlockStart_succ_of_tauBlockIndex a ω m
    rw [tauBlockStart_succ] at hlt
    by_cases heq : ω (tauBlockIndex a ω m) = a
    · simp only [heq, ↓reduceIte] at hlt
      omega
    · simp only [heq, ↓reduceIte] at hlt
      have hm_eq : m = tauBlockStart a ω (tauBlockIndex a ω m) + 1 := by omega
      exact absurd hwa heq

theorem tauInf_ne_a_adj (a : α) (ω : ℕ → α) {m : ℕ} (hm : tauInf a ω m ≠ a) :
    0 < m ∧ tauInf a ω (m - 1) = a ∧ tauInf a ω (m + 1) = a := by
  have hmne : m ≠ tauBlockStart a ω (tauBlockIndex a ω m) := by
    intro heq
    exact hm ((tauInf_eq_a_iff a ω m).mpr heq)
  have hle := tauBlockStart_le_of_tauBlockIndex a ω m
  have hlt := lt_tauBlockStart_succ_of_tauBlockIndex a ω m
  rw [tauBlockStart_succ] at hlt
  split_ifs at hlt with heq
  · omega
  · have hm_eq : m = tauBlockStart a ω (tauBlockIndex a ω m) + 1 := by omega
    have hm1 : m - 1 = tauBlockStart a ω (tauBlockIndex a ω m) := by omega
    have hp1 : m + 1 = tauBlockStart a ω (tauBlockIndex a ω m + 1) := by
      rw [tauBlockStart_succ]; simp [heq]; omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm1]; exact tauInf_tauBlockStart a ω _
    · rw [hp1]; exact tauInf_tauBlockStart a ω _

theorem length_tau_infSlice (a : α) (ω : ℕ → α) (i d : ℕ) :
    (tau a (infSlice ω i d)).length =
      tauBlockStart a ω (i + d) - tauBlockStart a ω i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsp : infSlice ω i (d + 1) = infSlice ω i d ++ [ω (i + d)] := by
      rw [infSlice_add, infSlice_one]
    rw [hsp, tau_append, List.length_append, ih, tau_singleton,
      show i + (d + 1) = (i + d) + 1 by omega, tauBlockStart_succ]
    have hle : tauBlockStart a ω i ≤ tauBlockStart a ω (i + d) :=
      (tauBlockStart_strictMono a ω).monotone (Nat.le_add_right i d)
    split_ifs <;> simp <;> omega

theorem infSlice_tauInf_block (a : α) (ω : ℕ → α) (i d : ℕ) :
    infSlice (tauInf a ω) (tauBlockStart a ω i) (tau a (infSlice ω i d)).length =
      tau a (infSlice ω i d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsp : infSlice ω i (d + 1) = infSlice ω i d ++ [ω (i + d)] := by
      rw [infSlice_add, infSlice_one]
    rw [hsp, tau_append, List.length_append, infSlice_add, ih,
      length_tau_infSlice,
      Nat.add_sub_cancel' ((tauBlockStart_strictMono a ω).monotone (Nat.le_add_right i d)),
      tau_singleton]
    by_cases heq : ω (i + d) = a
    · simp only [heq, ↓reduceIte, List.length_singleton, infSlice_one, tauInf_tauBlockStart]
    · simp only [heq, ↓reduceIte, List.length_cons, List.length_nil]
      rw [show (0 + 1 + 1 : ℕ) = 1 + 1 from rfl, infSlice_add, infSlice_one, infSlice_one,
        tauInf_tauBlockStart, tauInf_tauBlockStart_add_one a ω (i + d) heq]
      rfl

theorem tau_append_mem_factors_of_mem (a : α) (ω : ℕ → α) {v : List α}
    (hv : v ∈ oneSidedWordFactors ω) :
    tau a v ++ [a] ∈ oneSidedWordFactors (tauInf a ω) := by
  obtain ⟨i, hi⟩ := hv
  rw [mem_oneSidedWordFactors_iff]
  refine ⟨tauBlockStart a ω i, ?_⟩
  rw [List.length_append, List.length_singleton, infSlice_add, infSlice_one]
  have hlen : (tau a v).length = tauBlockStart a ω (i + v.length) - tauBlockStart a ω i := by
    have h := length_tau_infSlice a ω i v.length
    rwa [hi] at h
  have h1 : infSlice (tauInf a ω) (tauBlockStart a ω i) (tau a v).length = tau a v := by
    have h := infSlice_tauInf_block a ω i v.length
    rwa [hi] at h
  have hle : tauBlockStart a ω i ≤ tauBlockStart a ω (i + v.length) :=
    (tauBlockStart_strictMono a ω).monotone (Nat.le_add_right i v.length)
  rw [h1, hlen, Nat.add_sub_cancel' hle, tauInf_tauBlockStart]

private lemma infSlice_eq_of_infSlice_tauInf_aux (a : α) (ω : ℕ → α) :
    ∀ v : List α, ∀ i : ℕ,
      infSlice (tauInf a ω) (tauBlockStart a ω i) (tau a v ++ [a]).length =
        tau a v ++ [a] →
      infSlice ω i v.length = v := by
  intro v
  induction v with
  | nil =>
    intro i _
    simp
  | cons b v' ih =>
    intro i hslice
    have h1 : (tau a (b :: v') ++ [a])[1]? = some (if b = a then a else b) := by
      rw [tau_cons]
      obtain ⟨t, ht⟩ := tau_append_singleton_head a v'
      by_cases hba : b = a
      · simp [hba, ht]
      · simp [hba]
    have hlen1 : 1 < (tau a (b :: v') ++ [a]).length := by
      rw [tau_cons]
      by_cases hba : b = a
      · simp [hba]
      · simp [hba]
    have hget1 : tauInf a ω (tauBlockStart a ω i + 1) = if b = a then a else b := by
      have hg := congrArg (fun l : List α => l[1]?) hslice
      rw [List.getElem?_eq_getElem (by simpa using hlen1), getElem_infSlice, h1] at hg
      exact Option.some.inj hg
    by_cases hba : b = a
    · rw [hba] at hget1 hslice ⊢
      simp only [↓reduceIte] at hget1
      have hwa : ω i = a := by
        by_contra hne
        have := tauInf_tauBlockStart_add_one a ω i hne
        rw [this] at hget1
        exact hne hget1
      have hsucc : tauBlockStart a ω (i + 1) = tauBlockStart a ω i + 1 := by
        rw [tauBlockStart_succ]; simp [hwa]
      have hdrop : infSlice (tauInf a ω) (tauBlockStart a ω (i + 1)) (tau a v' ++ [a]).length =
          tau a v' ++ [a] := by
        have hdrop1 := congrArg (List.drop 1) hslice
        rw [infSlice_drop, ← hsucc] at hdrop1
        have hdrop2 : (tau a (a :: v') ++ [a]).drop 1 = tau a v' ++ [a] := by
          rw [tau_cons]; simp
        rw [hdrop2] at hdrop1
        have hlen_eq : (tau a (a :: v') ++ [a]).length - 1 = (tau a v' ++ [a]).length := by
          rw [tau_cons]; simp
        rwa [hlen_eq] at hdrop1
      have ihv := ih (i + 1) hdrop
      have hsp : infSlice ω i (a :: v').length =
          infSlice ω i 1 ++ infSlice ω (i + 1) v'.length := by
        simpa [Nat.add_comm 1 v'.length] using infSlice_add ω i 1 v'.length
      rw [hsp, infSlice_one, hwa, ihv]
      rfl
    · simp only [hba, ↓reduceIte] at hget1
      have hne : ω i ≠ a := by
        intro hweq
        have hsucc : tauBlockStart a ω (i + 1) = tauBlockStart a ω i + 1 := by
          rw [tauBlockStart_succ]; simp [hweq]
        rw [← hsucc, tauInf_tauBlockStart] at hget1
        exact hba hget1.symm
      have hwb : ω i = b := by
        rw [tauInf_tauBlockStart_add_one a ω i hne] at hget1
        exact hget1
      have hsucc : tauBlockStart a ω (i + 1) = tauBlockStart a ω i + 2 := by
        rw [tauBlockStart_succ]; simp [hne]
      have hdrop : infSlice (tauInf a ω) (tauBlockStart a ω (i + 1)) (tau a v' ++ [a]).length =
          tau a v' ++ [a] := by
        have hdrop2 := congrArg (List.drop 2) hslice
        rw [infSlice_drop, ← hsucc] at hdrop2
        have hdrop_rhs : (tau a (b :: v') ++ [a]).drop 2 = tau a v' ++ [a] := by
          rw [tau_cons]; simp [hba]
        rw [hdrop_rhs] at hdrop2
        have hlen_eq : (tau a (b :: v') ++ [a]).length - 2 = (tau a v' ++ [a]).length := by
          rw [tau_cons]; simp [hba]
        rwa [hlen_eq] at hdrop2
      have ihv := ih (i + 1) hdrop
      have hsp : infSlice ω i (b :: v').length =
          infSlice ω i 1 ++ infSlice ω (i + 1) v'.length := by
        simpa [Nat.add_comm 1 v'.length] using infSlice_add ω i 1 v'.length
      rw [hsp, infSlice_one, hwb, ihv]
      rfl

theorem tau_append_mem_factors_iff (a : α) (ω : ℕ → α) (v : List α) :
    tau a v ++ [a] ∈ oneSidedWordFactors (tauInf a ω) ↔ v ∈ oneSidedWordFactors ω := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨t, ht⟩ := tau_append_singleton_head a v
    have hma : tauInf a ω m = a := by
      have hg := congrArg (fun l : List α => l[0]?) hm
      have hlen : 0 < (tau a v ++ [a]).length := by rw [ht]; simp
      rw [List.getElem?_eq_getElem (by simp), getElem_infSlice] at hg
      have hg2 : (tau a v ++ [a])[0]? = some a := by rw [ht]; simp
      rw [hg2] at hg
      exact Option.some.inj hg
    rw [tauInf_eq_a_iff] at hma
    set i := tauBlockIndex a ω m
    rw [hma] at hm
    exact ⟨i, infSlice_eq_of_infSlice_tauInf_aux a ω v i hm⟩
  · exact tau_append_mem_factors_of_mem a ω

theorem rightExtensions_tauInf_tau_append (a : α) (ω : ℕ → α) (v : List α) :
    rightExtensions (tauInf a ω) (tau a v ++ [a]) = rightExtensions ω v := by
  ext b
  simp only [mem_rightExtensions_iff]
  by_cases hba : b = a
  · subst hba
    have h1 : (tau b v ++ [b]) ++ [b] = tau b (v ++ [b]) ++ [b] := by
      simp [tau_append]
    rw [h1, tau_append_mem_factors_iff]
  · have h1 : (tau a v ++ [a]) ++ [b] = tau a (v ++ [b]) := by
      simp [tau_append, hba]
    rw [h1]
    constructor
    · rintro ⟨m, hm⟩
      have hma : tauInf a ω m = a := by
        obtain ⟨t, ht⟩ := tau_head_of_ne_nil a (v := v ++ [b]) (by simp)
        have hg := congrArg (fun l : List α => l[0]?) hm
        have hlen : 0 < (tau a (v ++ [b])).length := by rw [ht]; simp
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hlen), getElem_infSlice] at hg
        have hg2 : (tau a (v ++ [b]))[0]? = some a := by rw [ht]; simp
        rw [hg2] at hg
        exact Option.some.inj hg
      rw [tauInf_eq_a_iff] at hma
      set i := tauBlockIndex a ω m
      have hlen_pos : 0 < (tau a (v ++ [b])).length := by
        obtain ⟨t, ht⟩ := tau_head_of_ne_nil a (v := v ++ [b]) (by simp)
        rw [ht]; simp
      have hlast : tauInf a ω (m + ((tau a (v ++ [b])).length - 1)) = b := by
        have hg := congrArg (fun l : List α => l[(tau a (v ++ [b])).length - 1]?) hm
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice] at hg
        have hg2 : (tau a (v ++ [b]))[(tau a (v ++ [b])).length - 1]? = some b := by
          rw [← h1, List.getElem?_eq_getElem (by simp)]
          simp
        rw [hg2] at hg
        exact Option.some.inj hg
      have hne_a : tauInf a ω (m + ((tau a (v ++ [b])).length - 1)) ≠ a := by
        rw [hlast]; exact hba
      have hadj := (tauInf_ne_a_adj a ω hne_a).2.2
      have hm_ext : infSlice (tauInf a ω) m (tau a (v ++ [b]) ++ [a]).length =
          tau a (v ++ [b]) ++ [a] := by
        rw [List.length_append, List.length_singleton, infSlice_add, infSlice_one, hm,
          ← show m + ((tau a (v ++ [b])).length - 1) + 1 = m + (tau a (v ++ [b])).length by omega,
          hadj]
      rw [hma] at hm_ext
      exact ⟨i, infSlice_eq_of_infSlice_tauInf_aux a ω (v ++ [b]) i hm_ext⟩
    · intro hv
      have hmem := tau_append_mem_factors_of_mem a ω hv
      exact mem_oneSidedWordFactors_of_isInfix (List.prefix_append _ [a]).isInfix hmem

theorem leftExtensions_tauInf_tau_append (a : α) (ω : ℕ → α) (v : List α) :
    leftExtensions (tauInf a ω) (tau a v ++ [a]) = leftExtensions ω v := by
  ext b
  simp only [mem_leftExtensions_iff]
  by_cases hba : b = a
  · subst hba
    have h1 : b :: (tau b v ++ [b]) = tau b (b :: v) ++ [b] := by
      simp [tau_cons]
    rw [h1, tau_append_mem_factors_iff]
  · constructor
    · rintro ⟨m, hm⟩
      have hne : tauInf a ω m ≠ a := by
        have hg := congrArg (fun l : List α => l[0]?) hm
        rw [List.getElem?_eq_getElem (by simp), getElem_infSlice] at hg
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hg
        rw [hg]; exact hba
      have hadj := tauInf_ne_a_adj a ω hne
      have hm1 : infSlice (tauInf a ω) (m - 1) (tau a (b :: v) ++ [a]).length =
          tau a (b :: v) ++ [a] := by
        have hlen : (tau a (b :: v) ++ [a]).length = 1 + (b :: (tau a v ++ [a])).length := by
          rw [tau_cons]; simp only [hba, ↓reduceIte, List.cons_append, List.nil_append,
            List.length_append, List.length_cons]; omega
        rw [hlen, infSlice_add, infSlice_one, hadj.2.1, Nat.sub_add_cancel hadj.1, hm]
        rw [tau_cons]; simp [hba]
      exact (tau_append_mem_factors_iff a ω (b :: v)).mp ⟨m - 1, hm1⟩
    · intro hv
      have hmem := tau_append_mem_factors_of_mem a ω hv
      have h1 : tau a (b :: v) ++ [a] = a :: (b :: (tau a v ++ [a])) := by
        rw [tau_cons]; simp [hba]
      rw [h1] at hmem
      exact mem_oneSidedWordFactors_of_isInfix (List.suffix_cons a _).isInfix hmem

theorem isRightSpecial_tauInf_tau_append (a : α) (ω : ℕ → α) (v : List α) :
    IsRightSpecial (tauInf a ω) (tau a v ++ [a]) ↔ IsRightSpecial ω v := by
  simp only [isRightSpecial_iff, ← mem_rightExtensions_iff, rightExtensions_tauInf_tau_append]

theorem isLeftSpecial_tauInf_tau_append (a : α) (ω : ℕ → α) (v : List α) :
    IsLeftSpecial (tauInf a ω) (tau a v ++ [a]) ↔ IsLeftSpecial ω v := by
  simp only [isLeftSpecial_iff, ← mem_leftExtensions_iff, leftExtensions_tauInf_tau_append]

theorem isRecurrentOneSided_tauInf (a : α) {ω : ℕ → α} (hrec : IsRecurrentOneSided ω) :
    IsRecurrentOneSided (tauInf a ω) := by
  intro u hu N
  obtain ⟨m, hm⟩ := hu
  have hm_lt : m + u.length ≤ tauBlockStart a ω (m + u.length) :=
    le_tauBlockStart a ω (m + u.length)
  have h0 := infSlice_tauInf_block a ω 0 (m + u.length)
  have hlen0 := length_tau_infSlice a ω 0 (m + u.length)
  rw [tauBlockStart_zero] at h0
  rw [tauBlockStart_zero, Nat.sub_zero, Nat.zero_add] at hlen0
  have hu_infix : u <:+: tau a (infSlice ω 0 (m + u.length)) := by
    rw [← h0, hlen0]
    refine ⟨infSlice (tauInf a ω) 0 m,
      infSlice (tauInf a ω) (m + u.length) (tauBlockStart a ω (m + u.length) - (m + u.length)), ?_⟩
    have h1 := infSlice_add (tauInf a ω) 0 m u.length
    have h2 := infSlice_add (tauInf a ω) 0 (m + u.length)
      (tauBlockStart a ω (m + u.length) - (m + u.length))
    rw [Nat.zero_add] at h1 h2
    rw [Nat.add_sub_cancel' hm_lt] at h2
    rw [h2, h1, hm]
  have hfac : infSlice ω 0 (m + u.length) ∈ oneSidedWordFactors ω := ⟨0, by simp⟩
  obtain ⟨i, hiN, hi⟩ := hrec _ hfac N
  have hslice_eq : infSlice (tauInf a ω) (tauBlockStart a ω i)
      (tau a (infSlice ω 0 (m + u.length))).length = tau a (infSlice ω 0 (m + u.length)) := by
    have h := infSlice_tauInf_block a ω i (m + u.length)
    rw [length_infSlice] at hi
    rwa [hi] at h
  rw [← hslice_eq] at hu_infix
  obtain ⟨p, q, hpq⟩ := hu_infix
  have hlen_p : p.length + u.length ≤ (infSlice (tauInf a ω) (tauBlockStart a ω i)
      (tau a (infSlice ω 0 (m + u.length))).length).length := by
    have := congrArg List.length hpq
    simp only [List.length_append] at this
    omega
  refine ⟨tauBlockStart a ω i + p.length,
    le_trans hiN (le_trans (le_tauBlockStart a ω i) (Nat.le_add_right _ _)), ?_⟩
  have hdrop := congrArg (fun l => (l.drop p.length).take u.length) hpq
  rw [List.append_assoc, List.drop_left, List.take_left] at hdrop
  rw [infSlice_drop, infSlice_take,
    min_eq_left (by rw [length_infSlice] at hlen_p; omega)] at hdrop
  exact hdrop.symm

end TauInfFactors

end Papers.mignosi_zamboni_arnoux_rauzy_words_2002
