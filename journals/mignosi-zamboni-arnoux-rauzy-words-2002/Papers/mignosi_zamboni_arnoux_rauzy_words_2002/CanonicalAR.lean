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

public import Papers.mignosi_zamboni_arnoux_rauzy_words_2002.TauAction

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Preservation of Arnoux–Rauzy Prefix Conditions and Canonical AR Sequences

This module proves that `τ_a` preserves the Arnoux–Rauzy sequence property
(`isArnouxRauzySeq_tauInf`), and constructs an explicit Arnoux–Rauzy sequence
`canonicalARSeq k hk` for every `k ≥ 2` as the fixed point of `τ_0 ∘ τ_1 ∘ ... ∘ τ_{k-1}`.
-/

public section

namespace Papers.mignosi_zamboni_arnoux_rauzy_words_2002

open InfiniteWord

/-! ### 1. Prefix AR Condition and Transfer under `tauInf` -/

section TauTransfer

/-- Prefix Arnoux–Rauzy condition up to length `N`. -/
@[nolint defsWithUnderscore]
def HasARPrefix (k N : ℕ) (ω : ℕ → Fin k) : Prop :=
  2 ≤ k ∧
    IsRecurrentOneSided ω ∧
    (∀ m ≤ N, oneSidedComplexity ω m = (k - 1) * m + 1) ∧
    (∀ m < N, rightSpecialCount ω m = 1) ∧
    (∀ m < N, leftSpecialCount ω m = 1)

theorem hasARPrefix_iff {k N : ℕ} {ω : ℕ → Fin k} :
    HasARPrefix k N ω ↔
      2 ≤ k ∧
        IsRecurrentOneSided ω ∧
        (∀ m ≤ N, oneSidedComplexity ω m = (k - 1) * m + 1) ∧
        (∀ m < N, rightSpecialCount ω m = 1) ∧
        (∀ m < N, leftSpecialCount ω m = 1) := by
  unfold HasARPrefix; rfl

theorem isArnouxRauzySeq_iff_forall_hasARPrefix (k : ℕ) (ω : ℕ → Fin k) :
    IsArnouxRauzySeq k ω ↔ ∀ N : ℕ, HasARPrefix k N ω := by
  rw [isArnouxRauzySeq_iff]
  constructor
  · rintro ⟨hk, hrec, hcomp, hrs, hls⟩ N
    exact hasARPrefix_iff.mpr
      ⟨hk, hrec, fun m _ => hcomp m, fun m _ => hrs m, fun m _ => hls m⟩
  · intro h
    refine ⟨(hasARPrefix_iff.mp (h 0)).1, (hasARPrefix_iff.mp (h 0)).2.1,
      fun m => (hasARPrefix_iff.mp (h m)).2.2.1 m le_rfl,
      fun m => (hasARPrefix_iff.mp (h (m + 1))).2.2.2.1 m (Nat.lt_succ_self m),
      fun m => (hasARPrefix_iff.mp (h (m + 1))).2.2.2.2 m (Nat.lt_succ_self m)⟩

theorem rightExtensions_eq_univ_of_hasARPrefix {k N : ℕ} {ω : ℕ → Fin k}
    (hω : HasARPrefix k N ω) {m : ℕ} (hm : m < N) {r : List (Fin k)}
    (hr : r ∈ rightSpecialFactorsOfLength ω m) :
    rightExtensions ω r = Set.univ := by
  obtain ⟨hk, _, hcomp, hrs, _⟩ := hasARPrefix_iff.mp hω
  have hstep := oneSidedComplexity_succ_eq_sum_rightSpecial_sub_one ω m
  have hcard1 : rightSpecialCount ω m = 1 := hrs m hm
  rw [rightSpecialCount_def, Set.ncard_eq_one] at hcard1
  obtain ⟨r₀, hr₀⟩ := hcard1
  have hreq : r = r₀ := by
    have : r ∈ ({r₀} : Set (List (Fin k))) := hr₀ ▸ hr
    simpa using this
  subst hreq
  have htsum : ∑' u : rightSpecialFactorsOfLength ω m, ((rightExtensions ω u.1).ncard - 1) =
      (rightExtensions ω r).ncard - 1 := by
    rw [tsum_eq_single (⟨r, hr⟩ : rightSpecialFactorsOfLength ω m)]
    intro x hx
    exfalso
    apply hx
    apply Subtype.ext
    have hmem : (x : List (Fin k)) ∈ ({r} : Set (List (Fin k))) := hr₀ ▸ x.2
    exact Set.mem_singleton_iff.mp hmem
  rw [htsum, hcomp m (le_of_lt hm), hcomp (m + 1) hm] at hstep
  have hmul : (k - 1) * (m + 1) + 1 = (k - 1) * m + 1 + (k - 1) := by ring
  rw [hmul] at hstep
  have hncard_eq : (rightExtensions ω r).ncard = k := by
    have hpos : 2 ≤ (rightExtensions ω r).ncard :=
      isRightSpecial_iff_two_le_ncard.mp (mem_rightSpecialFactorsOfLength_iff.mp hr).2
    omega
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ, Nat.card_fin, hncard_eq]) (Set.toFinite _)

theorem leftExtensions_eq_univ_of_hasARPrefix {k N : ℕ} {ω : ℕ → Fin k}
    (hω : HasARPrefix k N ω) {m : ℕ} (hm : m < N) {l : List (Fin k)}
    (hl : l ∈ leftSpecialFactorsOfLength ω m) :
    leftExtensions ω l = Set.univ := by
  obtain ⟨hk, hrec, hcomp, _, hls⟩ := hasARPrefix_iff.mp hω
  have hL0 := oneSidedLanguageOfLength_finite ω m
  have hsplit : ∀ v : List (Fin k), v ∈ oneSidedLanguageOfLength ω (m + 1) ↔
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
  have hdisj : Set.PairwiseDisjoint (↑hL0.toFinset : Set (List (Fin k)))
      (fun u => ((leftExtensions_finite ω u).toFinset).image (fun a => a :: u)) := by
    intro u₁ _ u₂ _ hne_u
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hv₁ hv₂
    obtain ⟨a₁, _, rfl⟩ := hv₁
    obtain ⟨a₂, _, h2⟩ := hv₂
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
  have hcard_ls : leftSpecialCount ω m = 1 := hls m hm
  rw [leftSpecialCount_def, Set.ncard_eq_one] at hcard_ls
  obtain ⟨l₀, hl₀⟩ := hcard_ls
  have hleq : l = l₀ := by
    have : l ∈ ({l₀} : Set (List (Fin k))) := hl₀ ▸ hl
    simpa using this
  subst hleq
  have hl_mem : l ∈ hL0.toFinset := hL0.mem_toFinset.2 (mem_leftSpecialFactorsOfLength_iff.1 hl).1
  have hother : ∀ u ∈ hL0.toFinset, u ≠ l → (leftExtensions ω u).ncard - 1 = 0 := by
    intro u hu hne_u
    have huL : u ∈ oneSidedLanguageOfLength ω m := hL0.mem_toFinset.1 hu
    have hnot : ¬ IsLeftSpecial ω u := by
      intro hsp
      have hum : u ∈ leftSpecialFactorsOfLength ω m :=
        mem_leftSpecialFactorsOfLength_iff.mpr ⟨huL, hsp⟩
      rw [hl₀] at hum
      exact hne_u (by simpa using hum)
    rw [isLeftSpecial_iff_two_le_ncard] at hnot
    omega
  have hsum_single : ∑ u ∈ hL0.toFinset, ((leftExtensions ω u).ncard - 1) =
      (leftExtensions ω l).ncard - 1 := by
    rw [← Finset.add_sum_erase hL0.toFinset _ hl_mem]
    have h0 : ∑ u ∈ hL0.toFinset.erase l, ((leftExtensions ω u).ncard - 1) = 0 :=
      Finset.sum_eq_zero fun u hu =>
        hother u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
    omega
  rw [hsum_split, hsum_single, hcomp m (le_of_lt hm), hcomp (m + 1) hm] at hcard_L1
  have hmul : (k - 1) * (m + 1) + 1 = (k - 1) * m + 1 + (k - 1) := by ring
  have hncard_eq : (leftExtensions ω l).ncard = k := by
    have hpos : 2 ≤ (leftExtensions ω l).ncard :=
      isLeftSpecial_iff_two_le_ncard.mp (mem_leftSpecialFactorsOfLength_iff.mp hl).2
    omega
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    (by rw [Set.ncard_univ, Nat.card_fin, hncard_eq]) (Set.toFinite _)

theorem decode_rightSpecial_tauInf {α : Type*} [DecidableEq α] (a : α) (ω : ℕ → α)
    {u : List α} (hne : u ≠ []) (hrs : IsRightSpecial (tauInf a ω) u) :
    (∃ v, u = tau a v ++ [a] ∧ v.length < u.length ∧ IsRightSpecial ω v) ∨
      (∃ b v, b ≠ a ∧ a :: u = tau a (b :: v) ++ [a] ∧ (b :: v).length < u.length ∧
        IsRightSpecial ω (b :: v)) := by
  have hu_rs_orig : IsRightSpecial (tauInf a ω) u := hrs
  obtain ⟨c₁, c₂, hcne, hc₁, hc₂⟩ := hrs
  have hu_last : u.getLast hne = a := by
    by_contra hne_a
    have hget_last : ∀ c, u ++ [c] ∈ oneSidedWordFactors (tauInf a ω) → c = a := by
      intro c ⟨m, hm⟩
      have hlen_u : 0 < u.length := List.length_pos_of_ne_nil hne
      have hget : tauInf a ω (m + (u.length - 1)) = u.getLast hne := by
        have hg := congrArg (fun l : List α => l[u.length - 1]?) hm
        rw [List.getElem?_eq_getElem
          (by rw [length_infSlice, List.length_append, List.length_singleton]; omega),
          getElem_infSlice] at hg
        have hg2 : (u ++ [c])[u.length - 1]? = some (u.getLast hne) := by
          rw [List.getElem?_eq_getElem (by rw [List.length_append, List.length_singleton]; omega),
            List.getElem_append_left (by omega), List.getLast_eq_getElem]
        rw [hg2] at hg
        exact Option.some.inj hg
      have hadj := (tauInf_ne_a_adj a ω (by rw [hget]; exact hne_a)).2.2
      have hget_c : tauInf a ω (m + u.length) = c := by
        have hg := congrArg (fun l : List α => l[u.length]?) hm
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp), getElem_infSlice] at hg
        simp only [List.getElem?_concat_length, Option.some.injEq] at hg
        exact hg
      rw [show m + (u.length - 1) + 1 = m + u.length by omega] at hadj
      rw [← hget_c, hadj]
    exact hcne ((hget_last c₁ hc₁).trans (hget_last c₂ hc₂).symm)
  obtain ⟨p_last, hu_last_eq⟩ : ∃ p, u = p ++ [a] :=
    ⟨u.dropLast, by rw [← hu_last, List.dropLast_append_getLast hne]⟩
  have hu_fac : u ∈ oneSidedWordFactors (tauInf a ω) :=
    mem_oneSidedWordFactors_of_isInfix (List.prefix_append u [c₁]).isInfix hc₁
  have hnoadj : ∀ w : List α, w ∈ oneSidedWordFactors (tauInf a ω) →
      ∀ i : ℕ, ∀ hi : i + 1 < w.length, w[i]'(by omega) ≠ a → w[i + 1]'hi = a := by
    intro w ⟨m, hm⟩ i hi hwi
    have hg0 := congrArg (fun l : List α => l[i]?) hm
    rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice,
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg0
    have hg1 := congrArg (fun l : List α => l[i + 1]?) hm
    rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice,
      List.getElem?_eq_getElem hi, Option.some.injEq] at hg1
    have hadj := (tauInf_ne_a_adj a ω (by rw [hg0]; exact hwi)).2.2
    rw [← hg1, show m + (i + 1) = m + i + 1 by omega]
    exact hadj
  by_cases hha : u.head hne = a
  · obtain ⟨t, ht⟩ : ∃ t, u = a :: t := by
      cases u with
      | nil => contradiction
      | cons x t => exact ⟨t, by simpa using hha⟩
    obtain ⟨v, hv⟩ := exists_tau_append_of_no_adj_ne u.length u le_rfl ⟨t, ht⟩ ⟨p_last, hu_last_eq⟩
      (hnoadj u hu_fac)
    refine Or.inl ⟨v, hv, ?_, ?_⟩
    · have := length_le_tau a v
      have hlen := congrArg List.length hv
      simp at hlen
      omega
    · rw [hv, isRightSpecial_tauInf_tau_append] at hu_rs_orig
      exact hu_rs_orig
  · set b := u.head hne
    obtain ⟨t, ht⟩ : ∃ t, u = b :: t := by
      cases u with
      | nil => contradiction
      | cons x t => exact ⟨t, rfl⟩
    have hau_fac : a :: u ∈ oneSidedWordFactors (tauInf a ω) := by
      obtain ⟨m, hm⟩ := hu_fac
      have hne_a : tauInf a ω m ≠ a := by
        have hg := congrArg (fun l : List α => l[0]?) hm
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact List.length_pos_of_ne_nil hne),
          getElem_infSlice] at hg
        rw [ht] at hg
        simpa [b] using (Option.some.inj hg).symm ▸ hha
      have hadj := tauInf_ne_a_adj a ω hne_a
      refine ⟨m - 1, ?_⟩
      rw [List.length_cons, Nat.add_comm u.length 1, infSlice_add, infSlice_one,
        hadj.2.1, Nat.sub_add_cancel hadj.1, hm]
      rfl
    have hau_rs : IsRightSpecial (tauInf a ω) (a :: u) := by
      refine ⟨c₁, c₂, hcne, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hc₁
        have hne_a : tauInf a ω m ≠ a := by
          have hg := congrArg (fun l : List α => l[0]?) hm
          rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp), getElem_infSlice] at hg
          rw [ht] at hg
          simpa [b] using (Option.some.inj hg).symm ▸ hha
        have hadj := tauInf_ne_a_adj a ω hne_a
        refine ⟨m - 1, ?_⟩
        rw [List.cons_append, List.length_cons, Nat.add_comm (u ++ [c₁]).length 1,
          infSlice_add, infSlice_one, hadj.2.1, Nat.sub_add_cancel hadj.1, hm]
        rfl
      · obtain ⟨m, hm⟩ := hc₂
        have hne_a : tauInf a ω m ≠ a := by
          have hg := congrArg (fun l : List α => l[0]?) hm
          rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp), getElem_infSlice] at hg
          rw [ht] at hg
          simpa [b] using (Option.some.inj hg).symm ▸ hha
        have hadj := tauInf_ne_a_adj a ω hne_a
        refine ⟨m - 1, ?_⟩
        rw [List.cons_append, List.length_cons, Nat.add_comm (u ++ [c₂]).length 1,
          infSlice_add, infSlice_one, hadj.2.1, Nat.sub_add_cancel hadj.1, hm]
        rfl
    have hau_last : ∃ p, a :: u = p ++ [a] :=
      ⟨a :: p_last, by rw [hu_last_eq]; rfl⟩
    obtain ⟨w, hw⟩ := exists_tau_append_of_no_adj_ne (a :: u).length (a :: u) le_rfl
      ⟨u, rfl⟩ hau_last (hnoadj (a :: u) hau_fac)
    have hw_ne : w ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hw
      rw [hnil, tau_nil, List.nil_append] at hlen
      simp [ht] at hlen
    obtain ⟨b', v, hbw⟩ : ∃ b' v, w = b' :: v := List.exists_cons_of_ne_nil hw_ne
    have hbb' : b' = b := by
      have hw' := hw
      rw [hbw, tau_cons, ht] at hw'
      by_cases hba' : b' = a
      · simp only [hba', ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at hw'
        obtain ⟨t', ht'⟩ := tau_append_singleton_head a v
        rw [ht'] at hw'
        exact absurd (List.cons.inj hw'.2).1 hha
      · simp only [hba', ↓reduceIte, List.cons_append, List.nil_append, List.cons.injEq] at hw'
        exact hw'.2.1.symm
    subst hbw hbb'
    refine Or.inr ⟨b, v, hha, hw, ?_, ?_⟩
    · have hlen := congrArg List.length hw
      have hle := length_le_tau a v
      rw [tau_cons] at hlen
      simp only [hha, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons,
        List.length_append, List.length_nil] at hlen
      simp only [List.length_cons]
      omega
    · rw [hw, isRightSpecial_tauInf_tau_append] at hau_rs
      exact hau_rs

theorem decode_leftSpecial_tauInf {α : Type*} [DecidableEq α] (a : α) (ω : ℕ → α)
    {u : List α} (hne : u ≠ []) (hls : IsLeftSpecial (tauInf a ω) u) :
    (∃ v, u = tau a v ++ [a] ∧ v.length < u.length ∧ IsLeftSpecial ω v) ∨
      (∃ b v, b ≠ a ∧ u ++ [a] = tau a (v ++ [b]) ++ [a] ∧ (v ++ [b]).length < u.length ∧
        IsLeftSpecial ω (v ++ [b])) := by
  rw [isLeftSpecial_iff] at hls
  obtain ⟨c₁, c₂, hcne, hc₁, hc₂⟩ := hls
  have hu_head : u.head hne = a := by
    by_contra hne_a
    have hget_head : ∀ c, c :: u ∈ oneSidedWordFactors (tauInf a ω) → c = a := by
      intro c ⟨m, hm⟩
      have hget : tauInf a ω (m + 1) = u.head hne := by
        have hg := congrArg (fun l : List α => l[1]?) hm
        rw [List.getElem?_eq_getElem
          (by rw [length_infSlice]; simp [List.length_pos_of_ne_nil hne]),
          getElem_infSlice] at hg
        have hg2 : (c :: u)[1]? = some (u.head hne) := by
          cases u with
          | nil => contradiction
          | cons x t => simp
        rw [hg2] at hg
        exact Option.some.inj hg
      have hadj := (tauInf_ne_a_adj a ω (by rw [hget]; exact hne_a)).2.1
      have hget_c : tauInf a ω m = c := by
        have hg := congrArg (fun l : List α => l[0]?) hm
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp), getElem_infSlice] at hg
        simpa using Option.some.inj hg
      rw [← hget_c]
      simpa using hadj
    exact hcne ((hget_head c₁ hc₁).trans (hget_head c₂ hc₂).symm)
  obtain ⟨t, ht⟩ : ∃ t, u = a :: t := by
    cases u with
    | nil => contradiction
    | cons x t => exact ⟨t, by simpa using hu_head⟩
  have hu_fac : u ∈ oneSidedWordFactors (tauInf a ω) :=
    mem_oneSidedWordFactors_of_isInfix (List.suffix_cons c₁ u).isInfix hc₁
  have hnoadj : ∀ w : List α, w ∈ oneSidedWordFactors (tauInf a ω) →
      ∀ i : ℕ, ∀ hi : i + 1 < w.length, w[i]'(by omega) ≠ a → w[i + 1]'hi = a := by
    intro w ⟨m, hm⟩ i hi hwi
    have hg0 := congrArg (fun l : List α => l[i]?) hm
    rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice,
      List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg0
    have hg1 := congrArg (fun l : List α => l[i + 1]?) hm
    rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice,
      List.getElem?_eq_getElem hi, Option.some.injEq] at hg1
    have hadj := (tauInf_ne_a_adj a ω (by rw [hg0]; exact hwi)).2.2
    rw [← hg1, show m + (i + 1) = m + i + 1 by omega]
    exact hadj
  by_cases hla : u.getLast hne = a
  · have hu_last : ∃ p, u = p ++ [a] :=
      ⟨u.dropLast, by rw [← hla, List.dropLast_append_getLast hne]⟩
    obtain ⟨v, hv⟩ := exists_tau_append_of_no_adj_ne u.length u le_rfl ⟨t, ht⟩ hu_last
      (hnoadj u hu_fac)
    refine Or.inl ⟨v, hv, ?_, ?_⟩
    · have := length_le_tau a v
      have hlen := congrArg List.length hv
      simp at hlen
      omega
    · have hu_ls : IsLeftSpecial (tauInf a ω) u :=
        isLeftSpecial_iff.mpr ⟨c₁, c₂, hcne, hc₁, hc₂⟩
      rw [hv, isLeftSpecial_tauInf_tau_append] at hu_ls
      exact hu_ls
  · set b := u.getLast hne
    have hlen_pos : 0 < u.length := List.length_pos_of_ne_nil hne
    have htail_get : ∀ (x : α) (xs : List α) (hne' : xs ≠ []),
        (x :: xs)[xs.length]? = some (xs.getLast hne') := by
      intro x xs
      induction xs generalizing x with
      | nil => intro hne'; contradiction
      | cons y ys ih =>
        intro _
        cases ys with
        | nil => simp
        | cons z zs => simpa using ih y (by simp)
    have hua_fac : u ++ [a] ∈ oneSidedWordFactors (tauInf a ω) := by
      obtain ⟨m, hm⟩ := hu_fac
      have hne_a : tauInf a ω (m + (u.length - 1)) ≠ a := by
        have hg := congrArg (fun l : List α => l[u.length - 1]?) hm
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice,
          List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hne] at hg
        simpa [b] using (Option.some.inj hg).symm ▸ hla
      have hadj := (tauInf_ne_a_adj a ω hne_a).2.2
      refine ⟨m, ?_⟩
      rw [List.length_append, List.length_singleton, infSlice_add, infSlice_one, hm,
        ← show m + (u.length - 1) + 1 = m + u.length by omega, hadj]
    have hua_ls : IsLeftSpecial (tauInf a ω) (u ++ [a]) := by
      refine isLeftSpecial_iff.mpr ⟨c₁, c₂, hcne, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := hc₁
        have hne_a : tauInf a ω (m + u.length) ≠ a := by
          have hg := congrArg (fun l : List α => l[u.length]?) hm
          rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp), getElem_infSlice,
            htail_get c₁ u hne] at hg
          simpa [b] using (Option.some.inj hg).symm ▸ hla
        have hadj := (tauInf_ne_a_adj a ω hne_a).2.2
        refine ⟨m, ?_⟩
        rw [← List.cons_append, List.length_append, List.length_singleton,
          infSlice_add, infSlice_one, hm, List.length_cons, ← Nat.add_assoc, hadj]
      · obtain ⟨m, hm⟩ := hc₂
        have hne_a : tauInf a ω (m + u.length) ≠ a := by
          have hg := congrArg (fun l : List α => l[u.length]?) hm
          rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp), getElem_infSlice,
            htail_get c₂ u hne] at hg
          simpa [b] using (Option.some.inj hg).symm ▸ hla
        have hadj := (tauInf_ne_a_adj a ω hne_a).2.2
        refine ⟨m, ?_⟩
        rw [← List.cons_append, List.length_append, List.length_singleton,
          infSlice_add, infSlice_one, hm, List.length_cons, ← Nat.add_assoc, hadj]
    have hua_head : ∃ t', u ++ [a] = a :: t' := ⟨t ++ [a], by rw [ht]; rfl⟩
    obtain ⟨w, hw⟩ := exists_tau_append_of_no_adj_ne (u ++ [a]).length (u ++ [a]) le_rfl
      hua_head ⟨u, rfl⟩ (hnoadj (u ++ [a]) hua_fac)
    have hw_ne : w ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hw
      rw [hnil, tau_nil, List.nil_append] at hlen
      simp only [List.length_append, List.length_singleton] at hlen
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
    obtain ⟨v, b', hvw⟩ : ∃ v b', w = v ++ [b'] :=
      ⟨w.dropLast, w.getLast hw_ne, (List.dropLast_append_getLast hw_ne).symm⟩
    have hbb' : b' = b := by
      have hw' := hw
      rw [hvw, tau_append, tau_singleton] at hw'
      by_cases hba' : b' = a
      · simp only [hba', ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append] at hw'
        have hlen_u := congrArg (fun l => l.dropLast.getLast?) hw'
        have hdu : (u ++ [a]).dropLast = u := List.dropLast_concat
        rw [hdu, List.getLast?_eq_some_getLast hne] at hlen_u
        have hdrop2 : (tau a v ++ [a, a]).dropLast = tau a v ++ [a] := by
          have : tau a v ++ [a, a] = (tau a v ++ [a]) ++ [a] := by simp
          rw [this, List.dropLast_concat]
        rw [hdrop2, List.getLast?_concat] at hlen_u
        exact absurd (Option.some.inj hlen_u) hla
      · simp only [hba', ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append] at hw'
        have hlen_u := congrArg (fun l => l.dropLast.getLast?) hw'
        have hdu : (u ++ [a]).dropLast = u := List.dropLast_concat
        rw [hdu, List.getLast?_eq_some_getLast hne] at hlen_u
        have hdrop2 : (tau a v ++ [a, b', a]).dropLast = tau a v ++ [a, b'] := by
          have : tau a v ++ [a, b', a] = (tau a v ++ [a, b']) ++ [a] := by simp
          rw [this, List.dropLast_concat]
        rw [hdrop2] at hlen_u
        have : (tau a v ++ [a, b']).getLast? = some b' := by
          have : tau a v ++ [a, b'] = (tau a v ++ [a]) ++ [b'] := by simp
          rw [this, List.getLast?_concat]
        rw [this] at hlen_u
        exact (Option.some.inj hlen_u).symm
    subst hvw hbb'
    refine Or.inr ⟨b, v, hla, hw, ?_, ?_⟩
    · have hlen := congrArg List.length hw
      have hle := length_le_tau a v
      rw [tau_append, tau_singleton] at hlen
      simp only [hla, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hlen
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [hw, isLeftSpecial_tauInf_tau_append] at hua_ls
      exact hua_ls

/-- Helper: comparing lengths of `tau a u ++ [a]` and `tau a v ++ [a]` via suffix comparability
of right-special factors of `ω`. -/
private lemma eq_of_tau_append_length_eq_rs {k N : ℕ} {ω : ℕ → Fin k}
    (hrs_uniq : ∀ m < N, ∀ u₁ u₂ : List (Fin k),
      u₁ ∈ rightSpecialFactorsOfLength ω m → u₂ ∈ rightSpecialFactorsOfLength ω m → u₁ = u₂)
    (a : Fin k) {u₁ u₂ : List (Fin k)}
    (hu₁ : u₁.length < N) (hu₂ : u₂.length < N)
    (hrs₁ : IsRightSpecial ω u₁) (hrs₂ : IsRightSpecial ω u₂)
    (hlen : (tau a u₁ ++ [a]).length = (tau a u₂ ++ [a]).length) :
    u₁ = u₂ := by
  have hsuf_of_le : ∀ {x y : List (Fin k)}, x.length ≤ y.length → y.length < N →
      IsRightSpecial ω x → IsRightSpecial ω y → x <:+ y := by
    intro x y hxy hyN hx hy
    have hdrop_len : (y.drop (y.length - x.length)).length = x.length := by simp; omega
    have hdrop_rs : IsRightSpecial ω (y.drop (y.length - x.length)) :=
      hy.of_isSuffix (List.drop_suffix _ _)
    have heq := hrs_uniq x.length (by omega) x (y.drop (y.length - x.length))
      (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hx⟩)
      (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨hdrop_len, hdrop_rs⟩)
    rw [heq]
    exact List.drop_suffix _ _
  rcases lt_trichotomy u₁.length u₂.length with h | heqv | h
  · exfalso
    obtain ⟨p, hp⟩ := hsuf_of_le h.le hu₂ hrs₁ hrs₂
    have hp_ne : p ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hp; subst hp; omega
    have hlen_eq : (tau a u₂ ++ [a]).length = (tau a p).length + (tau a u₁ ++ [a]).length := by
      rw [← hp, tau_append]; simp
    have hpos := length_le_tau a p
    have hpos' := List.length_pos_of_ne_nil hp_ne
    omega
  · exact hrs_uniq u₁.length hu₁ u₁ u₂
      (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hrs₁⟩)
      (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨heqv.symm, hrs₂⟩)
  · exfalso
    obtain ⟨p, hp⟩ := hsuf_of_le h.le hu₁ hrs₂ hrs₁
    have hp_ne : p ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hp; subst hp; omega
    have hlen_eq : (tau a u₁ ++ [a]).length = (tau a p).length + (tau a u₂ ++ [a]).length := by
      rw [← hp, tau_append]; simp
    have hpos := length_le_tau a p
    have hpos' := List.length_pos_of_ne_nil hp_ne
    omega

/-- Helper: `|tau a (b :: v) ++ [a]| ≠ |tau a u ++ [a]| + 1` when `b ≠ a` and both are RS in `ω`. -/
private lemma ne_tau_append_length_succ_rs {k N : ℕ} {ω : ℕ → Fin k}
    (hrs_uniq : ∀ m < N, ∀ u₁ u₂ : List (Fin k),
      u₁ ∈ rightSpecialFactorsOfLength ω m → u₂ ∈ rightSpecialFactorsOfLength ω m → u₁ = u₂)
    (a b : Fin k) (hba : b ≠ a) {u v : List (Fin k)}
    (hu : u.length < N) (hv : (b :: v).length < N)
    (hrsu : IsRightSpecial ω u) (hrsv : IsRightSpecial ω (b :: v))
    (hlen : (tau a (b :: v) ++ [a]).length = (tau a u ++ [a]).length + 1) : False := by
  have hsuf_of_le : ∀ {x y : List (Fin k)}, x.length ≤ y.length → y.length < N →
      IsRightSpecial ω x → IsRightSpecial ω y → x <:+ y := by
    intro x y hxy hyN hx hy
    have hdrop_len : (y.drop (y.length - x.length)).length = x.length := by simp; omega
    have hdrop_rs : IsRightSpecial ω (y.drop (y.length - x.length)) :=
      hy.of_isSuffix (List.drop_suffix _ _)
    have heq := hrs_uniq x.length (by omega) x (y.drop (y.length - x.length))
      (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hx⟩)
      (mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨hdrop_len, hdrop_rs⟩)
    rw [heq]
    exact List.drop_suffix _ _
  rcases le_or_gt u.length (b :: v).length with h | h
  · obtain ⟨p, hp⟩ := hsuf_of_le h hv hrsu hrsv
    have hlen_eq : (tau a (b :: v) ++ [a]).length =
        (tau a p).length + (tau a u ++ [a]).length := by
      rw [← hp, tau_append]; simp
    have hp1 : (tau a p).length = 1 := by omega
    have hple := length_le_tau a p
    cases p with
    | nil => simp at hp1
    | cons x p' =>
      cases p' with
      | cons _ _ => simp only [List.length_cons] at hple; omega
      | nil =>
        have hx : x = a := by
          by_contra hxa
          rw [tau_singleton, ite_eq_right_iff.mpr (fun he => absurd he hxa)] at hp1
          simp at hp1
        rw [hx] at hp
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hp
        exact hba hp.1.symm
  · obtain ⟨p, hp⟩ := hsuf_of_le h.le hu hrsv hrsu
    have hp_ne : p ≠ [] := by
      intro hnil; rw [hnil, List.nil_append] at hp; subst hp; omega
    have hlen_eq : (tau a u ++ [a]).length =
        (tau a p).length + (tau a (b :: v) ++ [a]).length := by
      rw [← hp, tau_append]; simp
    have hpos := length_le_tau a p
    have hpos' := List.length_pos_of_ne_nil hp_ne
    omega

/-- Helper: comparing lengths of `tau a u ++ [a]` and `tau a v ++ [a]` via prefix comparability
of left-special factors of `ω`. -/
private lemma eq_of_tau_append_length_eq_ls {k N : ℕ} {ω : ℕ → Fin k}
    (hls_uniq : ∀ m < N, ∀ u₁ u₂ : List (Fin k),
      u₁ ∈ leftSpecialFactorsOfLength ω m → u₂ ∈ leftSpecialFactorsOfLength ω m → u₁ = u₂)
    (a : Fin k) {u₁ u₂ : List (Fin k)}
    (hu₁ : u₁.length < N) (hu₂ : u₂.length < N)
    (hls₁ : IsLeftSpecial ω u₁) (hls₂ : IsLeftSpecial ω u₂)
    (hlen : (tau a u₁ ++ [a]).length = (tau a u₂ ++ [a]).length) :
    u₁ = u₂ := by
  have hpre_of_le : ∀ {x y : List (Fin k)}, x.length ≤ y.length → y.length < N →
      IsLeftSpecial ω x → IsLeftSpecial ω y → x <+: y := by
    intro x y hxy hyN hx hy
    have htake_len : (y.take x.length).length = x.length := by simp; omega
    have htake_ls : IsLeftSpecial ω (y.take x.length) :=
      hy.of_isPrefix (List.take_prefix _ _)
    have heq := hls_uniq x.length (by omega) x (y.take x.length)
      (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hx⟩)
      (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨htake_len, htake_ls⟩)
    rw [heq]
    exact List.take_prefix _ _
  rcases lt_trichotomy u₁.length u₂.length with h | heqv | h
  · exfalso
    obtain ⟨q, hq⟩ := hpre_of_le h.le hu₂ hls₁ hls₂
    have hq_ne : q ≠ [] := by
      intro hnil; rw [hnil, List.append_nil] at hq; subst hq; omega
    have hlen_eq : (tau a u₂ ++ [a]).length = (tau a u₁ ++ [a]).length + (tau a q).length := by
      rw [← hq, tau_append]; simp; omega
    have hpos := length_le_tau a q
    have hpos' := List.length_pos_of_ne_nil hq_ne
    omega
  · exact hls_uniq u₁.length hu₁ u₁ u₂
      (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hls₁⟩)
      (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨heqv.symm, hls₂⟩)
  · exfalso
    obtain ⟨q, hq⟩ := hpre_of_le h.le hu₁ hls₂ hls₁
    have hq_ne : q ≠ [] := by
      intro hnil; rw [hnil, List.append_nil] at hq; subst hq; omega
    have hlen_eq : (tau a u₁ ++ [a]).length = (tau a u₂ ++ [a]).length + (tau a q).length := by
      rw [← hq, tau_append]; simp; omega
    have hpos := length_le_tau a q
    have hpos' := List.length_pos_of_ne_nil hq_ne
    omega

/-- Helper: `|tau a (v ++ [b]) ++ [a]| ≠ |tau a u ++ [a]| + 1` when `b ≠ a` and both are LS in
`ω`. -/
private lemma ne_tau_append_length_succ_ls {k N : ℕ} {ω : ℕ → Fin k}
    (hls_uniq : ∀ m < N, ∀ u₁ u₂ : List (Fin k),
      u₁ ∈ leftSpecialFactorsOfLength ω m → u₂ ∈ leftSpecialFactorsOfLength ω m → u₁ = u₂)
    (a b : Fin k) (hba : b ≠ a) {u v : List (Fin k)}
    (hu : u.length < N) (hv : (v ++ [b]).length < N)
    (hlsu : IsLeftSpecial ω u) (hlsv : IsLeftSpecial ω (v ++ [b]))
    (hlen : (tau a (v ++ [b]) ++ [a]).length =
      (tau a u ++ [a]).length + 1) : False := by
  have hpre_of_le : ∀ {x y : List (Fin k)}, x.length ≤ y.length → y.length < N →
      IsLeftSpecial ω x → IsLeftSpecial ω y → x <+: y := by
    intro x y hxy hyN hx hy
    have htake_len : (y.take x.length).length = x.length := by simp; omega
    have htake_ls : IsLeftSpecial ω (y.take x.length) :=
      hy.of_isPrefix (List.take_prefix _ _)
    have heq := hls_uniq x.length (by omega) x (y.take x.length)
      (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨rfl, hx⟩)
      (mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨htake_len, htake_ls⟩)
    rw [heq]
    exact List.take_prefix _ _
  rcases le_or_gt u.length (v ++ [b]).length with h | h
  · obtain ⟨q, hq⟩ := hpre_of_le h hv hlsu hlsv
    have hlen_eq : (tau a (v ++ [b]) ++ [a]).length =
        (tau a u ++ [a]).length + (tau a q).length := by
      rw [← hq, tau_append]; simp; omega
    have hq1 : (tau a q).length = 1 := by omega
    have hqle := length_le_tau a q
    cases q with
    | nil => simp at hq1
    | cons x q' =>
      cases q' with
      | cons _ _ => simp only [List.length_cons] at hqle; omega
      | nil =>
        have hx : x = a := by
          by_contra hxa
          rw [tau_singleton, ite_eq_right_iff.mpr (fun he => absurd he hxa)] at hq1
          simp at hq1
        rw [hx] at hq
        have hget : (u ++ [a]).getLast? = some a := List.getLast?_concat
        rw [hq, List.getLast?_concat] at hget
        exact hba (Option.some.inj hget)
  · obtain ⟨q, hq⟩ := hpre_of_le h.le hu hlsv hlsu
    have hq_ne : q ≠ [] := by
      intro hnil; rw [hnil, List.append_nil] at hq; subst hq; omega
    have hlen_eq : (tau a u ++ [a]).length =
        (tau a (v ++ [b]) ++ [a]).length + (tau a q).length := by
      rw [← hq, tau_append]; simp; omega
    have hpos := length_le_tau a q
    have hpos' := List.length_pos_of_ne_nil hq_ne
    omega

theorem hasARPrefix_tauInf {k N : ℕ} (hN : 1 ≤ N) (a : Fin k) {ω : ℕ → Fin k}
    (hω : HasARPrefix k N ω) : HasARPrefix k (N + 1) (tauInf a ω) := by
  obtain ⟨hk, hrec, _, hrs, hls⟩ := hasARPrefix_iff.mp hω
  have hrec' : IsRecurrentOneSided (tauInf a ω) := isRecurrentOneSided_tauInf a hrec
  have hrs_uniq : ∀ m < N, ∀ u₁ u₂ : List (Fin k),
      u₁ ∈ rightSpecialFactorsOfLength ω m → u₂ ∈ rightSpecialFactorsOfLength ω m → u₁ = u₂ := by
    intro m hm u₁ u₂ hu₁ hu₂
    have hcard := hrs m hm
    rw [rightSpecialCount_def, Set.ncard_eq_one] at hcard
    obtain ⟨r, hr⟩ := hcard
    rw [hr] at hu₁ hu₂
    exact (Set.mem_singleton_iff.mp hu₁).trans (Set.mem_singleton_iff.mp hu₂).symm
  have hrs_ex : ∀ m < N, ∃ r ∈ rightSpecialFactorsOfLength ω m,
      rightExtensions ω r = Set.univ := by
    intro m hm
    have hcard := hrs m hm
    rw [rightSpecialCount_def, Set.ncard_eq_one] at hcard
    obtain ⟨r, hr⟩ := hcard
    have hrmem : r ∈ rightSpecialFactorsOfLength ω m := by rw [hr]; exact Set.mem_singleton r
    exact ⟨r, hrmem, rightExtensions_eq_univ_of_hasARPrefix hω hm hrmem⟩
  have hls_uniq : ∀ m < N, ∀ u₁ u₂ : List (Fin k),
      u₁ ∈ leftSpecialFactorsOfLength ω m → u₂ ∈ leftSpecialFactorsOfLength ω m → u₁ = u₂ := by
    intro m hm u₁ u₂ hu₁ hu₂
    have hcard := hls m hm
    rw [leftSpecialCount_def, Set.ncard_eq_one] at hcard
    obtain ⟨l, hl⟩ := hcard
    rw [hl] at hu₁ hu₂
    exact (Set.mem_singleton_iff.mp hu₁).trans (Set.mem_singleton_iff.mp hu₂).symm
  have hls_ex : ∀ m < N, ∃ l ∈ leftSpecialFactorsOfLength ω m,
      leftExtensions ω l = Set.univ := by
    intro m hm
    have hcard := hls m hm
    rw [leftSpecialCount_def, Set.ncard_eq_one] at hcard
    obtain ⟨l, hl⟩ := hcard
    have hlmem : l ∈ leftSpecialFactorsOfLength ω m := by rw [hl]; exact Set.mem_singleton l
    exact ⟨l, hlmem, leftExtensions_eq_univ_of_hasARPrefix hω hm hlmem⟩
  have hrs' : ∀ m < N + 1, rightSpecialCount (tauInf a ω) m = 1 ∧
      ∀ r ∈ rightSpecialFactorsOfLength (tauInf a ω) m,
        (rightExtensions (tauInf a ω) r).ncard = k := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have huniq : rightSpecialFactorsOfLength (tauInf a ω) 0 = {[]} := by
        ext u
        rw [mem_rightSpecialFactorsOfLength_iff_length]
        constructor
        · rintro ⟨hu, _⟩; exact List.eq_nil_of_length_eq_zero hu
        · rintro rfl
          refine ⟨rfl, ?_⟩
          obtain ⟨r0, hr0, hr0_univ⟩ := hrs_ex 0 hN
          have hr0_nil : r0 = [] := List.eq_nil_of_length_eq_zero
            (mem_rightSpecialFactorsOfLength_iff_length.mp hr0).1
          subst hr0_nil
          have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
          have hmem : ∀ c : Fin k, [a] ++ [c] ∈ oneSidedWordFactors (tauInf a ω) := by
            intro c
            have hmem' : (tau a [] ++ [a]) ++ [c] ∈ oneSidedWordFactors (tauInf a ω) := by
              rw [← mem_rightExtensions_iff, rightExtensions_tauInf_tau_append, hr0_univ]
              trivial
            simpa [tau_nil] using hmem'
          refine ⟨⟨0, by omega⟩, ⟨1, hk⟩, h01, ?_, ?_⟩
          · exact mem_oneSidedWordFactors_of_isInfix (List.suffix_cons a _).isInfix (hmem _)
          · exact mem_oneSidedWordFactors_of_isInfix (List.suffix_cons a _).isInfix (hmem _)
      refine ⟨by rw [rightSpecialCount_def, huniq, Set.ncard_singleton], ?_⟩
      intro r hr
      rw [huniq] at hr
      obtain rfl := Set.mem_singleton_iff.mp hr
      have huniv : rightExtensions (tauInf a ω) [] = Set.univ := by
        ext b
        simp only [mem_rightExtensions_iff, List.nil_append, Set.mem_univ, iff_true]
        obtain ⟨r0, hr0, hr0_univ⟩ := hrs_ex 0 hN
        have hr0_nil : r0 = [] := List.eq_nil_of_length_eq_zero
          (mem_rightSpecialFactorsOfLength_iff_length.mp hr0).1
        subst hr0_nil
        have hmem : (tau a [] ++ [a]) ++ [b] ∈ oneSidedWordFactors (tauInf a ω) := by
          rw [← mem_rightExtensions_iff, rightExtensions_tauInf_tau_append, hr0_univ]
          trivial
        simp only [tau_nil, List.nil_append, List.singleton_append] at hmem
        exact mem_oneSidedWordFactors_of_isInfix (List.suffix_cons a _).isInfix hmem
      rw [huniv, Set.ncard_univ, Nat.card_fin]
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hex : ∃ w ∈ rightSpecialFactorsOfLength (tauInf a ω) m,
          (rightExtensions (tauInf a ω) w).ncard = k := by
        have hlast : ∃ j : ℕ, j < N ∧ ∃ r ∈ rightSpecialFactorsOfLength ω j,
            m ≤ (tau a r ++ [a]).length := by
          obtain ⟨rN, hrN, _⟩ := hrs_ex (N - 1) (by omega)
          have hlen_rN : rN.length = N - 1 :=
            (mem_rightSpecialFactorsOfLength_iff_length.mp hrN).1
          have hle := length_le_tau a rN
          refine ⟨N - 1, by omega, rN, hrN, ?_⟩
          simp only [List.length_append, List.length_singleton]
          omega
        classical
        let j := Nat.find hlast
        have hj_spec := Nat.find_spec hlast
        have hjN : j < N := hj_spec.1
        obtain ⟨r, hr, hlen_ge⟩ := hj_spec.2
        have hprev : ∀ j' < j, ∀ r' ∈ rightSpecialFactorsOfLength ω j',
            (tau a r' ++ [a]).length < m := by
          intro j' hj' r' hr'
          by_contra hge
          exact Nat.find_min hlast hj' ⟨by omega, r', hr', not_lt.mp hge⟩
        by_cases heq : (tau a r ++ [a]).length = m
        · refine ⟨tau a r ++ [a], mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨heq, ?_⟩, ?_⟩
          · rw [isRightSpecial_tauInf_tau_append]
            exact (mem_rightSpecialFactorsOfLength_iff.mp hr).2
          · obtain ⟨r₀, hr₀, hr_univ⟩ := hrs_ex j hjN
            rw [rightExtensions_tauInf_tau_append, hrs_uniq j hjN r r₀ hr hr₀, hr_univ,
              Set.ncard_univ, Nat.card_fin]
        · have hlt : m < (tau a r ++ [a]).length := lt_of_le_of_ne hlen_ge (Ne.symm heq)
          have hj_pos : 1 ≤ j := by
            by_contra hj0
            have hjz : j = 0 := by omega
            have hr0 : r ∈ rightSpecialFactorsOfLength ω 0 := hjz ▸ hr
            have hrnil : r = [] := List.eq_nil_of_length_eq_zero
              (mem_rightSpecialFactorsOfLength_iff_length.mp hr0).1
            subst hrnil
            simp at hlt
            omega
          have hr_len : r.length = j := (mem_rightSpecialFactorsOfLength_iff_length.mp hr).1
          obtain ⟨r_prev, hr_prev, _⟩ := hrs_ex (j - 1) (by omega)
          have hr_prev_len : r_prev.length = j - 1 :=
            (mem_rightSpecialFactorsOfLength_iff_length.mp hr_prev).1
          have hr_tail_rs : IsRightSpecial ω r.tail :=
            (mem_rightSpecialFactorsOfLength_iff.mp hr).2.of_isSuffix (List.tail_suffix r)
          have hr_tail_mem : r.tail ∈ rightSpecialFactorsOfLength ω (j - 1) :=
            mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨by simp [hr_len], hr_tail_rs⟩
          have hr_tail_eq : r.tail = r_prev :=
            hrs_uniq (j - 1) (by omega) r.tail r_prev hr_tail_mem hr_prev
          have hr_ne : r ≠ [] := by intro hnil; simp [hnil] at hr_len; omega
          have hr_eq : r = r.head hr_ne :: r_prev := by
            rw [← hr_tail_eq]; exact (List.cons_head_tail hr_ne).symm
          have hlt_prev := hprev (j - 1) (by omega) r_prev hr_prev
          have hhead_ne : r.head hr_ne ≠ a := by
            intro hha
            have hlen_eq : (tau a r ++ [a]).length = (tau a r_prev ++ [a]).length + 1 := by
              rw [hr_eq, tau_cons]; simp [hha]
            omega
          have hlen_eq : (tau a r ++ [a]).length = (tau a r_prev ++ [a]).length + 2 := by
            rw [hr_eq, tau_cons]; simp [hhead_ne]
          have hm_eq : m = (tau a r_prev ++ [a]).length + 1 := by omega
          have hdrop_len : ((tau a r ++ [a]).drop 1).length = m := by
            simp [hlen_eq, hm_eq]
          have htau_rs : IsRightSpecial (tauInf a ω) (tau a r ++ [a]) :=
            (isRightSpecial_tauInf_tau_append a ω r).mpr
              (mem_rightSpecialFactorsOfLength_iff.mp hr).2
          have hdrop_rs : IsRightSpecial (tauInf a ω) ((tau a r ++ [a]).drop 1) :=
            htau_rs.of_isSuffix (List.drop_suffix 1 _)
          refine ⟨(tau a r ++ [a]).drop 1,
            mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨hdrop_len, hdrop_rs⟩, ?_⟩
          have hext_eq : rightExtensions (tauInf a ω) ((tau a r ++ [a]).drop 1) = Set.univ := by
            apply Set.eq_univ_of_forall
            intro c
            apply rightExtensions_subset_of_isSuffix (tauInf a ω)
              (List.drop_suffix 1 (tau a r ++ [a]))
            obtain ⟨r₀, hr₀, hr_univ⟩ := hrs_ex j hjN
            rw [rightExtensions_tauInf_tau_append, hrs_uniq j hjN r r₀ hr hr₀, hr_univ]
            trivial
          rw [hext_eq, Set.ncard_univ, Nat.card_fin]
      obtain ⟨w₀, hw₀, hw₀_card⟩ := hex
      have huniq : ∀ w ∈ rightSpecialFactorsOfLength (tauInf a ω) m, w = w₀ := by
        intro w hw
        have hw_len : w.length = m := (mem_rightSpecialFactorsOfLength_iff_length.mp hw).1
        have hw_rs : IsRightSpecial (tauInf a ω) w :=
          (mem_rightSpecialFactorsOfLength_iff.mp hw).2
        have hw0_len : w₀.length = m := (mem_rightSpecialFactorsOfLength_iff_length.mp hw₀).1
        have hw0_rs : IsRightSpecial (tauInf a ω) w₀ :=
          (mem_rightSpecialFactorsOfLength_iff.mp hw₀).2
        have hw_ne : w ≠ [] := by intro hnil; simp [hnil] at hw_len; omega
        have hw0_ne : w₀ ≠ [] := by intro hnil; simp [hnil] at hw0_len; omega
        rcases decode_rightSpecial_tauInf a ω hw_ne hw_rs with
          ⟨v, hv, hvlen, hvrs⟩ | ⟨b, v, hba, hbv, hbvlen, hbvrs⟩ <;>
        rcases decode_rightSpecial_tauInf a ω hw0_ne hw0_rs with
          ⟨v₀, hv₀, hv0len, hv0rs⟩ | ⟨b₀, v₀, hb0a, hbv₀, hbv0len, hbv0rs⟩
        · have heqv := eq_of_tau_append_length_eq_rs hrs_uniq a (by omega) (by omega) hvrs hv0rs
            (by rw [← hv, ← hv₀, hw_len, hw0_len])
          rw [hv, hv₀, heqv]
        · exfalso
          exact ne_tau_append_length_succ_rs hrs_uniq a b₀ hb0a (by omega) (by omega) hvrs hbv0rs
            (by rw [← hv, ← hbv₀, hw_len, List.length_cons, hw0_len])
        · exfalso
          exact ne_tau_append_length_succ_rs hrs_uniq a b hba (by omega) (by omega) hv0rs hbvrs
            (by rw [← hv₀, ← hbv, hw0_len, List.length_cons, hw_len])
        · have heqbv := eq_of_tau_append_length_eq_rs hrs_uniq a (by omega) (by omega) hbvrs hbv0rs
            (by rw [← hbv, ← hbv₀, List.length_cons, List.length_cons, hw_len, hw0_len])
          have heq_aw : a :: w = a :: w₀ := by rw [hbv, hbv₀, heqbv]
          exact (List.cons.inj heq_aw).2
      have hset : rightSpecialFactorsOfLength (tauInf a ω) m = {w₀} := by
        ext w; exact ⟨fun hw => huniq w hw, fun hw => hw ▸ hw₀⟩
      refine ⟨by rw [rightSpecialCount_def, hset, Set.ncard_singleton], ?_⟩
      intro r hr
      rw [hset] at hr
      obtain rfl := Set.mem_singleton_iff.mp hr
      exact hw₀_card
  have hls' : ∀ m < N + 1, leftSpecialCount (tauInf a ω) m = 1 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have huniq : leftSpecialFactorsOfLength (tauInf a ω) 0 = {[]} := by
        ext u
        rw [mem_leftSpecialFactorsOfLength_iff_length]
        constructor
        · rintro ⟨hu, _⟩; exact List.eq_nil_of_length_eq_zero hu
        · rintro rfl
          refine ⟨rfl, ?_⟩
          obtain ⟨l0, hl0, hl0_univ⟩ := hls_ex 0 hN
          have hl0_nil : l0 = [] := List.eq_nil_of_length_eq_zero
            (mem_leftSpecialFactorsOfLength_iff_length.mp hl0).1
          subst hl0_nil
          have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
          have hmem : ∀ c : Fin k, c :: [a] ∈ oneSidedWordFactors (tauInf a ω) := by
            intro c
            have hmem' : c :: (tau a [] ++ [a]) ∈ oneSidedWordFactors (tauInf a ω) := by
              rw [← mem_leftExtensions_iff, leftExtensions_tauInf_tau_append, hl0_univ]
              trivial
            simpa [tau_nil] using hmem'
          refine isLeftSpecial_iff.mpr ⟨⟨0, by omega⟩, ⟨1, hk⟩, h01, ?_, ?_⟩
          · exact mem_oneSidedWordFactors_of_isInfix ⟨[], [a], rfl⟩ (hmem _)
          · exact mem_oneSidedWordFactors_of_isInfix ⟨[], [a], rfl⟩ (hmem _)
      rw [leftSpecialCount_def, huniq, Set.ncard_singleton]
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hex : ∃ w ∈ leftSpecialFactorsOfLength (tauInf a ω) m, True := by
        have hlast : ∃ j < N, ∃ l ∈ leftSpecialFactorsOfLength ω j,
            m ≤ (tau a l ++ [a]).length := by
          obtain ⟨lN, hlN, _⟩ := hls_ex (N - 1) (by omega)
          have hlen_lN : lN.length = N - 1 :=
            (mem_leftSpecialFactorsOfLength_iff_length.mp hlN).1
          have hle := length_le_tau a lN
          refine ⟨N - 1, by omega, lN, hlN, ?_⟩
          simp only [List.length_append, List.length_singleton]
          omega
        classical
        let j := Nat.find hlast
        have hj_spec := Nat.find_spec hlast
        have hjN : j < N := hj_spec.1
        obtain ⟨l, hl, hlen_ge⟩ := hj_spec.2
        have hprev : ∀ j' < j, ∀ l' ∈ leftSpecialFactorsOfLength ω j',
            (tau a l' ++ [a]).length < m := by
          intro j' hj' l' hl'
          by_contra hge
          exact Nat.find_min hlast hj' ⟨by omega, l', hl', not_lt.mp hge⟩
        by_cases heq : (tau a l ++ [a]).length = m
        · refine ⟨tau a l ++ [a], mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨heq, ?_⟩, trivial⟩
          rw [isLeftSpecial_tauInf_tau_append]
          exact (mem_leftSpecialFactorsOfLength_iff.mp hl).2
        · have hlt : m < (tau a l ++ [a]).length := lt_of_le_of_ne hlen_ge (Ne.symm heq)
          have hj_pos : 1 ≤ j := by
            by_contra hj0
            have hjz : j = 0 := by omega
            have hl0 : l ∈ leftSpecialFactorsOfLength ω 0 := hjz ▸ hl
            have hlnil : l = [] := List.eq_nil_of_length_eq_zero
              (mem_leftSpecialFactorsOfLength_iff_length.mp hl0).1
            subst hlnil
            simp at hlt
            omega
          have hl_len : l.length = j := (mem_leftSpecialFactorsOfLength_iff_length.mp hl).1
          obtain ⟨l_prev, hl_prev, _⟩ := hls_ex (j - 1) (by omega)
          have hl_prev_len : l_prev.length = j - 1 :=
            (mem_leftSpecialFactorsOfLength_iff_length.mp hl_prev).1
          have hl_drop_ls : IsLeftSpecial ω l.dropLast :=
            (mem_leftSpecialFactorsOfLength_iff.mp hl).2.of_isPrefix (List.dropLast_prefix l)
          have hl_drop_mem : l.dropLast ∈ leftSpecialFactorsOfLength ω (j - 1) :=
            mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨by simp [hl_len], hl_drop_ls⟩
          have hl_drop_eq : l.dropLast = l_prev :=
            hls_uniq (j - 1) (by omega) l.dropLast l_prev hl_drop_mem hl_prev
          have hl_ne : l ≠ [] := by intro hnil; simp [hnil] at hl_len; omega
          have hl_eq : l = l_prev ++ [l.getLast hl_ne] := by
            rw [← hl_drop_eq]; exact (List.dropLast_append_getLast hl_ne).symm
          have hlt_prev := hprev (j - 1) (by omega) l_prev hl_prev
          have hlast_ne : l.getLast hl_ne ≠ a := by
            intro hha
            have hlen_eq : (tau a l ++ [a]).length = (tau a l_prev ++ [a]).length + 1 := by
              rw [hl_eq, tau_append, tau_singleton]; simp [hha]
            omega
          have hlen_eq : (tau a l ++ [a]).length = (tau a l_prev ++ [a]).length + 2 := by
            rw [hl_eq, tau_append, tau_singleton]; simp [hlast_ne]
          have hm_eq : m = (tau a l_prev ++ [a]).length + 1 := by omega
          have hdrop_len : ((tau a l ++ [a]).dropLast).length = m := by
            rw [List.dropLast_concat]
            have hlen_tau : (tau a l).length + 1 = (tau a l ++ [a]).length := by simp
            rw [hlen_eq] at hlen_tau
            simp only [List.length_append, List.length_singleton] at hm_eq
            omega
          have htau_ls : IsLeftSpecial (tauInf a ω) (tau a l ++ [a]) :=
            (isLeftSpecial_tauInf_tau_append a ω l).mpr
              (mem_leftSpecialFactorsOfLength_iff.mp hl).2
          have hdrop_ls : IsLeftSpecial (tauInf a ω) ((tau a l ++ [a]).dropLast) :=
            htau_ls.of_isPrefix (List.dropLast_prefix _)
          exact ⟨(tau a l ++ [a]).dropLast,
            mem_leftSpecialFactorsOfLength_iff_length.mpr ⟨hdrop_len, hdrop_ls⟩, trivial⟩
      obtain ⟨w₀, hw₀, _⟩ := hex
      have huniq : ∀ w ∈ leftSpecialFactorsOfLength (tauInf a ω) m, w = w₀ := by
        intro w hw
        have hw_len : w.length = m := (mem_leftSpecialFactorsOfLength_iff_length.mp hw).1
        have hw_ls : IsLeftSpecial (tauInf a ω) w :=
          (mem_leftSpecialFactorsOfLength_iff.mp hw).2
        have hw0_len : w₀.length = m := (mem_leftSpecialFactorsOfLength_iff_length.mp hw₀).1
        have hw0_ls : IsLeftSpecial (tauInf a ω) w₀ :=
          (mem_leftSpecialFactorsOfLength_iff.mp hw₀).2
        have hw_ne : w ≠ [] := by intro hnil; simp [hnil] at hw_len; omega
        have hw0_ne : w₀ ≠ [] := by intro hnil; simp [hnil] at hw0_len; omega
        rcases decode_leftSpecial_tauInf a ω hw_ne hw_ls with
          ⟨v, hv, hvlen, hvls⟩ | ⟨b, v, hba, hbv, hbvlen, hbvls⟩ <;>
        rcases decode_leftSpecial_tauInf a ω hw0_ne hw0_ls with
          ⟨v₀, hv₀, hv0len, hv0ls⟩ | ⟨b₀, v₀, hb0a, hbv₀, hbv0len, hbv0rs⟩
        · have heqv := eq_of_tau_append_length_eq_ls hls_uniq a (by omega) (by omega) hvls hv0ls
            (by rw [← hv, ← hv₀, hw_len, hw0_len])
          rw [hv, hv₀, heqv]
        · exfalso
          exact ne_tau_append_length_succ_ls hls_uniq a b₀ hb0a (by omega) (by omega) hvls hbv0rs
            (by rw [← hv, ← hbv₀, hw_len, List.length_append, List.length_singleton, hw0_len])
        · exfalso
          exact ne_tau_append_length_succ_ls hls_uniq a b hba (by omega) (by omega) hv0ls hbvls
            (by rw [← hv₀, ← hbv, hw0_len, List.length_append, List.length_singleton, hw_len])
        · have heqvb := eq_of_tau_append_length_eq_ls hls_uniq a (by omega) (by omega) hbvls hbv0rs
            (by rw [← hbv, ← hbv₀, List.length_append, List.length_singleton,
              List.length_append, List.length_singleton, hw_len, hw0_len])
          have heq_wa : w ++ [a] = w₀ ++ [a] := by rw [hbv, hbv₀, heqvb]
          exact List.append_cancel_right heq_wa
      have hset : leftSpecialFactorsOfLength (tauInf a ω) m = {w₀} := by
        ext w; exact ⟨fun hw => huniq w hw, fun hw => hw ▸ hw₀⟩
      rw [leftSpecialCount_def, hset, Set.ncard_singleton]
  have hcomp' : ∀ m ≤ N + 1, oneSidedComplexity (tauInf a ω) m = (k - 1) * m + 1 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < N + 1 := by omega
      have hstep := oneSidedComplexity_succ_eq_sum_rightSpecial_sub_one (tauInf a ω) m
      obtain ⟨hcnt, hext⟩ := hrs' m hm_lt
      rw [rightSpecialCount_def, Set.ncard_eq_one] at hcnt
      obtain ⟨r, hr⟩ := hcnt
      have hrmem : r ∈ rightSpecialFactorsOfLength (tauInf a ω) m := by
        rw [hr]; exact Set.mem_singleton r
      have htsum : ∑' u : rightSpecialFactorsOfLength (tauInf a ω) m,
          ((rightExtensions (tauInf a ω) u.1).ncard - 1) =
          (rightExtensions (tauInf a ω) r).ncard - 1 := by
        rw [tsum_eq_single (⟨r, hrmem⟩ : rightSpecialFactorsOfLength (tauInf a ω) m)]
        intro x hx
        exfalso
        apply hx
        apply Subtype.ext
        have hmem : (x : List (Fin k)) ∈ ({r} : Set (List (Fin k))) := hr ▸ x.2
        exact Set.mem_singleton_iff.mp hmem
      rw [htsum, hext r hrmem, ih (by omega)] at hstep
      rw [hstep]
      have : (k - 1) * (m + 1) + 1 = (k - 1) * m + 1 + (k - 1) := by ring
      omega
  exact hasARPrefix_iff.mpr ⟨hk, hrec', hcomp', fun m hm => (hrs' m hm).1, hls'⟩

theorem isArnouxRauzySeq_tauInf {k : ℕ} (a : Fin k) {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) : IsArnouxRauzySeq k (tauInf a ω) := by
  rw [isArnouxRauzySeq_iff_forall_hasARPrefix] at hω ⊢
  intro N
  have h1 := hasARPrefix_iff.mp (hasARPrefix_tauInf (by omega : 1 ≤ N + 1) a (hω (N + 1)))
  exact hasARPrefix_iff.mpr ⟨h1.1, h1.2.1, fun m hm => h1.2.2.1 m (by omega),
    fun m hm => h1.2.2.2.1 m (by omega), fun m hm => h1.2.2.2.2 m (by omega)⟩

end TauTransfer

/-! ### 2. Construction of Canonical Arnoux–Rauzy Sequences for Every `k ≥ 2` -/

section CanonicalARSeq

/-- Composition of `τ_0 ∘ τ_1 ∘ ... ∘ τ_{k-1}` on finite words over `Fin k`. -/
@[nolint defsWithUnderscore]
def phiStep (k : ℕ) : List (Fin k) → List (Fin k) :=
  (List.finRange k).foldr (fun a f w => tau a (f w)) id

theorem phiStep_append (k : ℕ) (u v : List (Fin k)) :
    phiStep k (u ++ v) = phiStep k u ++ phiStep k v := by
  unfold phiStep
  induction (List.finRange k) with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [ih, tau_append]

theorem phiStep_singleton_mem (k : ℕ) (_hk : 2 ≤ k) (a b : Fin k) :
    b ∈ phiStep k [a] := by
  suffices h : ∀ (l : List (Fin k)) (w : List (Fin k)), w ≠ [] →
      ∀ x : Fin k, (x ∈ w ∨ x ∈ l) → x ∈ l.foldr (fun c f u => tau c (f u)) id w by
    exact h (List.finRange k) [a] (by simp) b (Or.inr (List.mem_finRange b))
  intro l w hw x hx
  induction l generalizing w with
  | nil =>
    rcases hx with hx | hx
    · exact hx
    · simp at hx
  | cons c l' ih =>
    simp only [List.foldr_cons]
    have hne : l'.foldr (fun c f u => tau c (f u)) id w ≠ [] := by
      clear ih hx
      induction l' generalizing w with
      | nil => exact hw
      | cons d l'' ih'' =>
        simp only [List.foldr_cons]
        obtain ⟨t, ht⟩ := tau_head_of_ne_nil d (ih'' w hw)
        rw [ht]; simp
    have hmem_tau : ∀ y u, u ≠ [] → (y = c ∨ y ∈ u) → y ∈ tau c u := by
      intro y u hu hy
      cases u with
      | nil => contradiction
      | cons z u' =>
        rw [tau_cons]
        rcases hy with rfl | hy
        · by_cases hzc : z = y <;> simp [hzc]
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · by_cases hzc : y = c <;> simp [hzc]
          · have hrec : ∀ z' u'', z' ∈ u'' → z' ∈ tau c u'' := by
              intro z' u'' hz'
              induction u'' with
              | nil => simp at hz'
              | cons d' u''' ihu =>
                rw [tau_cons]
                simp only [List.mem_cons] at hz'
                rcases hz' with rfl | hz'
                · by_cases hdc : z' = c <;> simp [hdc]
                · simp [ihu hz']
            simp [hrec y u' hy]
    apply hmem_tau x _ hne
    rcases hx with hxw | hxc
    · exact Or.inr (ih w hw (Or.inl hxw))
    · simp only [List.mem_cons] at hxc
      rcases hxc with rfl | hxl
      · exact Or.inl rfl
      · exact Or.inr (ih w hw (Or.inr hxl))

theorem phiStep_head_zero (k : ℕ) (hk : 2 ≤ k) {w : List (Fin k)} (hw : w ≠ []) :
    ∃ t : List (Fin k), phiStep k w = ⟨0, by omega⟩ :: t := by
  unfold phiStep
  have hfr : List.finRange k = ⟨0, by omega⟩ :: (List.finRange k).tail := by
    cases h : List.finRange k with
    | nil =>
      have := congrArg List.length h
      simp at this; omega
    | cons x l =>
      have h0 : x = ⟨0, by omega⟩ := by
        have hget := congrArg (fun ll => ll[0]?) h
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange] at hget
        simpa [Fin.ext_iff] using (Option.some.inj hget).symm
      simp [h0]
  rw [hfr, List.foldr_cons]
  have hne : ((List.finRange k).tail.foldr (fun c f u => tau c (f u)) id w) ≠ [] := by
    induction (List.finRange k).tail with
    | nil => exact hw
    | cons d l' ih =>
      simp only [List.foldr_cons]
      obtain ⟨t, ht⟩ := tau_head_of_ne_nil d ih
      rw [ht]; simp
  exact tau_head_of_ne_nil ⟨0, by omega⟩ hne

theorem two_le_length_phiStep_zero (k : ℕ) (hk : 2 ≤ k) :
    2 ≤ (phiStep k [⟨0, by omega⟩]).length := by
  have h0 := phiStep_singleton_mem k hk ⟨0, by omega⟩ ⟨0, by omega⟩
  have h1 := phiStep_singleton_mem k hk ⟨0, by omega⟩ ⟨1, hk⟩
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
  cases hw : phiStep k [⟨0, by omega⟩] with
  | nil => rw [hw] at h0; simp at h0
  | cons x t =>
    cases t with
    | nil =>
      rw [hw] at h0 h1
      simp only [List.mem_singleton] at h0 h1
      exact absurd (h0.trans h1.symm) hne
    | cons y t' => simp

theorem phiStep_iter_prefix (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    (phiStep k)^[n] [⟨0, by omega⟩] <+: (phiStep k)^[n + 1] [⟨0, by omega⟩] := by
  obtain ⟨t, ht⟩ := phiStep_head_zero k hk (w := [⟨0, by omega⟩]) (by simp)
  have hstep : phiStep k [⟨0, by omega⟩] = [⟨0, by omega⟩] ++ t := by simpa using ht
  induction n with
  | zero => exact ⟨t, hstep.symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨q, hq⟩ := ih
    refine ⟨phiStep k q, ?_⟩
    rw [← hq, phiStep_append]

theorem le_length_phiStep_iter (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    n + 1 ≤ ((phiStep k)^[n] [⟨0, by omega⟩]).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpre := phiStep_iter_prefix k hk n
    obtain ⟨q, hq⟩ := hpre
    have hne : (phiStep k)^[n + 1] [⟨0, by omega⟩] ≠ (phiStep k)^[n] [⟨0, by omega⟩] := by
      clear ih hq
      induction n with
      | zero =>
        have h2 := two_le_length_phiStep_zero k hk
        intro heq
        have := congrArg List.length heq
        simp at this; omega
      | succ n ihn =>
        intro heq
        conv_lhs at heq => rw [Function.iterate_succ_apply']
        conv_rhs at heq => rw [Function.iterate_succ_apply']
        have hinj : Function.Injective (phiStep k) := by
          unfold phiStep
          induction (List.finRange k) with
          | nil => exact Function.injective_id
          | cons c l ihl =>
            simp only [List.foldr_cons]
            exact (tau_injective c).comp ihl
        exact ihn (hinj heq)
    have hq_ne : q ≠ [] := by
      intro hnil; rw [hnil, List.append_nil] at hq; exact hne hq.symm
    have hlen := congrArg List.length hq
    have := List.length_pos_of_ne_nil hq_ne
    rw [List.length_append] at hlen
    omega

/-- The canonical Arnoux–Rauzy sequence on `Fin k` (`k ≥ 2`), defined as the limit of
iterating `φ = τ_0 ∘ τ_1 ∘ ... ∘ τ_{k-1}` on `[0]`. -/
@[nolint defsWithUnderscore]
def canonicalARSeq (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : Fin k :=
  ((phiStep k)^[n] [⟨0, by omega⟩])[n]'(by have := le_length_phiStep_iter k hk n; omega)

private lemma phiStep_iter_eq_prefix_of_le (k : ℕ) (hk : 2 ≤ k) {m n : ℕ} (hmn : m ≤ n) :
    (phiStep k)^[m] [⟨0, by omega⟩] <+: (phiStep k)^[n] [⟨0, by omega⟩] := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact List.prefix_rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact List.prefix_rfl
    · exact (ih (by omega)).trans (phiStep_iter_prefix k hk n)

theorem infSlice_canonicalARSeq_phiStep_iter (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    infSlice (canonicalARSeq k hk) 0 ((phiStep k)^[m] [⟨0, by omega⟩]).length =
      (phiStep k)^[m] [⟨0, by omega⟩] := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [length_infSlice] at hi
  rw [getElem_infSlice]
  simp only [Nat.zero_add, canonicalARSeq]
  rcases le_or_gt i m with him | hmi
  · have hpre := phiStep_iter_eq_prefix_of_le k hk him
    have hlt_i : i < ((phiStep k)^[i] [⟨0, by omega⟩]).length := by
      have := le_length_phiStep_iter k hk i; omega
    exact List.IsPrefix.getElem hpre hlt_i
  · have hpre := phiStep_iter_eq_prefix_of_le k hk hmi.le
    exact (List.IsPrefix.getElem hpre hi).symm

private def phiStepInf (k : ℕ) : (ℕ → Fin k) → (ℕ → Fin k) :=
  (List.finRange k).foldr (fun a f => tauInf a ∘ f) id

private lemma phiStepInf_eq_canonicalARSeq (k : ℕ) (hk : 2 ≤ k) :
    phiStepInf k (canonicalARSeq k hk) = canonicalARSeq k hk := by
  have hprefix_fold : ∀ (l : List (Fin k)) (w : ℕ → Fin k) (v : List (Fin k)),
      infSlice w 0 v.length = v →
      infSlice (l.foldr (fun a f => tauInf a ∘ f) id w) 0
        (l.foldr (fun a f u => tau a (f u)) id v).length =
        l.foldr (fun a f u => tau a (f u)) id v := by
    intro l w v hv
    induction l with
    | nil => exact hv
    | cons a l' ih =>
      simp only [List.foldr_cons, Function.comp_apply]
      have h0 : tauBlockStart a (l'.foldr (fun a f => tauInf a ∘ f) id w) 0 = 0 :=
        tauBlockStart_zero _ _
      have hslice := infSlice_tauInf_block a (l'.foldr (fun a f => tauInf a ∘ f) id w) 0
        (l'.foldr (fun a f u => tau a (f u)) id v).length
      rw [h0, ih] at hslice
      exact hslice
  ext n
  have h1 := hprefix_fold (List.finRange k) (canonicalARSeq k hk)
    ((phiStep k)^[n] [⟨0, by omega⟩]) (infSlice_canonicalARSeq_phiStep_iter k hk n)
  change infSlice (phiStepInf k (canonicalARSeq k hk)) 0
    (phiStep k ((phiStep k)^[n] [⟨0, by omega⟩])).length =
    phiStep k ((phiStep k)^[n] [⟨0, by omega⟩]) at h1
  rw [← Function.iterate_succ_apply' (f := phiStep k) n [⟨0, by omega⟩]] at h1
  have hlen : n < ((phiStep k)^[n + 1] [⟨0, by omega⟩]).length := by
    have := le_length_phiStep_iter k hk (n + 1); omega
  have hg := congrArg (fun l : List (Fin k) => l[n]?) h1
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; exact hlen), getElem_infSlice,
    List.getElem?_eq_getElem hlen] at hg
  have h2 := Option.some.inj hg
  simp only [Nat.zero_add] at h2
  rw [h2]
  have hpre := phiStep_iter_prefix k hk n
  have hlt_n : n < ((phiStep k)^[n] [⟨0, by omega⟩]).length := by
    have := le_length_phiStep_iter k hk n; omega
  unfold canonicalARSeq
  exact congrArg Fin.val (List.IsPrefix.getElem hpre hlt_n).symm

private lemma hasARPrefix_phiStepInf {k N : ℕ} (hN : 1 ≤ N) {ω : ℕ → Fin k}
    (hω : HasARPrefix k N ω) : HasARPrefix k (N + k) (phiStepInf k ω) := by
  unfold phiStepInf
  have hlen : (List.finRange k).length = k := List.length_finRange
  suffices h : ∀ l : List (Fin k),
      HasARPrefix k (N + l.length) (l.foldr (fun a f => tauInf a ∘ f) id ω) by
    simpa [hlen] using h (List.finRange k)
  intro l
  induction l with
  | nil => simpa using hω
  | cons a l' ih =>
    simp only [List.foldr_cons, Function.comp_apply, List.length_cons]
    have h1N : 1 ≤ N + l'.length := by omega
    have hstep := hasARPrefix_tauInf h1N a ih
    simpa [Nat.add_assoc] using hstep

theorem isArnouxRauzySeq_canonicalARSeq (k : ℕ) (hk : 2 ≤ k) :
    IsArnouxRauzySeq k (canonicalARSeq k hk) := by
  rw [isArnouxRauzySeq_iff_forall_hasARPrefix]
  have hrec : IsRecurrentOneSided (canonicalARSeq k hk) := by
    intro u hu N
    obtain ⟨m, hm⟩ := hu
    let r := m + u.length
    have hle_r : m + u.length ≤ ((phiStep k)^[r] [⟨0, by omega⟩]).length := by
      have := le_length_phiStep_iter k hk r; omega
    have hu_in_r : u <:+: (phiStep k)^[r] [⟨0, by omega⟩] := by
      rw [← infSlice_canonicalARSeq_phiStep_iter k hk r]
      refine ⟨infSlice (canonicalARSeq k hk) 0 m,
        infSlice (canonicalARSeq k hk) (m + u.length)
          (((phiStep k)^[r] [⟨0, by omega⟩]).length - (m + u.length)), ?_⟩
      have h1 := infSlice_add (canonicalARSeq k hk) 0 m u.length
      have h2 := infSlice_add (canonicalARSeq k hk) 0 (m + u.length)
        (((phiStep k)^[r] [⟨0, by omega⟩]).length - (m + u.length))
      rw [Nat.zero_add] at h1 h2
      rw [Nat.add_sub_cancel' hle_r] at h2
      rw [h2, h1, hm]
    have hmem_iter : ∀ b : Fin k, (phiStep k)^[r] [⟨0, by omega⟩] <:+:
        (phiStep k)^[r + 1] [b] := by
      intro b
      rw [Function.iterate_succ_apply]
      have h0_mem : (⟨0, by omega⟩ : Fin k) ∈ phiStep k [b] :=
        phiStep_singleton_mem k hk b ⟨0, by omega⟩
      obtain ⟨p, q, hpq⟩ := List.append_of_mem h0_mem
      have hsub : [⟨0, by omega⟩] <:+: phiStep k [b] := ⟨p, q, by simpa using hpq.symm⟩
      clear hpq h0_mem p q
      have hiter_infix : ∀ (t : ℕ) (x y : List (Fin k)), x <:+: y →
          (phiStep k)^[t] x <:+: (phiStep k)^[t] y := by
        intro t
        induction t with
        | zero => intro _ _ h; exact h
        | succ t iht =>
          intro x y hxy
          obtain ⟨p, q, hpq⟩ := iht x y hxy
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hpq,
            phiStep_append, phiStep_append]
          exact ⟨phiStep k p, phiStep k q, rfl⟩
      exact hiter_infix r _ _ hsub
    have hinf_eq : ∀ t : ℕ, (phiStepInf k)^[t] (canonicalARSeq k hk) = canonicalARSeq k hk := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht => rw [Function.iterate_succ_apply', iht, phiStepInf_eq_canonicalARSeq]
    have hfold_occ : ∀ (l : List (Fin k)) (w : ℕ → Fin k) (p : ℕ) (v : List (Fin k)),
        infSlice w p v.length = v →
        ∃ q ≥ p, infSlice (l.foldr (fun a f => tauInf a ∘ f) id w) q
          (l.foldr (fun a f u => tau a (f u)) id v).length =
          l.foldr (fun a f u => tau a (f u)) id v := by
      intro l
      induction l with
      | nil => intro w p v hv; exact ⟨p, le_rfl, hv⟩
      | cons a l' ih =>
        intro w p v hv
        obtain ⟨q, hqp, hq⟩ := ih w p v hv
        set w' := l'.foldr (fun a f => tauInf a ∘ f) id w
        set v' := l'.foldr (fun a f u => tau a (f u)) id v
        have hlen_q : q ≤ tauBlockStart a w' q := le_tauBlockStart a w' q
        have hslice : infSlice (tauInf a w') (tauBlockStart a w' q) (tau a v').length =
            tau a v' := by
          have h := infSlice_tauInf_block a w' q v'.length
          rwa [← hq]
        exact ⟨tauBlockStart a w' q, le_trans hqp hlen_q, hslice⟩
    have hiter_occ : ∀ (t : ℕ) (w : ℕ → Fin k) (j : ℕ),
        ∃ p ≥ j, infSlice ((phiStepInf k)^[t] w) p ((phiStep k)^[t] [w j]).length =
          (phiStep k)^[t] [w j] := by
      intro t
      induction t with
      | zero => intro w j; exact ⟨j, le_rfl, by simp⟩
      | succ t iht =>
        intro w j
        obtain ⟨p, hpj, hp⟩ := iht w j
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨q, hqp, hq⟩ := hfold_occ (List.finRange k) ((phiStepInf k)^[t] w) p
          ((phiStep k)^[t] [w j]) hp
        exact ⟨q, le_trans hpj hqp, hq⟩
    obtain ⟨p, hpN, hp⟩ := hiter_occ (r + 1) (canonicalARSeq k hk) N
    rw [hinf_eq (r + 1)] at hp
    have hu_in_w : u <:+: infSlice (canonicalARSeq k hk) p
        ((phiStep k)^[r + 1] [canonicalARSeq k hk N]).length := by
      rw [hp]
      exact hu_in_r.trans (hmem_iter (canonicalARSeq k hk N))
    obtain ⟨pre, post, hpreq⟩ := hu_in_w
    have hlen_pre : pre.length + u.length ≤ (infSlice (canonicalARSeq k hk) p
        ((phiStep k)^[r + 1] [canonicalARSeq k hk N]).length).length := by
      have := congrArg List.length hpreq
      simp only [List.length_append] at this
      omega
    refine ⟨p + pre.length, le_trans hpN (Nat.le_add_right _ _), ?_⟩
    have hdrop := congrArg (fun l => (l.drop pre.length).take u.length) hpreq
    rw [List.append_assoc, List.drop_left, List.take_left] at hdrop
    rw [infSlice_drop, infSlice_take,
      min_eq_left (by rw [length_infSlice] at hlen_pre; omega)] at hdrop
    exact hdrop.symm
  have hletter : ∀ b : Fin k, [b] ∈ oneSidedWordFactors (canonicalARSeq k hk) := by
    intro b
    have h1 : infSlice (canonicalARSeq k hk) 0 (phiStep k [⟨0, by omega⟩]).length =
        phiStep k [⟨0, by omega⟩] := by
      simpa using infSlice_canonicalARSeq_phiStep_iter k hk 1
    have hmem_b : b ∈ phiStep k [⟨0, by omega⟩] :=
      phiStep_singleton_mem k hk ⟨0, by omega⟩ b
    have hinf_b : [b] <:+: phiStep k [⟨0, by omega⟩] := by
      obtain ⟨p, q, hpq⟩ := List.append_of_mem hmem_b
      exact ⟨p, q, by simpa using hpq.symm⟩
    rw [← h1] at hinf_b
    exact mem_oneSidedWordFactors_of_isInfix hinf_b ⟨0, by simp⟩
  have hbase : HasARPrefix k 1 (canonicalARSeq k hk) := by
    refine hasARPrefix_iff.mpr ⟨hk, hrec, ?_, ?_, ?_⟩
    · intro m hm
      interval_cases m
      · simp
      · have hlang : oneSidedLanguageOfLength (canonicalARSeq k hk) 1 =
            Set.range (fun b : Fin k => [b]) := by
          ext u
          rw [mem_oneSidedLanguageOfLength_iff]
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨canonicalARSeq k hk i, by simp⟩
          · rintro ⟨b, rfl⟩
            obtain ⟨i, hi⟩ := hletter b
            exact ⟨i, by simpa using hi⟩
        rw [oneSidedComplexity, hlang, Set.ncard_range_of_injective (fun a b h => by simpa using h),
          Nat.card_fin]
        omega
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      have huniq : rightSpecialFactorsOfLength (canonicalARSeq k hk) 0 = {[]} := by
        ext u
        rw [mem_rightSpecialFactorsOfLength_iff_length]
        constructor
        · rintro ⟨hu, _⟩; exact List.eq_nil_of_length_eq_zero hu
        · rintro rfl
          exact ⟨rfl, ⟨⟨0, by omega⟩, ⟨1, hk⟩, by simp [Fin.ext_iff], hletter _, hletter _⟩⟩
      rw [rightSpecialCount_def, huniq, Set.ncard_singleton]
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      have huniq : leftSpecialFactorsOfLength (canonicalARSeq k hk) 0 = {[]} := by
        ext u
        rw [mem_leftSpecialFactorsOfLength_iff_length]
        constructor
        · rintro ⟨hu, _⟩; exact List.eq_nil_of_length_eq_zero hu
        · rintro rfl
          refine ⟨rfl, isLeftSpecial_iff.mpr
            ⟨⟨0, by omega⟩, ⟨1, hk⟩, by simp [Fin.ext_iff], hletter _, hletter _⟩⟩
      rw [leftSpecialCount_def, huniq, Set.ncard_singleton]
  have hmul : ∀ M : ℕ, HasARPrefix k (1 + M * k) (canonicalARSeq k hk) := by
    intro M
    induction M with
    | zero => simpa using hbase
    | succ M ih =>
      have hstep := hasARPrefix_phiStepInf (by omega : 1 ≤ 1 + M * k) ih
      rw [phiStepInf_eq_canonicalARSeq] at hstep
      simpa [Nat.succ_mul, Nat.add_assoc] using hstep
  intro N
  have hN := hasARPrefix_iff.mp (hmul N)
  have hle : N ≤ 1 + N * k := by nlinarith
  exact hasARPrefix_iff.mpr ⟨hN.1, hN.2.1, fun m hm => hN.2.2.1 m (le_trans hm hle),
    fun m hm => hN.2.2.2.1 m (lt_of_lt_of_le hm hle),
    fun m hm => hN.2.2.2.2 m (lt_of_lt_of_le hm hle)⟩

end CanonicalARSeq

end Papers.mignosi_zamboni_arnoux_rauzy_words_2002
