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

public import Papers.mignosi_zamboni_arnoux_rauzy_words_2002.Desubstitution

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right-Special and Bispecial Factors of `AR` (Lemmas 1–3, Corollaries 1–3)

This module proves:
* **Lemma 1** (`lemma1`, `main.tex:71`): every right-special factor of `AR(k)` is right-special
  in some Arnoux–Rauzy sequence `ω ∈ AR_∞(k)` (and has all `k` right extensions in `ω`).
* **Corollary 1** (`corollary1`, `main.tex:87-90`): `|AR_n| = |AR_{n-1}| + (k - 1) r(n - 1)`
  for `n ≥ 1`.
* **Lemma 2 Counterexample & Sharp Repair** (`lemma2_counterexample`, `lemma2_sharp`,
  `main.tex:94`): the literal extension condition `IsBispecialLiteralInAR` does not ensure that
  `u` is bispecial in a single AR sequence (counterexample `[0, 1]`), while having two distinct
  right-special left extensions `a :: u, b :: u ∈ RightSpecialARWordsOfLength` is exact.
* **Lemma 3** (`lemma3`, `main.tex:98`): if `u` is bispecial in some AR sequence, then for each
  `a : Fin k` there is `ω ∈ AR_∞(k)` in which `u` is bispecial and `a :: u` is right-special.
* **Corollary 2** (`corollary2`, `main.tex:102-105`): `r(n) = r(n - 1) + (k - 1) b(n - 1)`
  for `n ≥ 1`.
* **Corollary 3** (`corollary3`, `main.tex:114-117`): closed-form sum formula for `|AR_n|` in
  terms of `b(i)` for `n ≥ 1`.
-/

public section

namespace Papers.mignosi_zamboni_arnoux_rauzy_words_2002

open InfiniteWord

/-! ### 1. Lemma 1 and Alternating / Constant Word Helpers -/

section Lemma1Section

private lemma replicate_isRightSpecial {k : ℕ} (hk : 2 ≤ k) (d : Fin k) :
    ∀ m : ℕ, ∃ ω ∈ ArnouxRauzySeqs k, IsRightSpecial ω (List.replicate m d) := by
  intro m
  induction m with
  | zero =>
    have hω := isArnouxRauzySeq_canonicalARSeq k hk
    refine ⟨canonicalARSeq k hk, mem_arnouxRauzySeqs_iff.mpr hω, ?_⟩
    exact (isBispecialInSeq_iff.mp (isBispecialInSeq_nil hω)).1
  | succ m ih =>
    obtain ⟨ν, hν, hrs⟩ := ih
    refine ⟨tauInf d ν,
      mem_arnouxRauzySeqs_iff.mpr (isArnouxRauzySeq_tauInf d (mem_arnouxRauzySeqs_iff.mp hν)), ?_⟩
    have hrep : tau d (List.replicate m d) ++ [d] = List.replicate (m + 1) d := by
      have htau_rep : ∀ t : ℕ, tau d (List.replicate t d) = List.replicate t d := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [List.replicate_succ, tau_cons]
          simp only [↓reduceIte, iht]
          rfl
      rw [htau_rep, List.replicate_succ']
    rw [← hrep, isRightSpecial_tauInf_tau_append]
    exact hrs

private lemma alternating_suffix_of_tau_replicate {α : Type*} [DecidableEq α]
    (z w : α) (hzw : z ≠ w) :
    ∀ m : ℕ, ∀ u : List α, ∀ hne : u ≠ [], u.length ≤ m → u.getLast hne = z →
      (∀ i : ℕ, ∀ hi : i + 1 < u.length,
        (u[i]'(by omega) = z ∧ u[i + 1]'hi = w) ∨
          (u[i]'(by omega) = w ∧ u[i + 1]'hi = z)) →
      u <:+ tau z (List.replicate m w) ++ [z] := by
  have hlen : ∀ m : ℕ, (tau z (List.replicate m w) ++ [z]).length = 2 * m + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, tau_cons, ite_eq_right_iff.mpr (fun he => absurd he.symm hzw)]
      simp only [List.cons_append, List.nil_append, List.length_cons] at ih ⊢
      omega
  have hchar : ∀ m : ℕ, ∀ j : ℕ, ∀ hj : j < (tau z (List.replicate m w) ++ [z]).length,
      (tau z (List.replicate m w) ++ [z])[j]'hj = if j % 2 = 0 then z else w := by
    intro m
    induction m with
    | zero =>
      intro j hj
      simp only [List.replicate_zero, tau_nil, List.nil_append, List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp
    | succ m ih =>
      intro j hj
      have hre : tau z (List.replicate (m + 1) w) ++ [z] =
          z :: w :: (tau z (List.replicate m w) ++ [z]) := by
        rw [List.replicate_succ, tau_cons, ite_eq_right_iff.mpr (fun he => absurd he.symm hzw)]
        rfl
      revert hj
      rw [hre]
      intro hj
      rcases j with _ | _ | j
      · simp
      · simp
      · have hj' : j < (tau z (List.replicate m w) ++ [z]).length := by
          simp only [List.length_cons] at hj
          exact Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)
        have hmod : (j + 2) % 2 = j % 2 := by omega
        simpa [hmod] using ih j hj'
  intro m u hne hlen_u hlast halt
  have hparity_rev : ∀ d : ℕ, ∀ _hd : d < u.length,
      u[u.length - 1 - d]'(by omega) = if d % 2 = 0 then z else w := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.zero_mod, ↓reduceIte, ← List.getLast_eq_getElem hne]
      exact hlast
    | succ d ihd =>
      intro hd
      have hd0 : d < u.length := by omega
      have ih_val := ihd hd0
      have hi : u.length - 1 - (d + 1) + 1 < u.length := by omega
      have hidx : u.length - 1 - (d + 1) + 1 = u.length - 1 - d := by omega
      rcases halt (u.length - 1 - (d + 1)) hi with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [hidx] at h1
        have heqw : w = if d % 2 = 0 then z else w := h1.symm.trans ih_val
        split_ifs at heqw with heven
        · exact absurd heqw.symm hzw
        · have hodd : (d + 1) % 2 = 0 := by omega
          simp [hodd, h0]
      · simp only [hidx] at h1
        have heqz : z = if d % 2 = 0 then z else w := h1.symm.trans ih_val
        split_ifs at heqz with heven
        · have hodd : (d + 1) % 2 ≠ 0 := by omega
          simp [hodd, h0]
        · exact absurd heqz hzw
  let L := tau z (List.replicate m w) ++ [z]
  have hL_len : L.length = 2 * m + 1 := hlen m
  have huL : u.length ≤ L.length := by omega
  have hsuf_eq : L.drop (L.length - u.length) = u := by
    refine List.ext_getElem (by rw [List.length_drop]; omega) fun i hi _ => ?_
    rw [List.length_drop] at hi
    rw [List.getElem_drop]
    have hidxL : L.length - u.length + i < L.length := by omega
    have hpar_L : L[L.length - u.length + i]'hidxL =
        if (L.length - 1 - (L.length - u.length + i)) % 2 = 0 then z else w := by
      change (tau z (List.replicate m w) ++ [z])[L.length - u.length + i]'_ = _
      rw [hchar m (L.length - u.length + i) hidxL]
      have hmod : (L.length - u.length + i) % 2 = 0 ↔
          (L.length - 1 - (L.length - u.length + i)) % 2 = 0 := by omega
      split_ifs with h1 h2 <;> simp_all
    have hd : L.length - 1 - (L.length - u.length + i) < u.length := by omega
    have hidx_eq : u.length - 1 - (L.length - 1 - (L.length - u.length + i)) = i := by omega
    rw [hpar_L]
    have hp := hparity_rev (L.length - 1 - (L.length - u.length + i)) hd
    simp only [hidx_eq] at hp
    exact hp.symm
  rw [← hsuf_eq]
  exact List.drop_suffix (L.length - u.length) L

private lemma all_length_two_contain_of_isArnouxRauzySeq {k : ℕ} {ω : ℕ → Fin k}
    (hω : IsArnouxRauzySeq k ω) {a : Fin k} (ha : IsBispecialInSeq ω [a])
    {w : List (Fin k)} (hw : w ∈ oneSidedWordFactors ω) :
    ∀ i : ℕ, ∀ hi : i + 1 < w.length, w[i]'(by omega) = a ∨ w[i + 1]'hi = a := by
  obtain ⟨a₀, ha₀, _, _, huniq, hpair⟩ := exists_unique_bispecial_letter hω
  have haeq : a = a₀ := huniq a ha
  subst haeq
  intro i hi
  by_cases hia : w[i]'(by omega) = a
  · exact Or.inl hia
  · exact Or.inr (no_adj_ne_of_all_length_two hpair hw i hi hia)

private lemma mem_ar_tau_drop {k : ℕ} (a : Fin k) {ω : ℕ → Fin k} (hω : IsArnouxRauzySeq k ω)
    {a₀ : Fin k} (ha₀ : IsBispecialInSeq ω [a₀]) (ha : a = a₀)
    {u : List (Fin k)} (hhead : ∃ t, u = a :: t) (hlast : ∃ p, u = p ++ [a])
    (hu : u ∈ oneSidedWordFactors ω) :
    ∃ ν ∈ ArnouxRauzySeqs k, ∃ v : List (Fin k),
      u = tau a v ++ [a] ∧ v ∈ oneSidedWordFactors ν := by
  subst ha
  obtain ⟨b, ν, hb, hν, hfac⟩ := desubstitute_arnouxRauzySeq hω
  obtain ⟨a', _, _, _, huniq, _⟩ := exists_unique_bispecial_letter hω
  have hba : b = a := (huniq b hb).trans (huniq a ha₀).symm
  subst hba
  have hu_tau : u ∈ oneSidedWordFactors (tauInf b ν) := by rwa [← hfac]
  have hpair : ∀ i : ℕ, tauInf b ν i = b ∨ tauInf b ν (i + 1) = b := fun i => by
    by_cases h : tauInf b ν i = b
    · exact Or.inl h
    · exact Or.inr (tauInf_ne_a_adj b ν h).2.2
  obtain ⟨v, hv⟩ := exists_tau_append_of_no_adj_ne u.length u le_rfl hhead hlast
    (no_adj_ne_of_all_length_two hpair hu_tau)
  rw [hv, tau_append_mem_factors_iff] at hu_tau
  exact ⟨ν, mem_arnouxRauzySeqs_iff.mpr hν, v, hv, hu_tau⟩

/-- **Lemma 1** (`main.tex:71`): If `u ∈ AR(k)` has two distinct right extensions `u ++ [b]` and
`u ++ [c]` in `AR(k)`, then there exists an Arnoux–Rauzy sequence `ω ∈ AR_∞(k)` in which `u` is
right-special and every `u ++ [x]` (`x : Fin k`) is a factor of `ω`. -/
theorem lemma1 {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, ∀ u : List (Fin k), u.length ≤ n →
      u ∈ ArnouxRauzyWords k →
      ∀ b c : Fin k, b ≠ c →
      u ++ [b] ∈ ArnouxRauzyWords k → u ++ [c] ∈ ArnouxRauzyWords k →
      ∃ ω ∈ ArnouxRauzySeqs k,
        IsRightSpecial ω u ∧ ∀ x : Fin k, u ++ [x] ∈ oneSidedWordFactors ω := by
  have hfin : ∀ ω ∈ ArnouxRauzySeqs k, ∀ u : List (Fin k), IsRightSpecial ω u →
      ∀ x : Fin k, u ++ [x] ∈ oneSidedWordFactors ω := by
    intro ω hω u hrs x
    have hmem : x ∈ rightExtensions ω u :=
      (rightExtensions_eq_univ_of_isRightSpecial (mem_arnouxRauzySeqs_iff.mp hω) hrs) ▸
        Set.mem_univ x
    exact mem_rightExtensions_iff.mp hmem
  intro n
  induction n with
  | zero =>
    intro u hlen _ b c _ _ _
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    have hω := isArnouxRauzySeq_canonicalARSeq k hk
    have hω_mem := mem_arnouxRauzySeqs_iff.mpr hω
    have hrs := (isBispecialInSeq_iff.mp (isBispecialInSeq_nil hω)).1
    exact ⟨canonicalARSeq k hk, hω_mem, hrs, hfin _ hω_mem [] hrs⟩
  | succ n ih =>
    intro u hlen hu b c hbc hub huc
    rcases Nat.lt_trichotomy u.length 1 with hlt1 | heq1 | hgt1
    · have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu0
      have hω := isArnouxRauzySeq_canonicalARSeq k hk
      have hω_mem := mem_arnouxRauzySeqs_iff.mpr hω
      have hrs := (isBispecialInSeq_iff.mp (isBispecialInSeq_nil hω)).1
      exact ⟨canonicalARSeq k hk, hω_mem, hrs, hfin _ hω_mem [] hrs⟩
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp heq1
      have hν := isArnouxRauzySeq_canonicalARSeq k hk
      have hω := isArnouxRauzySeq_tauInf a hν
      have hω_mem := mem_arnouxRauzySeqs_iff.mpr hω
      have hrs0 := (isBispecialInSeq_iff.mp (isBispecialInSeq_nil hν)).1
      have hrsa : IsRightSpecial (tauInf a (canonicalARSeq k hk)) [a] := by
        simpa [tau_nil] using (isRightSpecial_tauInf_tau_append a (canonicalARSeq k hk) []).mpr hrs0
      exact ⟨tauInf a (canonicalARSeq k hk), hω_mem, hrsa, hfin _ hω_mem [a] hrsa⟩
    · have hne : u ≠ [] := by intro hnil; simp [hnil] at hgt1
      by_cases hconst : ∃ d : Fin k, ∀ x ∈ u, x = d
      · obtain ⟨d, hd⟩ := hconst
        have hrep : u = List.replicate u.length d := List.eq_replicate_iff.mpr ⟨rfl, hd⟩
        obtain ⟨ω, hω, hrs⟩ := replicate_isRightSpecial hk d u.length
        rw [← hrep] at hrs
        exact ⟨ω, hω, hrs, hfin ω hω u hrs⟩
      · by_cases halt : ∃ d e : Fin k, d ≠ e ∧
            ∀ i : ℕ, ∀ hi : i + 1 < u.length,
              (u[i]'(by omega) = d ∧ u[i + 1]'hi = e) ∨
                (u[i]'(by omega) = e ∧ u[i + 1]'hi = d)
        · obtain ⟨d, e, hde, halt_spec⟩ := halt
          set z := u.getLast hne
          have hz_mem : z ∈ u := List.getLast_mem hne
          have hlen_ge2 : 2 ≤ u.length := hgt1
          have hz_eq : z = d ∨ z = e := by
            have hidx : u.length - 2 + 1 < u.length := by omega
            have hidx_eq : u.length - 2 + 1 = u.length - 1 := by omega
            have hl := List.getLast_eq_getElem hne
            rcases halt_spec (u.length - 2) hidx with ⟨_, h1⟩ | ⟨_, h1⟩
            · simp only [hidx_eq] at h1
              exact Or.inr (hl.trans h1)
            · simp only [hidx_eq] at h1
              exact Or.inl (hl.trans h1)
          rcases hz_eq with hzd | hze
          · obtain ⟨ν, hν, hrs_ν⟩ := replicate_isRightSpecial hk e u.length
            have hω := isArnouxRauzySeq_tauInf d (mem_arnouxRauzySeqs_iff.mp hν)
            have hω_mem := mem_arnouxRauzySeqs_iff.mpr hω
            have htau_rs : IsRightSpecial (tauInf d ν) (tau d (List.replicate u.length e) ++ [d]) :=
              (isRightSpecial_tauInf_tau_append d ν _).mpr hrs_ν
            have hsuf : u <:+ tau d (List.replicate u.length e) ++ [d] :=
              alternating_suffix_of_tau_replicate d e hde u.length u hne le_rfl hzd halt_spec
            have hurs : IsRightSpecial (tauInf d ν) u := htau_rs.of_isSuffix hsuf
            exact ⟨tauInf d ν, hω_mem, hurs, hfin _ hω_mem u hurs⟩
          · obtain ⟨ν, hν, hrs_ν⟩ := replicate_isRightSpecial hk d u.length
            have hω := isArnouxRauzySeq_tauInf e (mem_arnouxRauzySeqs_iff.mp hν)
            have hω_mem := mem_arnouxRauzySeqs_iff.mpr hω
            have htau_rs : IsRightSpecial (tauInf e ν) (tau e (List.replicate u.length d) ++ [e]) :=
              (isRightSpecial_tauInf_tau_append e ν _).mpr hrs_ν
            have hsuf : u <:+ tau e (List.replicate u.length d) ++ [e] :=
              alternating_suffix_of_tau_replicate e d hde.symm u.length u hne le_rfl hze
                (fun i hi => (halt_spec i hi).symm)
            have hurs : IsRightSpecial (tauInf e ν) u := htau_rs.of_isSuffix hsuf
            exact ⟨tauInf e ν, hω_mem, hurs, hfin _ hω_mem u hurs⟩
        · obtain ⟨ω₁, hω₁_mem, hub_fac⟩ := mem_arnouxRauzyWords_iff.mp hub
          obtain ⟨ω₂, hω₂_mem, huc_fac⟩ := mem_arnouxRauzyWords_iff.mp huc
          have hω₁ := mem_arnouxRauzySeqs_iff.mp hω₁_mem
          have hω₂ := mem_arnouxRauzySeqs_iff.mp hω₂_mem
          obtain ⟨a₁, ha₁, _, _, _, _⟩ := exists_unique_bispecial_letter hω₁
          obtain ⟨a₂, ha₂, _, _, _, _⟩ := exists_unique_bispecial_letter hω₂
          have ha12 : a₁ = a₂ := by
            by_contra hne12
            apply halt
            refine ⟨a₁, a₂, hne12, fun i hi => ?_⟩
            have h1 := all_length_two_contain_of_isArnouxRauzySeq hω₁ ha₁
              (mem_oneSidedWordFactors_of_isInfix (List.prefix_append u [b]).isInfix hub_fac) i hi
            have h2 := all_length_two_contain_of_isArnouxRauzySeq hω₂ ha₂
              (mem_oneSidedWordFactors_of_isInfix (List.prefix_append u [c]).isInfix huc_fac) i hi
            rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
            · exact absurd (h1a.symm.trans h2a) hne12
            · exact Or.inl ⟨h1a, h2b⟩
            · exact Or.inr ⟨h2a, h1b⟩
            · exact absurd (h1b.symm.trans h2b) hne12
          subst a₂
          set a := a₁
          have hlast_a : u.getLast hne = a := by
            by_contra hne_last
            have hlen_pos : 0 < u.length := List.length_pos_of_ne_nil hne
            have h1 := all_length_two_contain_of_isArnouxRauzySeq hω₁ ha₁ hub_fac (u.length - 1)
              (by simp [hlen_pos])
            have h2 := all_length_two_contain_of_isArnouxRauzySeq hω₂ ha₂ huc_fac (u.length - 1)
              (by simp [hlen_pos])
            have hgetu : (u ++ [b])[u.length - 1]'(by simp) = u.getLast hne := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
            have hgetu2 : (u ++ [c])[u.length - 1]'(by simp) = u.getLast hne := by
              rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
            have hgetb : (u ++ [b])[u.length]'(by simp) = b := by
              simp
            have hgetc : (u ++ [c])[u.length]'(by simp) = c := by
              simp
            rw [hgetu] at h1
            rw [hgetu2] at h2
            have hb_eq : b = a := by
              have hlen_eq : u.length - 1 + 1 = u.length := by omega
              rcases h1 with h | h
              · exact absurd h hne_last
              · simp only [hlen_eq, hgetb] at h; exact h
            have hc_eq : c = a := by
              have hlen_eq : u.length - 1 + 1 = u.length := by omega
              rcases h2 with h | h
              · exact absurd h hne_last
              · simp only [hlen_eq, hgetc] at h; exact h
            exact hbc (hb_eq.trans hc_eq.symm)
          let u' : List (Fin k) := if u.head hne = a then u else a :: u
          have hu_suf : u <:+ u' := by
            dsimp only [u']
            split_ifs
            · exact List.suffix_rfl
            · exact List.suffix_cons a u
          have hu'_head : ∃ t, u' = a :: t := by
            dsimp only [u']
            split_ifs with hh
            · cases u with
              | nil => contradiction
              | cons x t => exact ⟨t, by simpa using hh⟩
            · exact ⟨u, rfl⟩
          have hu'_last : ∃ p, u' = p ++ [a] := by
            dsimp only [u']
            split_ifs
            · exact ⟨u.dropLast, by rw [← hlast_a, List.dropLast_append_getLast hne]⟩
            · exact ⟨a :: u.dropLast,
                by rw [← hlast_a, List.cons_append, List.dropLast_append_getLast hne]⟩
          have hprepend_a : ∀ {ω' : ℕ → Fin k} {w : List (Fin k)} (hwne : w ≠ []),
              IsArnouxRauzySeq k ω' → IsBispecialInSeq ω' [a] →
              w.head hwne ≠ a → w ∈ oneSidedWordFactors ω' →
              a :: w ∈ oneSidedWordFactors ω' := by
            intro ω' w hwne hω' ha' hwhead hw_fac
            obtain ⟨a', _, _, _, huniq', hpair'⟩ := exists_unique_bispecial_letter hω'
            have ha_eq' : a = a' := huniq' a ha'
            obtain ⟨m', hm'ge, hm'⟩ := (isArnouxRauzySeq_iff.mp hω').2.1 w hw_fac 1
            have hne_m' : ω' m' ≠ a := by
              have hg := congrArg (fun l : List (Fin k) => l[0]?) hm'
              rw [List.getElem?_eq_getElem
                (by rw [length_infSlice]; exact List.length_pos_of_ne_nil hwne),
                getElem_infSlice] at hg
              cases w with
              | nil => contradiction
              | cons x t =>
                simp only [List.head_cons] at hwhead
                simpa using (Option.some.inj hg).symm ▸ hwhead
            have hm_prev : ω' (m' - 1) = a := by
              rcases hpair' (m' - 1) with h0 | h1
              · rw [← ha_eq'] at h0; exact h0
              · rw [Nat.sub_add_cancel hm'ge, ← ha_eq'] at h1; exact absurd h1 hne_m'
            refine ⟨m' - 1, ?_⟩
            rw [List.length_cons, Nat.add_comm w.length 1, infSlice_add, infSlice_one,
              hm_prev, Nat.sub_add_cancel hm'ge, hm']
            rfl
          have hu_fac₁ : u ∈ oneSidedWordFactors ω₁ :=
            mem_oneSidedWordFactors_of_isInfix (List.prefix_append u [b]).isInfix hub_fac
          have hu'_fac₁ : u' ∈ oneSidedWordFactors ω₁ := by
            dsimp only [u']
            split_ifs with hh
            · exact hu_fac₁
            · exact hprepend_a hne hω₁ ha₁ hh hu_fac₁
          have hu'_b_fac : u' ++ [b] ∈ oneSidedWordFactors ω₁ := by
            dsimp only [u']
            split_ifs with hh
            · exact hub_fac
            · rw [List.cons_append]
              refine hprepend_a (List.append_ne_nil_of_right_ne_nil u (by simp)) hω₁ ha₁ ?_ hub_fac
              cases u with
              | nil => contradiction
              | cons x t => simpa using hh
          have hu'_c_fac : u' ++ [c] ∈ oneSidedWordFactors ω₂ := by
            dsimp only [u']
            split_ifs with hh
            · exact huc_fac
            · rw [List.cons_append]
              refine hprepend_a (List.append_ne_nil_of_right_ne_nil u (by simp)) hω₂ ha₂ ?_ huc_fac
              cases u with
              | nil => contradiction
              | cons x t => simpa using hh
          obtain ⟨ν₁, hν₁, v, hv, hv_fac₁⟩ :=
            mem_ar_tau_drop a hω₁ ha₁ rfl hu'_head hu'_last hu'_fac₁
          have hdecode_ext : ∀ {ω' : ℕ → Fin k}, IsArnouxRauzySeq k ω' → IsBispecialInSeq ω' [a] →
              ∀ x : Fin k, u' ++ [x] ∈ oneSidedWordFactors ω' → v ++ [x] ∈ ArnouxRauzyWords k := by
            intro ω' hω' ha' x hux
            obtain ⟨b₀, ν', hb₀, hν', hfac'⟩ := desubstitute_arnouxRauzySeq hω'
            obtain ⟨a'', _, _, _, huniq', _⟩ := exists_unique_bispecial_letter hω'
            have hba' : b₀ = a := (huniq' b₀ hb₀).trans (huniq' a ha').symm
            subst hba'
            have hux_tau : u' ++ [x] ∈ oneSidedWordFactors (tauInf a ν') := by rwa [← hfac']
            by_cases hxa : x = a
            · subst hxa
              have heq_w : u' ++ [a] = tau a (v ++ [a]) ++ [a] := by
                rw [hv, tau_append, tau_singleton]; simp
              rw [heq_w, tau_append_mem_factors_iff] at hux_tau
              exact mem_arnouxRauzyWords_iff.mpr ⟨ν', mem_arnouxRauzySeqs_iff.mpr hν', hux_tau⟩
            · obtain ⟨m, hm⟩ := hux_tau
              have hne_end : tauInf a ν' (m + u'.length) ≠ a := by
                have hg := congrArg (fun l : List (Fin k) => l[u'.length]?) hm
                rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp),
                  getElem_infSlice] at hg
                simp only [List.getElem?_concat_length, Option.some.injEq] at hg
                rw [hg]; exact hxa
              have hm_next : tauInf a ν' (m + u'.length + 1) = a :=
                (tauInf_ne_a_adj a ν' hne_end).2.2
              have huxa : (u' ++ [x]) ++ [a] ∈ oneSidedWordFactors (tauInf a ν') := by
                refine ⟨m, ?_⟩
                rw [List.length_append, List.length_singleton, infSlice_add, infSlice_one, hm,
                  show m + (u' ++ [x]).length = m + u'.length + 1 by simp; omega, hm_next]
              have heq_w : (u' ++ [x]) ++ [a] = tau a (v ++ [x]) ++ [a] := by
                rw [hv, tau_append, tau_singleton]
                simp [hxa]
              rw [heq_w, tau_append_mem_factors_iff] at huxa
              exact mem_arnouxRauzyWords_iff.mpr ⟨ν', mem_arnouxRauzySeqs_iff.mpr hν', huxa⟩
          have hvb_ar : v ++ [b] ∈ ArnouxRauzyWords k := hdecode_ext hω₁ ha₁ b hu'_b_fac
          have hvc_ar : v ++ [c] ∈ ArnouxRauzyWords k := hdecode_ext hω₂ ha₂ c hu'_c_fac
          have hv_ar : v ∈ ArnouxRauzyWords k := mem_arnouxRauzyWords_iff.mpr ⟨ν₁, hν₁, hv_fac₁⟩
          have hv_len : v.length < u.length := by
            by_cases hh : u.head hne = a
            · have hu'_eq : u' = u := by simp [u', hh]
              have := length_le_tau a v
              have hlv := congrArg List.length hv
              rw [hu'_eq] at hlv
              simp only [List.length_append, List.length_singleton] at hlv
              omega
            · have hu'_eq : u' = a :: u := by simp [u', hh]
              have hv_ne : v ≠ [] := by
                intro hvnil
                rw [hvnil, tau_nil, List.nil_append, hu'_eq] at hv
                have hlen_hv := congrArg List.length hv
                simp only [List.length_cons, List.length_nil] at hlen_hv
                have hpos : 0 < u.length := List.length_pos_of_ne_nil hne
                omega
              have hv_head : v.head hv_ne ≠ a := by
                intro hvh
                have hv_eq : v = a :: v.tail := by
                  rw [← hvh]; exact (List.cons_head_tail hv_ne).symm
                have hv' := hv
                rw [hu'_eq, hv_eq, tau_cons] at hv'
                simp only [↓reduceIte] at hv'
                have hv_tail_eq : u = tau a v.tail ++ [a] := (List.cons.inj hv').2
                obtain ⟨t', ht'⟩ := tau_append_singleton_head a v.tail
                rw [ht'] at hv_tail_eq
                have hhead_u : u.head hne = a := by
                  cases u with
                  | nil => contradiction
                  | cons x t =>
                    simp only [List.cons.injEq] at hv_tail_eq
                    simp [hv_tail_eq.1]
                exact hh hhead_u
              have hlen_gt := tau_append_singleton_length_gt (v.head hv_ne) hv_head
                ⟨v.tail, (List.cons_head_tail hv_ne).symm⟩
              have hlv := congrArg List.length hv
              rw [hu'_eq, List.length_cons] at hlv
              omega
          obtain ⟨ν, hν, hv_rs, _⟩ := ih v (by omega) hv_ar b c hbc hvb_ar hvc_ar
          have hω := isArnouxRauzySeq_tauInf a (mem_arnouxRauzySeqs_iff.mp hν)
          have hω_mem := mem_arnouxRauzySeqs_iff.mpr hω
          have hu'_rs : IsRightSpecial (tauInf a ν) u' := by
            rw [hv, isRightSpecial_tauInf_tau_append]; exact hv_rs
          have hu_rs : IsRightSpecial (tauInf a ν) u := hu'_rs.of_isSuffix hu_suf
          exact ⟨tauInf a ν, hω_mem, hu_rs, hfin _ hω_mem u hu_rs⟩

end Lemma1Section

/-! ### 2. Corollary 1: Counting `AR_n` in Terms of `AR_{n-1}` and `r(n-1)` -/

section Corollary1Section

theorem oneSidedWordFactors_has_right_extension {α : Type*} {ω : ℕ → α} {u : List α}
    (hu : u ∈ oneSidedWordFactors ω) : ∃ x : α, u ++ [x] ∈ oneSidedWordFactors ω := by
  obtain ⟨m, hm⟩ := hu
  refine ⟨ω (m + u.length), m, ?_⟩
  rw [List.length_append, List.length_singleton, infSlice_add, infSlice_one, hm]

theorem arnouxRauzyWordsOfLength_zero (k : ℕ) (hk : 2 ≤ k) :
    ArnouxRauzyWordsOfLength k 0 = {[]} := by
  ext u
  rw [mem_arnouxRauzyWordsOfLength_iff]
  constructor
  · rintro ⟨_, hu⟩; exact List.eq_nil_of_length_eq_zero hu
  · rintro rfl
    exact ⟨mem_arnouxRauzyWords_iff.mpr
      ⟨canonicalARSeq k hk, mem_arnouxRauzySeqs_iff.mpr (isArnouxRauzySeq_canonicalARSeq k hk),
        ⟨0, by simp⟩⟩, rfl⟩

theorem arnouxRauzyWordsOfLength_one (k : ℕ) (hk : 2 ≤ k) :
    ArnouxRauzyWordsOfLength k 1 = Set.range (fun b : Fin k => [b]) := by
  ext u
  rw [mem_arnouxRauzyWordsOfLength_iff]
  constructor
  · rintro ⟨_, hlen⟩
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨mem_arnouxRauzyWords_iff.mpr
      ⟨canonicalARSeq k hk, mem_arnouxRauzySeqs_iff.mpr (isArnouxRauzySeq_canonicalARSeq k hk),
        letter_mem_oneSidedWordFactors_of_isArnouxRauzySeq
          (isArnouxRauzySeq_canonicalARSeq k hk) b⟩, rfl⟩

theorem ncard_arnouxRauzyWordsOfLength_zero {k : ℕ} (hk : 2 ≤ k) :
    (ArnouxRauzyWordsOfLength k 0).ncard = 1 := by
  rw [arnouxRauzyWordsOfLength_zero k hk, Set.ncard_singleton]

theorem ncard_arnouxRauzyWordsOfLength_one {k : ℕ} (hk : 2 ≤ k) :
    (ArnouxRauzyWordsOfLength k 1).ncard = k := by
  rw [arnouxRauzyWordsOfLength_one k hk,
    Set.ncard_range_of_injective (fun a b h => List.singleton_inj.mp h), Nat.card_fin]

/-- **Corollary 1** (`main.tex:87-90`): For `k ≥ 2` and `n ≥ 1`,
`|AR_n| = |AR_{n-1}| + (k - 1) * r(n - 1)`. -/
theorem corollary1 {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (ArnouxRauzyWordsOfLength k n).ncard =
      (ArnouxRauzyWordsOfLength k (n - 1)).ncard + (k - 1) * rightSpecialARCount k (n - 1) := by
  classical
  let extAR (u : List (Fin k)) : Finset (Fin k) :=
    (Finset.univ : Finset (Fin k)).filter (fun b => u ++ [b] ∈ ArnouxRauzyWords k)
  have hL0 := arnouxRauzyWordsOfLength_finite k (n - 1)
  have hsplit : ∀ v : List (Fin k), v ∈ ArnouxRauzyWordsOfLength k n ↔
      ∃ u ∈ ArnouxRauzyWordsOfLength k (n - 1), ∃ b ∈ extAR u, u ++ [b] = v := by
    intro v
    rw [mem_arnouxRauzyWordsOfLength_iff]
    constructor
    · rintro ⟨hv_ar, hvlen⟩
      obtain ⟨ω, hω, hv_fac⟩ := mem_arnouxRauzyWords_iff.mp hv_ar
      have hvne : v ≠ [] := by intro hnil; simp [hnil] at hvlen; omega
      refine ⟨v.dropLast, mem_arnouxRauzyWordsOfLength_iff.mpr ⟨mem_arnouxRauzyWords_iff.mpr
        ⟨ω, hω, mem_oneSidedWordFactors_of_isInfix (List.dropLast_prefix v).isInfix hv_fac⟩,
        by simp [hvlen]⟩, v.getLast hvne, ?_, List.dropLast_append_getLast hvne⟩
      simp only [extAR, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [List.dropLast_append_getLast hvne]
      exact hv_ar
    · rintro ⟨u, hu, b, hb, rfl⟩
      have hulen := (mem_arnouxRauzyWordsOfLength_iff.mp hu).2
      simp only [extAR, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨hb, ?_⟩
      simp [hulen]; omega
  have hLn_eq : ArnouxRauzyWordsOfLength k n =
      ↑(hL0.toFinset.biUnion (fun u => (extAR u).image (fun b => u ++ [b]))) := by
    ext v
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
      Finset.coe_image, Set.mem_image]
    constructor
    · intro hv
      obtain ⟨u, hu, b, hb, rfl⟩ := (hsplit v).1 hv
      exact ⟨u, hu, b, hb, rfl⟩
    · rintro ⟨u, hu, b, hb, rfl⟩
      exact (hsplit _).2 ⟨u, hu, b, hb, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑hL0.toFinset : Set (List (Fin k)))
      (fun u => (extAR u).image (fun b => u ++ [b])) := by
    intro u₁ _ u₂ _ hne_u
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    simp only [Finset.mem_image] at hv₁ hv₂
    obtain ⟨b₁, _, rfl⟩ := hv₁
    obtain ⟨b₂, _, h2⟩ := hv₂
    have hdrop := congrArg List.dropLast h2
    simp only [List.dropLast_concat] at hdrop
    exact hne_u hdrop.symm
  have hcard_Ln : (ArnouxRauzyWordsOfLength k n).ncard =
      ∑ u ∈ hL0.toFinset, (extAR u).card := by
    rw [hLn_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact Finset.card_image_of_injective _
      (fun _ _ h => List.singleton_inj.mp (List.append_cancel_left h))
  have hne_ext : ∀ u ∈ hL0.toFinset, 1 ≤ (extAR u).card := by
    intro u hu
    obtain ⟨hu_ar, _⟩ := mem_arnouxRauzyWordsOfLength_iff.mp (hL0.mem_toFinset.1 hu)
    obtain ⟨ω, hω, hu_fac⟩ := mem_arnouxRauzyWords_iff.mp hu_ar
    obtain ⟨b, hb⟩ := oneSidedWordFactors_has_right_extension hu_fac
    exact Finset.card_pos.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hb⟩⟩⟩
  have hrs_eq : ∀ u ∈ hL0.toFinset,
      (extAR u).card - 1 = if u ∈ RightSpecialARWordsOfLength k (n - 1) then k - 1 else 0 := by
    intro u hu
    have hu_mem := hL0.mem_toFinset.1 hu
    have hu_ar := (mem_arnouxRauzyWordsOfLength_iff.mp hu_mem).1
    by_cases hrs : u ∈ RightSpecialARWordsOfLength k (n - 1)
    · simp only [hrs, ↓reduceIte]
      obtain ⟨_, b, c, hbc, hub, huc⟩ := mem_rightSpecialARWordsOfLength_iff.mp hrs
      obtain ⟨ω, hω, _, hall⟩ := lemma1 hk u.length u le_rfl hu_ar b c hbc hub huc
      have heq_univ : extAR u = Finset.univ := by
        ext x
        simp only [extAR, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hall x⟩
      rw [heq_univ, Finset.card_univ, Fintype.card_fin]
    · simp only [hrs, ↓reduceIte]
      have hle1 : (extAR u).card ≤ 1 := by
        by_contra hgt
        have h1lt : 1 < (extAR u).card := not_le.mp hgt
        obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h1lt
        simp only [extAR, Finset.mem_filter, Finset.mem_univ, true_and] at hb hc
        exact hrs (mem_rightSpecialARWordsOfLength_iff.mpr ⟨hu_mem, b, c, hbc, hb, hc⟩)
      have hge1 := hne_ext u hu
      omega
  rw [hcard_Ln]
  have hsum_split : ∑ u ∈ hL0.toFinset, (extAR u).card =
      ∑ u ∈ hL0.toFinset, (1 + ((extAR u).card - 1)) :=
    Finset.sum_congr rfl fun u hu => by have := hne_ext u hu; omega
  rw [hsum_split, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card (ArnouxRauzyWordsOfLength k (n - 1)) hL0]
  congr 1
  have hrs_fin := rightSpecialARWordsOfLength_finite k (n - 1)
  have hfilter : hL0.toFinset.filter (fun u => u ∈ RightSpecialARWordsOfLength k (n - 1)) =
      hrs_fin.toFinset := by
    ext u
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨(mem_rightSpecialARWordsOfLength_iff.mp h).1, h⟩⟩
  rw [Finset.sum_congr rfl hrs_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, hfilter, ← Set.ncard_eq_toFinset_card _ hrs_fin,
    rightSpecialARCount_def, mul_comm]

end Corollary1Section

/-! ### 3. Lemma 2 Counterexample & Sharp Repair, Lemma 3, and Corollaries 2–3 -/

section Lemma2And3Section

/-- **Counterexample to Lemma 2 (`main.tex:94`)**: For every `k ≥ 2`, `u = [0, 1]` satisfies
`IsBispecialLiteralInAR k [0, 1]` (`001, 101, 010, 011 ∈ AR(k)`), yet `[0, 1]` is not bispecial in
any single Arnoux–Rauzy sequence `ω ∈ AR_∞(k)`. -/
theorem lemma2_counterexample {k : ℕ} (hk : 2 ≤ k) :
    IsBispecialLiteralInAR k [⟨0, by omega⟩, ⟨1, hk⟩] ∧
      ¬ ∃ ω ∈ ArnouxRauzySeqs k, IsBispecialInSeq ω [⟨0, by omega⟩, ⟨1, hk⟩] := by
  let a0 : Fin k := ⟨0, by omega⟩
  let a1 : Fin k := ⟨1, hk⟩
  have hne01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
  let ν0 := tauInf a0 (canonicalARSeq k hk)
  have hν0 : IsArnouxRauzySeq k ν0 :=
    isArnouxRauzySeq_tauInf a0 (isArnouxRauzySeq_canonicalARSeq k hk)
  have hrs0_ν0 : IsRightSpecial ν0 [a0] := by
    have hrs_nil := (isBispecialInSeq_iff.mp
      (isBispecialInSeq_nil (isArnouxRauzySeq_canonicalARSeq k hk))).1
    simpa [tau_nil] using (isRightSpecial_tauInf_tau_append a0 (canonicalARSeq k hk) []).mpr hrs_nil
  have h01_ν0 : [a0, a1] ∈ oneSidedWordFactors ν0 := by
    have := (rightExtensions_eq_univ_of_isRightSpecial hν0 hrs0_ν0) ▸ Set.mem_univ a1
    simpa [mem_rightExtensions_iff] using this
  have h0_ν0 : [a0] ∈ oneSidedWordFactors ν0 :=
    letter_mem_oneSidedWordFactors_of_isArnouxRauzySeq hν0 a0
  let ω0 := tauInf a0 ν0
  have hω0 : IsArnouxRauzySeq k ω0 := isArnouxRauzySeq_tauInf a0 hν0
  let ω1 := tauInf a1 ν0
  have hω1 : IsArnouxRauzySeq k ω1 := isArnouxRauzySeq_tauInf a1 hν0
  have hω0_mem : ω0 ∈ ArnouxRauzySeqs k := mem_arnouxRauzySeqs_iff.mpr hω0
  have hω1_mem : ω1 ∈ ArnouxRauzySeqs k := mem_arnouxRauzySeqs_iff.mpr hω1
  have h0010_ω0 : [a0, a0, a1, a0] ∈ oneSidedWordFactors ω0 := by
    have htau := tau_append_mem_factors_of_mem a0 ν0 h01_ν0
    simpa [tau_cons, hne01.symm] using htau
  have h001_ar : [a0, a0, a1] ∈ ArnouxRauzyWords k :=
    mem_arnouxRauzyWords_iff.mpr ⟨ω0, hω0_mem,
      mem_oneSidedWordFactors_of_isInfix ⟨[], [a0], rfl⟩ h0010_ω0⟩
  have h010_ar : [a0, a1, a0] ∈ ArnouxRauzyWords k :=
    mem_arnouxRauzyWords_iff.mpr ⟨ω0, hω0_mem,
      mem_oneSidedWordFactors_of_isInfix ⟨[a0], [], rfl⟩ h0010_ω0⟩
  have h01_ar : [a0, a1] ∈ ArnouxRauzyWords k :=
    mem_arnouxRauzyWords_iff.mpr ⟨ω0, hω0_mem,
      mem_oneSidedWordFactors_of_isInfix ⟨[a0], [a0], rfl⟩ h0010_ω0⟩
  have h101_ar : [a1, a0, a1] ∈ ArnouxRauzyWords k := by
    have htau := tau_append_mem_factors_of_mem a1 ν0 h0_ν0
    have htau' : [a1, a0, a1] ∈ oneSidedWordFactors ω1 := by
      simpa [tau_cons, hne01] using htau
    exact mem_arnouxRauzyWords_iff.mpr ⟨ω1, hω1_mem, htau'⟩
  have h011_ar : [a0, a1, a1] ∈ ArnouxRauzyWords k := by
    have htau := tau_append_mem_factors_of_mem a1 ν0 h01_ν0
    have htau' : [a1, a0, a1, a1] ∈ oneSidedWordFactors ω1 := by
      simpa [tau_cons, hne01] using htau
    exact mem_arnouxRauzyWords_iff.mpr ⟨ω1, hω1_mem,
      mem_oneSidedWordFactors_of_isInfix ⟨[a1], [], rfl⟩ htau'⟩
  refine ⟨?_, ?_⟩
  · exact isBispecialLiteralInAR_iff.mpr
      ⟨h01_ar, a0, a1, a0, a1, hne01, hne01, h001_ar, h101_ar, h010_ar, h011_ar⟩
  · rintro ⟨ω, hω, hbi⟩
    have hω_ar := mem_arnouxRauzySeqs_iff.mp hω
    obtain ⟨a, ha, _, _, _, _⟩ := exists_unique_bispecial_letter hω_ar
    obtain ⟨hh, hl⟩ := bispecial_head_getLast_of_ne_nil hω_ar ha (by simp) hbi
    rw [List.head_cons] at hh
    rw [List.getLast_cons (by simp), List.getLast_singleton] at hl
    exact hne01 (hh.trans hl.symm)

/-- **Lemma 3** (`main.tex:98`): If `u` is a bispecial factor of some Arnoux–Rauzy sequence, then
for every letter `a : Fin k` there exists an Arnoux–Rauzy sequence `ω ∈ AR_∞(k)` in which `u` is
bispecial and `a :: u` is right-special. -/
theorem lemma3 :
    ∀ n : ℕ, ∀ {k : ℕ} {ω₀ : ℕ → Fin k}, ω₀ ∈ ArnouxRauzySeqs k →
      ∀ {u : List (Fin k)}, u.length ≤ n → IsBispecialInSeq ω₀ u →
      ∀ a : Fin k, ∃ ω ∈ ArnouxRauzySeqs k, IsBispecialInSeq ω u ∧ IsRightSpecial ω (a :: u) := by
  intro n
  induction n with
  | zero =>
    intro k ω₀ hω₀ u hlen _ a
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    have hk' : 2 ≤ k := (isArnouxRauzySeq_iff.mp (mem_arnouxRauzySeqs_iff.mp hω₀)).1
    have hν := isArnouxRauzySeq_canonicalARSeq k hk'
    have hω := isArnouxRauzySeq_tauInf a hν
    have hbi0 := isBispecialInSeq_nil hω
    have hrsa : IsRightSpecial (tauInf a (canonicalARSeq k hk')) [a] := by
      have hrs_nil := (isBispecialInSeq_iff.mp (isBispecialInSeq_nil hν)).1
      simpa [tau_nil] using (isRightSpecial_tauInf_tau_append a _ []).mpr hrs_nil
    exact ⟨tauInf a (canonicalARSeq k hk'), mem_arnouxRauzySeqs_iff.mpr hω, hbi0, hrsa⟩
  | succ n ih =>
    intro k ω₀ hω₀ u hlen hbi a
    have hω₀_ar := mem_arnouxRauzySeqs_iff.mp hω₀
    by_cases hnil : u = []
    · subst hnil
      have hk' : 2 ≤ k := (isArnouxRauzySeq_iff.mp hω₀_ar).1
      have hν := isArnouxRauzySeq_canonicalARSeq k hk'
      have hω := isArnouxRauzySeq_tauInf a hν
      have hbi0 := isBispecialInSeq_nil hω
      have hrsa : IsRightSpecial (tauInf a (canonicalARSeq k hk')) [a] := by
        have hrs_nil := (isBispecialInSeq_iff.mp (isBispecialInSeq_nil hν)).1
        simpa [tau_nil] using (isRightSpecial_tauInf_tau_append a _ []).mpr hrs_nil
      exact ⟨tauInf a (canonicalARSeq k hk'), mem_arnouxRauzySeqs_iff.mpr hω, hbi0, hrsa⟩
    · obtain ⟨d, ν₀, hd, hν₀, hfac₀⟩ := desubstitute_arnouxRauzySeq hω₀_ar
      obtain ⟨hhead, hlast⟩ := bispecial_head_getLast_of_ne_nil hω₀_ar hd hnil hbi
      have hbi_tau : IsBispecialInSeq (tauInf d ν₀) u :=
        (isBispecialInSeq_iff_of_oneSidedWordFactors_eq hfac₀ u).mp hbi
      have hpair : ∀ i : ℕ, tauInf d ν₀ i = d ∨ tauInf d ν₀ (i + 1) = d := fun i => by
        by_cases h : tauInf d ν₀ i = d
        · exact Or.inl h
        · exact Or.inr (tauInf_ne_a_adj d ν₀ h).2.2
      obtain ⟨v, hv, hvlen, hvbi⟩ := decode_bispecial_tauInf hpair hnil hhead hlast hbi_tau
      obtain ⟨ν, hν, hν_bi, hν_rs⟩ := ih (mem_arnouxRauzySeqs_iff.mpr hν₀) (by omega) hvbi a
      have hν_ar := mem_arnouxRauzySeqs_iff.mp hν
      have hω := isArnouxRauzySeq_tauInf d hν_ar
      have hω_mem := mem_arnouxRauzySeqs_iff.mpr hω
      have hν_bi' := isBispecialInSeq_iff.mp hν_bi
      have hu_bi : IsBispecialInSeq (tauInf d ν) u := by
        rw [hv]
        exact isBispecialInSeq_iff.mpr
          ⟨(isRightSpecial_tauInf_tau_append d ν v).mpr hν_bi'.1,
           (isLeftSpecial_tauInf_tau_append d ν v).mpr hν_bi'.2⟩
      by_cases had : a = d
      · subst had
        have hdu_rs : IsRightSpecial (tauInf a ν) (a :: u) := by
          have heq : a :: u = tau a (a :: v) ++ [a] := by
            rw [hv, tau_cons]; simp only [↓reduceIte]; rfl
          rw [heq, isRightSpecial_tauInf_tau_append]
          exact hν_rs
        exact ⟨tauInf a ν, hω_mem, hu_bi, hdu_rs⟩
      · have hdxu_rs : IsRightSpecial (tauInf d ν) (d :: a :: u) := by
          have heq : d :: a :: u = tau d (a :: v) ++ [d] := by
            rw [hv, tau_cons, ite_eq_right_iff.mpr (fun he => absurd he had)]; rfl
          rw [heq, isRightSpecial_tauInf_tau_append]
          exact hν_rs
        have hau_rs : IsRightSpecial (tauInf d ν) (a :: u) :=
          hdxu_rs.of_isSuffix (List.suffix_cons d (a :: u))
        exact ⟨tauInf d ν, hω_mem, hu_bi, hau_rs⟩

private lemma lemma2_sharp_back_aux {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, ∀ u : List (Fin k), u.length ≤ n →
      (∃ a b : Fin k, a ≠ b ∧
        a :: u ∈ RightSpecialARWordsOfLength k (u.length + 1) ∧
        b :: u ∈ RightSpecialARWordsOfLength k (u.length + 1)) →
      ∃ ω ∈ ArnouxRauzySeqs k, IsBispecialInSeq ω u := by
  intro n
  induction n with
  | zero =>
    intro u hlen _
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    have hω := isArnouxRauzySeq_canonicalARSeq k hk
    exact ⟨canonicalARSeq k hk, mem_arnouxRauzySeqs_iff.mpr hω, isBispecialInSeq_nil hω⟩
  | succ n ih =>
    intro u hlen ⟨a, b, hab, ha_rs, hb_rs⟩
    by_cases hnil : u = []
    · subst hnil
      have hω := isArnouxRauzySeq_canonicalARSeq k hk
      exact ⟨canonicalARSeq k hk, mem_arnouxRauzySeqs_iff.mpr hω, isBispecialInSeq_nil hω⟩
    · obtain ⟨ha_ar, c₁, c₂, hcne, hc₁, hc₂⟩ := mem_rightSpecialARWordsOfLength_iff.mp ha_rs
      obtain ⟨hb_ar, d₁, d₂, hdne, hd₁, hd₂⟩ := mem_rightSpecialARWordsOfLength_iff.mp hb_rs
      have ha_ar' := (mem_arnouxRauzyWordsOfLength_iff.mp ha_ar).1
      have hb_ar' := (mem_arnouxRauzyWordsOfLength_iff.mp hb_ar).1
      obtain ⟨ω₁, hω₁_mem, hrs₁, hall₁⟩ :=
        lemma1 hk (a :: u).length (a :: u) le_rfl ha_ar' c₁ c₂ hcne hc₁ hc₂
      obtain ⟨ω₂, hω₂_mem, hrs₂, hall₂⟩ :=
        lemma1 hk (b :: u).length (b :: u) le_rfl hb_ar' d₁ d₂ hdne hd₁ hd₂
      have hω₁ := mem_arnouxRauzySeqs_iff.mp hω₁_mem
      have hω₂ := mem_arnouxRauzySeqs_iff.mp hω₂_mem
      obtain ⟨a₁, ha₁, _, _, huniq₁, hpair₁⟩ := exists_unique_bispecial_letter hω₁
      obtain ⟨a₂, ha₂, _, _, huniq₂, hpair₂⟩ := exists_unique_bispecial_letter hω₂
      set d := u.getLast hnil
      have hlast_eq : ∀ {ω' : ℕ → Fin k} {x₀ a' : Fin k},
          IsArnouxRauzySeq k ω' → IsBispecialInSeq ω' [a'] →
          (∀ i : ℕ, ω' i = a' ∨ ω' (i + 1) = a') →
          (∀ y : Fin k, (x₀ :: u) ++ [y] ∈ oneSidedWordFactors ω') → a' = d := by
        intro ω' x₀ a' _ _ hpair' hall'
        by_contra hne_d
        have hext : ∃ y : Fin k, y ≠ a' := by
          by_cases hx0 : (⟨0, by omega⟩ : Fin k) = a'
          · exact ⟨⟨1, hk⟩, by intro h; rw [← hx0] at h; simp [Fin.ext_iff] at h⟩
          · exact ⟨⟨0, by omega⟩, hx0⟩
        obtain ⟨y, hy⟩ := hext
        obtain ⟨m, hm⟩ := hall' y
        have hlen_u : 0 < u.length := List.length_pos_of_ne_nil hnil
        have hget_last : ((x₀ :: u) ++ [y])[u.length]'(by simp) = d := by
          rw [List.getElem_append_left (by simp), List.getElem_cons]
          simp [Nat.ne_of_gt hlen_u, List.getLast_eq_getElem hnil, d]
        have hget_y : ((x₀ :: u) ++ [y])[u.length + 1]'(by simp) = y := by
          rw [List.getElem_append_right (by simp)]
          simp
        have hg0 := congrArg (fun l : List (Fin k) => l[u.length]?) hm
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp), getElem_infSlice,
          List.getElem?_eq_getElem (by simp), hget_last, Option.some.injEq] at hg0
        have hg1 := congrArg (fun l : List (Fin k) => l[u.length + 1]?) hm
        rw [List.getElem?_eq_getElem (by rw [length_infSlice]; simp), getElem_infSlice,
          List.getElem?_eq_getElem (by simp), hget_y, Option.some.injEq] at hg1
        rcases hpair' (m + u.length) with h0 | h1
        · exact hne_d (hg0.symm.trans h0).symm
        · rw [show m + u.length + 1 = m + (u.length + 1) by omega] at h1
          exact hy (hg1.symm.trans h1)
      have ha1_d : a₁ = d := hlast_eq hω₁ ha₁ hpair₁ hall₁
      have ha2_d : a₂ = d := hlast_eq hω₂ ha₂ hpair₂ hall₂
      subst ha1_d ha2_d
      have hu_head_d : u.head hnil = d := by
        by_contra hne_hd
        have h1 := all_length_two_contain_of_isArnouxRauzySeq hω₁ ha₁
          (IsRightSpecial.mem_oneSidedWordFactors hrs₁) 0 (by simp [List.length_pos_of_ne_nil hnil])
        have h2 := all_length_two_contain_of_isArnouxRauzySeq hω₂ ha₂
          (IsRightSpecial.mem_oneSidedWordFactors hrs₂) 0 (by simp [List.length_pos_of_ne_nil hnil])
        have ha_eq : a = d := by
          rcases h1 with h | h
          · simpa using h
          · cases u with
            | nil => contradiction
            | cons x t =>
              simp only [List.head_cons] at h hne_hd
              exact absurd h hne_hd
        have hb_eq : b = d := by
          rcases h2 with h | h
          · simpa using h
          · cases u with
            | nil => contradiction
            | cons x t =>
              simp only [List.head_cons] at h hne_hd
              exact absurd h hne_hd
        exact hab (ha_eq.trans hb_eq.symm)
      have hdesub_ext : ∀ {ω' : ℕ → Fin k} {x₀ : Fin k},
          IsArnouxRauzySeq k ω' → IsBispecialInSeq ω' [d] →
          (∀ b', IsBispecialInSeq ω' [b'] → b' = d) →
          IsRightSpecial ω' (x₀ :: u) →
          ∃ ν' : ℕ → Fin k, IsArnouxRauzySeq k ν' ∧
            ∃ v : List (Fin k), u = tau d v ++ [d] ∧ v.length < u.length ∧
              IsRightSpecial ν' (x₀ :: v) := by
        intro ω' x₀ hω' hd' huniq' hrs'
        obtain ⟨d', ν', hd'_bi, hν', hfac'⟩ := desubstitute_arnouxRauzySeq hω'
        have hd'_eq : d' = d := (huniq' d' hd'_bi).trans (huniq' d hd').symm
        subst hd'_eq
        have hrs_tau : IsRightSpecial (tauInf d ν') (x₀ :: u) :=
          (isRightSpecial_iff_of_oneSidedWordFactors_eq hfac' (x₀ :: u)).mp hrs'
        rcases decode_rightSpecial_tauInf d ν' (List.cons_ne_nil x₀ u) hrs_tau with
          ⟨v₁, hv₁, hv₁_len, hv₁_rs⟩ | ⟨b₁, v₁, hb₁_ne, hv₁, hv₁_len, hv₁_rs⟩
        · have hx₀_eq : x₀ = d := by
            obtain ⟨t, ht⟩ := tau_append_singleton_head d v₁
            rw [ht] at hv₁
            exact (List.cons.inj hv₁).1
          subst hx₀_eq
          rcases v₁ with _ | ⟨y₁, v₁'⟩
          · simp only [tau_nil, List.nil_append, List.cons.injEq] at hv₁
            exact absurd hv₁.2 hnil
          · have hy₁_eq : y₁ = d := by
              by_contra hy₁_ne
              rw [tau_cons, ite_eq_right_iff.mpr (fun he => absurd he hy₁_ne)] at hv₁
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv₁
              cases u with
              | nil => contradiction
              | cons u0 ut =>
                simp only [List.cons.injEq] at hv₁
                simp only [List.head_cons] at hu_head_d
                exact hy₁_ne (hv₁.2.1.symm.trans hu_head_d)
            subst hy₁_eq
            rw [tau_cons] at hv₁
            simp only [↓reduceIte, List.cons_append, List.cons.injEq, true_and] at hv₁
            exact ⟨ν', hν', v₁', hv₁, by simp only [List.length_cons] at hv₁_len ⊢; omega, hv₁_rs⟩
        · rw [tau_cons, ite_eq_right_iff.mpr (fun he => absurd he hb₁_ne)] at hv₁
          simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at hv₁
          obtain ⟨hb₁_eq, hu_eq⟩ := hv₁
          subst hb₁_eq
          exact ⟨ν', hν', v₁, hu_eq, by simp only [List.length_cons] at hv₁_len ⊢; omega, hv₁_rs⟩
      obtain ⟨ν₁, hν₁, v₁, hv₁_eq, hv₁_len, hv₁_rs⟩ :=
        hdesub_ext hω₁ ha₁ huniq₁ hrs₁
      obtain ⟨ν₂, hν₂, v₂, hv₂_eq, _, hv₂_rs⟩ :=
        hdesub_ext hω₂ ha₂ huniq₂ hrs₂
      have hv_eq : v₁ = v₂ :=
        tau_injective d (List.append_cancel_right (hv₁_eq.symm.trans hv₂_eq))
      subst hv_eq
      have hv_rs_mem : ∀ {ν' : ℕ → Fin k} {x₀ : Fin k}, IsArnouxRauzySeq k ν' →
          IsRightSpecial ν' (x₀ :: v₁) →
          x₀ :: v₁ ∈ RightSpecialARWordsOfLength k (v₁.length + 1) := by
        intro ν' x₀ hν' hrs_v
        have hv_fac := IsRightSpecial.mem_oneSidedWordFactors hrs_v
        obtain ⟨e₁, e₂, hene, he₁, he₂⟩ := hrs_v
        have hν'_mem := mem_arnouxRauzySeqs_iff.mpr hν'
        exact mem_rightSpecialARWordsOfLength_iff.mpr
          ⟨mem_arnouxRauzyWordsOfLength_iff.mpr
            ⟨mem_arnouxRauzyWords_iff.mpr ⟨ν', hν'_mem, hv_fac⟩, List.length_cons⟩,
           e₁, e₂, hene,
           mem_arnouxRauzyWords_iff.mpr ⟨ν', hν'_mem, he₁⟩,
           mem_arnouxRauzyWords_iff.mpr ⟨ν', hν'_mem, he₂⟩⟩
      obtain ⟨ν, hν_mem, hv_bi⟩ := ih v₁ (by omega)
        ⟨a, b, hab, hv_rs_mem hν₁ hv₁_rs, hv_rs_mem hν₂ hv₂_rs⟩
      have hν := mem_arnouxRauzySeqs_iff.mp hν_mem
      have hω := isArnouxRauzySeq_tauInf d hν
      have hν_bi' := isBispecialInSeq_iff.mp hv_bi
      refine ⟨tauInf d ν, mem_arnouxRauzySeqs_iff.mpr hω, ?_⟩
      rw [hv₁_eq]
      exact isBispecialInSeq_iff.mpr
        ⟨(isRightSpecial_tauInf_tau_append d ν v₁).mpr hν_bi'.1,
         (isLeftSpecial_tauInf_tau_append d ν v₁).mpr hν_bi'.2⟩

/-- **Sharp characterization of bispecial AR factors** (repairing Lemma 2, `main.tex:94`):
A word `u` is bispecial in some `ω ∈ AR_∞(k)` if and only if there exist distinct `a ≠ b` such
that both `a :: u` and `b :: u` belong to `RightSpecialARWordsOfLength k (u.length + 1)`. -/
theorem lemma2_sharp {k : ℕ} (hk : 2 ≤ k) (u : List (Fin k)) :
    (∃ ω ∈ ArnouxRauzySeqs k, IsBispecialInSeq ω u) ↔
      ∃ a b : Fin k, a ≠ b ∧
        a :: u ∈ RightSpecialARWordsOfLength k (u.length + 1) ∧
        b :: u ∈ RightSpecialARWordsOfLength k (u.length + 1) := by
  constructor
  · rintro ⟨ω₀, hω₀, hbi⟩
    let a0 : Fin k := ⟨0, by omega⟩
    let a1 : Fin k := ⟨1, hk⟩
    have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
    have hmem_rs : ∀ x : Fin k, x :: u ∈ RightSpecialARWordsOfLength k (u.length + 1) := by
      intro x
      obtain ⟨ω, hω, _, hrs⟩ := lemma3 u.length hω₀ le_rfl hbi x
      have hx_fac := IsRightSpecial.mem_oneSidedWordFactors hrs
      obtain ⟨c₁, c₂, hcne, hc₁, hc₂⟩ := hrs
      exact mem_rightSpecialARWordsOfLength_iff.mpr
        ⟨mem_arnouxRauzyWordsOfLength_iff.mpr
          ⟨mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hx_fac⟩, List.length_cons⟩,
         c₁, c₂, hcne,
         mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hc₁⟩,
         mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hc₂⟩⟩
    exact ⟨a0, a1, h01, hmem_rs a0, hmem_rs a1⟩
  · exact lemma2_sharp_back_aux hk u.length u le_rfl

theorem rightSpecialARWordsOfLength_zero {k : ℕ} (hk : 2 ≤ k) :
    RightSpecialARWordsOfLength k 0 = {[]} := by
  ext u
  rw [mem_rightSpecialARWordsOfLength_iff, mem_arnouxRauzyWordsOfLength_iff]
  constructor
  · rintro ⟨⟨_, hlen⟩, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  · rintro rfl
    let a0 : Fin k := ⟨0, by omega⟩
    let a1 : Fin k := ⟨1, hk⟩
    have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
    have hω := isArnouxRauzySeq_canonicalARSeq k hk
    have hω_mem := mem_arnouxRauzySeqs_iff.mpr hω
    refine ⟨⟨mem_arnouxRauzyWords_iff.mpr ⟨canonicalARSeq k hk, hω_mem, ⟨0, by simp⟩⟩, rfl⟩,
      a0, a1, h01, ?_, ?_⟩
    · exact mem_arnouxRauzyWords_iff.mpr
        ⟨canonicalARSeq k hk, hω_mem, letter_mem_oneSidedWordFactors_of_isArnouxRauzySeq hω a0⟩
    · exact mem_arnouxRauzyWords_iff.mpr
        ⟨canonicalARSeq k hk, hω_mem, letter_mem_oneSidedWordFactors_of_isArnouxRauzySeq hω a1⟩

theorem rightSpecialARCount_zero {k : ℕ} (hk : 2 ≤ k) :
    rightSpecialARCount k 0 = 1 := by
  rw [rightSpecialARCount_def, rightSpecialARWordsOfLength_zero hk, Set.ncard_singleton]

theorem bispecialARWordsOfLength_zero {k : ℕ} (hk : 2 ≤ k) :
    BispecialARWordsOfLength k 0 = {[]} := by
  ext u
  rw [mem_bispecialARWordsOfLength_iff]
  constructor
  · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  · rintro rfl
    have hω := isArnouxRauzySeq_canonicalARSeq k hk
    exact ⟨rfl, canonicalARSeq k hk, mem_arnouxRauzySeqs_iff.mpr hω, isBispecialInSeq_nil hω⟩

theorem bispecialARCount_zero {k : ℕ} (hk : 2 ≤ k) :
    bispecialARCount k 0 = 1 := by
  rw [bispecialARCount_def, bispecialARWordsOfLength_zero hk, Set.ncard_singleton]

/-- **Corollary 2** (`main.tex:102-105`): For `k ≥ 2` and `n ≥ 1`,
`r(n) = r(n - 1) + (k - 1) * b(n - 1)`. -/
theorem corollary2 {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    rightSpecialARCount k n =
      rightSpecialARCount k (n - 1) + (k - 1) * bispecialARCount k (n - 1) := by
  classical
  let extLeft (v : List (Fin k)) : Finset (Fin k) :=
    (Finset.univ : Finset (Fin k)).filter (fun a => a :: v ∈ RightSpecialARWordsOfLength k n)
  have hR0 := rightSpecialARWordsOfLength_finite k (n - 1)
  have hsplit : ∀ u : List (Fin k), u ∈ RightSpecialARWordsOfLength k n ↔
      ∃ v ∈ RightSpecialARWordsOfLength k (n - 1), ∃ a ∈ extLeft v, a :: v = u := by
    intro u
    constructor
    · intro hu
      obtain ⟨hu_ar, b, c, hbc, hub, huc⟩ := mem_rightSpecialARWordsOfLength_iff.mp hu
      obtain ⟨hu_ar', hulen⟩ := mem_arnouxRauzyWordsOfLength_iff.mp hu_ar
      have hune : u ≠ [] := by intro hnil; simp [hnil] at hulen; omega
      obtain ⟨ω, hω_mem, hrs, _⟩ := lemma1 hk u.length u le_rfl hu_ar' b c hbc hub huc
      have hrs_tail : IsRightSpecial ω u.tail := hrs.of_isSuffix (List.tail_suffix u)
      have htail_fac := IsRightSpecial.mem_oneSidedWordFactors hrs_tail
      obtain ⟨d₁, d₂, hdne, hd₁, hd₂⟩ := hrs_tail
      have htail_mem : u.tail ∈ RightSpecialARWordsOfLength k (n - 1) :=
        mem_rightSpecialARWordsOfLength_iff.mpr
          ⟨mem_arnouxRauzyWordsOfLength_iff.mpr
            ⟨mem_arnouxRauzyWords_iff.mpr ⟨ω, hω_mem, htail_fac⟩, by simp [hulen]⟩,
           d₁, d₂, hdne,
           mem_arnouxRauzyWords_iff.mpr ⟨ω, hω_mem, hd₁⟩,
           mem_arnouxRauzyWords_iff.mpr ⟨ω, hω_mem, hd₂⟩⟩
      refine ⟨u.tail, htail_mem, u.head hune, ?_, List.cons_head_tail hune⟩
      simp only [extLeft, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [List.cons_head_tail hune]
    · rintro ⟨v, _, a, ha, rfl⟩
      simp only [extLeft, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha
  have hRn_eq : RightSpecialARWordsOfLength k n =
      ↑(hR0.toFinset.biUnion (fun v => (extLeft v).image (fun a => a :: v))) := by
    ext u
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset,
      Finset.coe_image, Set.mem_image]
    constructor
    · intro hu
      obtain ⟨v, hv, a, ha, rfl⟩ := (hsplit u).1 hu
      exact ⟨v, hv, a, ha, rfl⟩
    · rintro ⟨v, hv, a, ha, rfl⟩
      exact (hsplit _).2 ⟨v, hv, a, ha, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑hR0.toFinset : Set (List (Fin k)))
      (fun v => (extLeft v).image (fun a => a :: v)) := by
    intro v₁ _ v₂ _ hne_v
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => ?_
    simp only [Finset.mem_image] at hu₁ hu₂
    obtain ⟨a₁, _, rfl⟩ := hu₁
    obtain ⟨a₂, _, h2⟩ := hu₂
    exact hne_v (List.cons.inj h2).2.symm
  have hcard_Rn : rightSpecialARCount k n =
      ∑ v ∈ hR0.toFinset, (extLeft v).card := by
    rw [rightSpecialARCount_def, hRn_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)
  have hne_ext : ∀ v ∈ hR0.toFinset, 1 ≤ (extLeft v).card := by
    intro v hv
    have hv_mem := hR0.mem_toFinset.1 hv
    obtain ⟨hv_ar, b, c, hbc, hvb, hvc⟩ := mem_rightSpecialARWordsOfLength_iff.mp hv_mem
    obtain ⟨hv_ar', hvlen⟩ := mem_arnouxRauzyWordsOfLength_iff.mp hv_ar
    obtain ⟨ω, hω_mem, hrs_v, _⟩ := lemma1 hk v.length v le_rfl hv_ar' b c hbc hvb hvc
    have hω := mem_arnouxRauzySeqs_iff.mp hω_mem
    obtain ⟨r, hrlen, hrs_r⟩ := exists_rightSpecial_of_length hω n
    have hrne : r ≠ [] := by intro hnil; simp [hnil] at hrlen; omega
    have hrs_rtail : IsRightSpecial ω r.tail := hrs_r.of_isSuffix (List.tail_suffix r)
    have hr_eq_v : r.tail = v := by
      refine rightSpecial_unique_of_length (n := n - 1) hω ?_ ?_
      · exact mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨by simp [hrlen], hrs_rtail⟩
      · exact mem_rightSpecialFactorsOfLength_iff_length.mpr ⟨hvlen, hrs_v⟩
    have hrs_head : IsRightSpecial ω (r.head hrne :: v) := by
      rwa [← hr_eq_v, List.cons_head_tail hrne]
    have hhead_fac := IsRightSpecial.mem_oneSidedWordFactors hrs_head
    obtain ⟨d₁, d₂, hdne, hd₁, hd₂⟩ := hrs_head
    have hhead_mem : r.head hrne :: v ∈ RightSpecialARWordsOfLength k n :=
      mem_rightSpecialARWordsOfLength_iff.mpr
        ⟨mem_arnouxRauzyWordsOfLength_iff.mpr
          ⟨mem_arnouxRauzyWords_iff.mpr ⟨ω, hω_mem, hhead_fac⟩,
            by simp [hvlen]; omega⟩,
         d₁, d₂, hdne,
         mem_arnouxRauzyWords_iff.mpr ⟨ω, hω_mem, hd₁⟩,
         mem_arnouxRauzyWords_iff.mpr ⟨ω, hω_mem, hd₂⟩⟩
    exact Finset.card_pos.mpr
      ⟨r.head hrne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhead_mem⟩⟩
  have hbi_eq : ∀ v ∈ hR0.toFinset,
      (extLeft v).card - 1 = if v ∈ BispecialARWordsOfLength k (n - 1) then k - 1 else 0 := by
    intro v hv
    have hv_mem := hR0.mem_toFinset.1 hv
    have hvlen : v.length = n - 1 :=
      (mem_arnouxRauzyWordsOfLength_iff.mp (mem_rightSpecialARWordsOfLength_iff.mp hv_mem).1).2
    by_cases hbi : v ∈ BispecialARWordsOfLength k (n - 1)
    · simp only [hbi, ↓reduceIte]
      obtain ⟨_, ω₀, hω₀, hvbi⟩ := mem_bispecialARWordsOfLength_iff.mp hbi
      have heq_univ : extLeft v = Finset.univ := by
        ext a
        simp only [extLeft, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨ω, hω, _, hrs⟩ := lemma3 v.length hω₀ le_rfl hvbi a
        have hrs_fac := IsRightSpecial.mem_oneSidedWordFactors hrs
        obtain ⟨c₁, c₂, hcne, hc₁, hc₂⟩ := hrs
        exact mem_rightSpecialARWordsOfLength_iff.mpr
          ⟨mem_arnouxRauzyWordsOfLength_iff.mpr
            ⟨mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hrs_fac⟩,
              by simp [hvlen]; omega⟩,
           c₁, c₂, hcne,
           mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hc₁⟩,
           mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hc₂⟩⟩
      rw [heq_univ, Finset.card_univ, Fintype.card_fin]
    · simp only [hbi, ↓reduceIte]
      have hle1 : (extLeft v).card ≤ 1 := by
        by_contra hgt
        have h1lt : 1 < (extLeft v).card := not_le.mp hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
        simp only [extLeft, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hvn : v.length + 1 = n := by omega
        rw [← hvn] at ha hb
        obtain ⟨ω, hω, hvbi⟩ := (lemma2_sharp hk v).mpr ⟨a, b, hab, ha, hb⟩
        exact hbi (mem_bispecialARWordsOfLength_iff.mpr ⟨hvlen, ω, hω, hvbi⟩)
      have hge1 := hne_ext v hv
      omega
  rw [hcard_Rn]
  have hsum_split : ∑ v ∈ hR0.toFinset, (extLeft v).card =
      ∑ v ∈ hR0.toFinset, (1 + ((extLeft v).card - 1)) :=
    Finset.sum_congr rfl fun v hv => by have := hne_ext v hv; omega
  rw [hsum_split, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card (RightSpecialARWordsOfLength k (n - 1)) hR0,
    ← rightSpecialARCount_def]
  congr 1
  have hbi_fin := bispecialARWordsOfLength_finite k (n - 1)
  have hfilter : hR0.toFinset.filter (fun v => v ∈ BispecialARWordsOfLength k (n - 1)) =
      hbi_fin.toFinset := by
    ext v
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨hvlen, ω, hω, hvbi⟩ := mem_bispecialARWordsOfLength_iff.mp h
    have hrs := (isBispecialInSeq_iff.mp hvbi).1
    have hrs_fac := IsRightSpecial.mem_oneSidedWordFactors hrs
    obtain ⟨c₁, c₂, hcne, hc₁, hc₂⟩ := hrs
    exact mem_rightSpecialARWordsOfLength_iff.mpr
      ⟨mem_arnouxRauzyWordsOfLength_iff.mpr
        ⟨mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hrs_fac⟩, hvlen⟩,
       c₁, c₂, hcne,
       mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hc₁⟩,
       mem_arnouxRauzyWords_iff.mpr ⟨ω, hω, hc₂⟩⟩
  rw [Finset.sum_congr rfl hbi_eq, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, hfilter, ← Set.ncard_eq_toFinset_card _ hbi_fin,
    bispecialARCount_def, mul_comm]

theorem rightSpecialARCount_formula {k : ℕ} (hk : 2 ≤ k) :
    ∀ m : ℕ, 1 ≤ m →
      rightSpecialARCount k m = k + (k - 1) * ∑ j ∈ Finset.Icc 1 (m - 1), bispecialARCount k j := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h1 | hgt
    · have hm0 : m = 0 := by omega
      subst hm0
      rw [corollary2 hk le_rfl]
      simp [rightSpecialARCount_zero hk, bispecialARCount_zero hk]
      omega
    · have hm1 : 1 ≤ m := by omega
      rw [corollary2 hk (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih hm1]
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hm_nmem : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      rw [hIcc, Finset.sum_insert hm_nmem]
      ring

/-- **Corollary 3** (`main.tex:114-117`): For `k ≥ 2` and `n ≥ 1`,
`|AR_n| = k + (n - 1) k (k - 1) + (k - 1)^2 * ∑_{i=1}^{n-2} (n - i - 1) b(i)`. -/
theorem corollary3 {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (ArnouxRauzyWordsOfLength k n).ncard =
      k + (n - 1) * k * (k - 1) +
        (k - 1) ^ 2 * ∑ i ∈ Finset.Icc 1 (n - 2), (n - i - 1) * bispecialARCount k i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · have hn0 : n = 0 := by omega
      subst hn0
      simp [ncard_arnouxRauzyWordsOfLength_one hk]
    · have hn1 : 1 ≤ n := by omega
      rw [corollary1 hk (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [ih hn1, rightSpecialARCount_formula hk n hn1]
      have hsum_step :
          ∑ i ∈ Finset.Icc 1 (n - 2), (n - i - 1) * bispecialARCount k i +
            ∑ j ∈ Finset.Icc 1 (n - 1), bispecialARCount k j =
          ∑ i ∈ Finset.Icc 1 (n + 1 - 2), (n + 1 - i - 1) * bispecialARCount k i := by
        by_cases hn2 : n = 1
        · subst hn2; simp
        · have hge2 : 2 ≤ n := by omega
          have hn2_eq : n + 1 - 2 = n - 1 := by omega
          have hIcc : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
            ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnm : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp; omega
          rw [hn2_eq, hIcc, Finset.sum_insert hnm]
          conv_rhs => rw [Finset.sum_insert hnm]
          have hterm1 : bispecialARCount k (n - 1) =
              (n + 1 - (n - 1) - 1) * bispecialARCount k (n - 1) := by
            rw [show n + 1 - (n - 1) - 1 = 1 by omega, one_mul]
          have hpair_sum :
              ∑ i ∈ Finset.Icc 1 (n - 2), (n - i - 1) * bispecialARCount k i +
                ∑ j ∈ Finset.Icc 1 (n - 2), bispecialARCount k j =
              ∑ i ∈ Finset.Icc 1 (n - 2),
                ((n - i - 1) * bispecialARCount k i + bispecialARCount k i) :=
            (Finset.sum_add_distrib ..).symm
          have hleft :
              ∑ i ∈ Finset.Icc 1 (n - 2), (n - i - 1) * bispecialARCount k i +
                (bispecialARCount k (n - 1) + ∑ j ∈ Finset.Icc 1 (n - 2), bispecialARCount k j) =
              (n + 1 - (n - 1) - 1) * bispecialARCount k (n - 1) +
                ∑ i ∈ Finset.Icc 1 (n - 2),
                  ((n - i - 1) * bispecialARCount k i + bispecialARCount k i) := by
            rw [← hpair_sum, ← hterm1]
            ring
          rw [hleft]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i ≤ n - 2 := (Finset.mem_Icc.mp hi).2
          rw [show (n - i - 1) * bispecialARCount k i + bispecialARCount k i =
              (n - i - 1 + 1) * bispecialARCount k i by ring,
            show n - i - 1 + 1 = n + 1 - i - 1 by omega]
      have hn_eq : n = (n - 1) + 1 := by omega
      have hcoeff : k + ((n - 1) * k * (k - 1) + (k - 1) * k) = k + n * k * (k - 1) := by
        conv_rhs => rw [hn_eq]
        ring
      calc
        k + (n - 1) * k * (k - 1) +
            (k - 1) ^ 2 * ∑ i ∈ Finset.Icc 1 (n - 2), (n - i - 1) * bispecialARCount k i +
            (k - 1) * (k + (k - 1) * ∑ j ∈ Finset.Icc 1 (n - 1), bispecialARCount k j)
            = k + ((n - 1) * k * (k - 1) + (k - 1) * k) +
              (k - 1) ^ 2 * (∑ i ∈ Finset.Icc 1 (n - 2), (n - i - 1) * bispecialARCount k i +
                ∑ j ∈ Finset.Icc 1 (n - 1), bispecialARCount k j) := by ring
        _ = k + n * k * (k - 1) +
              (k - 1) ^ 2 *
                ∑ i ∈ Finset.Icc 1 (n + 1 - 2), (n + 1 - i - 1) * bispecialARCount k i := by
            rw [hsum_step, hcoeff]

end Lemma2And3Section

end Papers.mignosi_zamboni_arnoux_rauzy_words_2002
