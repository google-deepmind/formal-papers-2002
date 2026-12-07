# Formalization of `mignosi-zamboni-arnoux-rauzy-words-2002`

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Filippo Mignosi and Luca Q. Zamboni, *"On the number of Arnoux--Rauzy words"*, Acta Arithmetica **101.2** (2002), 121--129 (<https://doi.org/10.4064/aa101-2-4>).

## Source & Attribution

- **Title**: *On the number of Arnoux-Rauzy words*
- **Author(s)**: Filippo Mignosi, Luca Q. Zamboni
- **Copyright**: Copyright © Filippo Mignosi, Luca Q. Zamboni (retained under CC BY 4.0).
- **Source**: `mignosi-zamboni-arnoux-rauzy-words-2002` (<https://doi.org/10.4064/aa101-2-4>)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live under `namespace Papers.mignosi_zamboni_arnoux_rauzy_words_2002`, compile `sorry`-free with `0` warnings, and depend only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

| Source Result (`main.tex`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| Section 1: Sturmian words `St_n` (`main.tex:32`) | `sturmianWordsCount` | `Main.lean` |
| Definition 1: Arnoux–Rauzy sequences (`main.tex:45-50`) | `IsArnouxRauzySeq`, `ArnouxRauzySeqs` | `Defs.lean` |
| Section 1: Sturmian = `k = 2` AR equivalence (`main.tex:52`) | `isSturmianOneSided_iff_isArnouxRauzySeq` | `Main.lean` |
| Section 2: `AR(k)`, `AR_n(k)`, morphisms `τ_a` (`main.tex:63-65`) | `ArnouxRauzyWords`, `ArnouxRauzyWordsOfLength`, `tau`, `tauInf` | `Defs.lean` |
| Section 2: Characteristic AR sequences exist (`main.tex:65-69`) | `canonicalARSeq`, `isArnouxRauzySeq_canonicalARSeq` | `CanonicalAR.lean` |
| Lemma 1 (`main.tex:71`) | `lemma1` | `SpecialFactors.lean` |
| Corollary 1 (`main.tex:87-90`) | `corollary1` | `SpecialFactors.lean` |
| Lemma 2 counterexample (`main.tex:94`) | `lemma2_counterexample` | `SpecialFactors.lean` |
| Lemma 2 sharp characterization (`main.tex:94`) | `lemma2_sharp` | `SpecialFactors.lean` |
| Lemma 3 (`main.tex:98`) | `lemma3` | `SpecialFactors.lean` |
| Corollary 2 (`main.tex:102-105`) | `corollary2` | `SpecialFactors.lean` |
| Corollary 3 (`main.tex:114-117`) | `corollary3` | `SpecialFactors.lean` |
| Corollary 4 (`main.tex:129-133`) | `corollary4` | `Main.lean` |
| Section 3: Algorithm `f`, `f̃`, `ggcd`, `P(n)` (`main.tex:145-164`) | `arStep`, `arLimit`, `ggcd`, `primitiveVectorsOfNorm` | `Defs.lean`, `GeneralizedPhi.lean` |
| Section 3: Witness `ggcd(4, 2, 5) = 3` (`main.tex:160`) | `ggcd_witness_4_2_5` | `GeneralizedPhi.lean` |
| Section 3: `k = 2` reduction `ggcd = gcd`, `\|P(n+2)\| = φ(n+2)` (`main.tex:160`) | `ggcd_fin2`, `ncard_primitiveVectorsOfNorm_fin2` | `GeneralizedPhi.lean` |
| Theorem 1 (`main.tex:166`) | `psiVec`, `exists_unique_bispecial_extension`, `theorem1` | `Main.lean` |
| Corollary 5 (`main.tex:182`) | `bispecialSturmianCount`, `corollary5` | `Main.lean` |
| Corollary 6 (`main.tex:197-200`) | `corollary6` | `Main.lean` |

### Module Structure

- `Defs.lean`: Core definitions (`leftExtensions`, `IsLeftSpecial`, `IsBispecialInSeq`, `IsArnouxRauzySeq`, `ArnouxRauzyWords`, `RightSpecialARWordsOfLength`, `BispecialARWordsOfLength`, `IsBispecialLiteralInAR`, `tau`, `tauInf`, `arStep`, `arLimit`, `ggcd`, `primitiveVectorsOfNorm`) built on `PaperLib.Combinatorics.Words.{RightSpecial,SturmianWords,PalindromicClosure}`.
- `GeneralizedPhi.lean`: Stabilization and invariance of `arStep`/`ggcd`, unique-minimum descent (`unique_argmin_of_primitiveVectorsOfNorm`, `eq_of_arStep_eq_of_unique_argmin`), `k = 2` specialization (`ggcd_fin2`, `ncard_primitiveVectorsOfNorm_fin2`), and `ggcd(4, 2, 5) = 3`.
- `TauAction.lean`: Word parsing and infinite-word factor/extension/recurrence correspondence for `tauInf`.
- `CanonicalAR.lean`: Prefix invariance `hasARPrefix_tauInf`, full AR preservation `isArnouxRauzySeq_tauInf`, and the canonical AR sequence `canonicalARSeq` for every `k ≥ 2`.
- `Desubstitution.lean`: Unique bispecial letter of length `1`, global `tauInf` desubstitution (`desubstitute_arnouxRauzySeq`), prefix/suffix compatibility under `τ_a`, palindromicity of bispecial factors (`isPalindrome_of_isBispecial`), and strictly longer bispecial factors (`exists_bispecial_strictly_longer`).
- `SpecialFactors.lean`: Proofs of `lemma1`, `corollary1`, `lemma2_counterexample`, `lemma2_sharp`, `lemma3`, `corollary2`, and `corollary3`.
- `Main.lean`: Intrinsic characterization of `psiVec`, desubstitution recurrence for `psiVec`, self-contained uniqueness of bispecial extensions (`exists_unique_bispecial_extension`), `theorem1`, the `k = 2` equivalence `isSturmianOneSided_iff_isArnouxRauzySeq`, and `corollary4`, `corollary5`, `corollary6`.

## Formalization Notes

- **Lemma 2 (`main.tex:94`)**: As literally stated, Lemma 2 asserts that if `u ∈ AR(k)` has two distinct left extensions `a :: u, b :: u ∈ AR(k)` and two distinct right extensions `u ++ [c], u ++ [d] ∈ AR(k)` (`IsBispecialLiteralInAR k u`), then `u` is a bispecial factor of a single Arnoux–Rauzy sequence `ω ∈ AR_∞(k)`. This literal condition fails already at length `2` for `u = [0, 1]` (each of `[0, 0, 1], [1, 0, 1], [0, 1, 0], [0, 1, 1]` belongs to `AR(k)`, proved by `lemma2_counterexample`), because the distinct left extensions must *themselves* be right-special rather than arbitrary factors in `AR(k)`. The sharp repaired equivalence (`lemma2_sharp`) characterizes bispecial factors of AR sequences as words `u` having two distinct letters `a ≠ b` with `a :: u, b :: u ∈ RightSpecialARWordsOfLength k (u.length + 1)`.
- **Domain guard `1 ≤ n` in Corollaries 1, 2, 3, and 6**: Because natural-number subtraction saturates (`0 - 1 = 0`), the recursive identities `corollary1` and `corollary2` and the closed forms `corollary3` and `corollary6` hold for `1 ≤ n` (explicitly stated in the theorem binders; for `n = 0`, `|AR_0| = 1` and `r(0) = b(0) = 1` are provided separately in `SpecialFactors.lean`). By contrast, `theorem1`, `corollary4`, and `corollary5` hold for all `n : ℕ`.
- **Single-sequence bispecial factors and self-contained hat algorithm**: In Section 3 (`main.tex:166-178`), the bispecial set `B(n)` (`BispecialARWordsOfLength k n`) consists of length-`n` words that are bispecial in a single Arnoux–Rauzy sequence `ω ∈ AR_∞(k)` (consistent with Lemma 3 and Corollary 2). Rather than importing an external axiom or oracle for the "hat algorithm" of Risley–Zamboni (`[27]`), the formalization proves palindromicity (`isPalindrome_of_isBispecial`), `τ_a`-desubstitution of `psiVec` (`psiVec_tau_append`), and uniqueness of the shortest bispecial extension (`exists_unique_bispecial_extension`) directly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Alphabet convention**: The finite alphabet `A_k = {1, ..., k}` (`k ≥ 2`) is formalized via Mathlib's canonical `Fin k` (`0, ..., k - 1`), and one-sided sequences are indexed by `ℕ → Fin k` (`InfiniteWord.IsSturmianOneSided`, `InfiniteWord.oneSidedWordFactors`).
