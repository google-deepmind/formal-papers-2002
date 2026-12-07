# Additive properties of certain sets (Dombi, 2002)

> This formalization is of the published version of the paper — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gergely Dombi, *"Additive properties of certain sets"*, *Acta Arithmetica* 103.2 (2002), 137–146. All definitions, lemmas, and theorems are formalized `sorry`-free under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `megatheorem` dependencies.

## Source & Attribution

- **Title**: *Additive properties of certain sets*
- **Author(s)**: Gergely Dombi
- **Copyright**: Copyright © 2002 Gergely Dombi (retained under CC BY 4.0).
- **Source**: *Acta Arithmetica* 103.2 (2002), 137–146 (<https://doi.org/10.4064/aa103-2-3>; slug `dombi-additive-properties-certain-sets-2002`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article and licensed under Apache-2.0. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.dombi_additive_properties_certain_sets_2002`:

- `Papers/dombi_additive_properties_certain_sets_2002/Defs.lean`: positive integers `posNats`, additive representation functions $R_1, R_2, R_3$ (backed by `Set.sumRepCount`, `Set.strictSumRepCount`, and `Set.weakSumRepCount`) and $r, r_2, r_3$, counting function $A(n)$, asymptotic natural density, normalized $\mathcal{L}_2$ representation distances (`main.tex:27-41`, `430-463`); the Rudin–Shapiro set $A = \{n \in \mathbb{N}_{>0} \mid p_{n-1} = 1\}$, its prefix counting formula and natural density $1/2$, and square-root supremum bounds for $P_m(z)$ on $|z| \le 1$ (`main.tex:72-119`, `227`); negative answer to Sárközy's question for $R_1$ (`main.tex:243-251`), the Thue–Morse partition $A, B$ of $\mathbb{N}_{>0}$, **Lemma 1** (`main.tex:291-317`), **Theorem 2** (`main.tex:253-255`), and the $\mathcal{L}_2$ distance computations $d_2(A, B) = 0$ and $d_1(A, B) = d_3(A, B) = 1/2$ (`main.tex:432-435`).
- `Papers/dombi_additive_properties_certain_sets_2002/RudinShapiro.lean`: generating-series and circle-method proof of **Theorem 1** showing that $r(k, A, n)$ is eventually strictly increasing for every $k > 4$ (`main.tex:66-227`).

## Main Results

| Source Result (`main.tex`) | Lean Declaration (`Papers.dombi_additive_properties_certain_sets_2002.*`) | Module |
| :--- | :--- | :--- |
| §1 Definitions $R_1, R_2, R_3$, $r(k,A,n)$, $A(n)$ (`main.tex:27-40`) | `R1`, `R2`, `R3`, `repCount`, `repCount_two_eq_R1`, `countingFun`, `HasNaturalDensity` | `Defs.lean` |
| §2 Rudin–Shapiro set & density $1/2$ (`main.tex:119`, `227`) | `rsSet`, `countingFun_rsSet_formula`, `rsSet_hasNaturalDensity` | `Defs.lean` |
| §2 Rudin–Shapiro polynomial bounds (`main.tex:82`, `115`, `117`) | `norm_rudinShapiroPolyP_le_of_norm_eq_one`, `norm_rudinShapiroPolyQ_le_of_norm_eq_one`, `norm_rsPoly_le_of_norm_eq_one`, `norm_rsPoly_le_of_norm_le_one` | `Defs.lean` |
| **Theorem 1** (`main.tex:66-68`, `225`) | `theorem1`, `theorem1_rsSet`, `theorem1_rsSet_strictMonoOn` (witness: `repCount_five_rsSet_five`) | `RudinShapiro.lean` |
| §3 Sárközy's question, $i = 1$ (`main.tex:243-251`) | `sarkozy_case_one_impossible` | `Defs.lean` |
| **Lemma 1** (`main.tex:291-317`) | `lemma1_even`, `lemma1_odd`, `lemma1` (counterexample to literal exclusive-or: `lemma1_xor_counterexample`) | `Defs.lean` |
| **Theorem 2** (`main.tex:253-255`) | `theorem2`, `theorem2_tmSets` (witness: `R2_tmSetA_five`) | `Defs.lean` |
| §4 Problem 4 $\mathcal{L}_2$ distances (`main.tex:432-435`) | `l2RepDist_R2_tmSets`, `l2RepDist_R1_tmSets`, `l2RepDist_R3_tmSets` | `Defs.lean` |

## Formalization Notes

1. **Lemma 1 exclusive-disjunction phrasing (`main.tex:291-317`)**: The statement of Lemma 1 reads *"Fix $k \in \mathbb{N}$. Then exactly one of the following two alternatives holds for all $0 \le l \le 2^k - 1$."* Because $R_2(A, m) = R_2(B, m)$ for every $m$ (Theorem 2), alternatives (i) and (ii) actually hold *simultaneously* for all $k \ge 1$ and $0 \le l < 2^k$; in particular, `lemma1_xor_counterexample` verifies that both `lemma1AltI 1 0` and `lemma1AltII 1 0` hold at $k = 1, l = 0$ (where all four counts equal $0$). The proof of Lemma 1 establishes alternative (i) for even $k$ (`lemma1_even`) and alternative (ii) for odd $k$ (`lemma1_odd`), giving the disjunction `lemma1` needed for the induction step of Theorem 2.
2. **Partial Rudin–Shapiro polynomial constant (`main.tex:115`, `117`)**: Within the proof of Theorem 1, Dombi cites Rudin's sharp unit-circle bound $|P_m(z)| \le (2 + \sqrt{2}) m^{1/2}$ and extends it to $|z| \le 1$ by the Maximum Modulus Principle. Our self-contained formalization proves the bound $|P_m(z)| \le (2 + 2\sqrt{2})\sqrt{m}$ on $|z| = 1$ via dyadic block decomposition (`norm_rsPoly_le_of_norm_eq_one`) and extends it to $|z| \le 1$ by Abel summation by parts (`norm_rsPoly_le_of_norm_le_one`). This suffices directly for the circle-method remainder bounds and yields the exact statement of Theorem 1 without weakening any hypothesis or conclusion.
3. **Positive-integer convention (`main.tex:27`, `255`)**: Following Dombi's convention that $\mathbb{N} = \{1, 2, \dots\}$, we define `posNats := {n : ℕ | 0 < n}` and state subset and partition conditions explicitly relative to `posNats`.
4. **Strict monotonicity in Theorem 1 (`main.tex:68`, `123`, `225`)**: Although Theorem 1 states that $r(k, A, n)$ is *"increasing"* for $k > 4$ and $n > n_0(k)$, the proof establishes strict positivity $r(k, A, n) - r(k, A, n - 1) > 0$ (`main.tex:225`). Accordingly, `theorem1_rsSet` and `theorem1` prove strict increase (`repCount k A (n - 1) < repCount k A n` and `StrictMonoOn`), which implies non-decreasing monotonicity as well.
5. **Remark 1 and Section 4 open problems (`main.tex:231-239`, `394-463`)**: Remark 1 is an informal prose remark citing Halász's random-polynomial method without a formal theorem statement, and Problems 1–5 pose open conjectures; the definitions in Section 4 (`repCountLt`, `repCountLe`, `l2RepDist`, `l2RepDistLiminf`) and the proved Thue–Morse $\mathcal{L}_2$ distance values (`main.tex:432-435`) are formalized in `Defs.lean`.
