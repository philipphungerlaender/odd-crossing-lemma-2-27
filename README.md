# A crossing lemma with constant 2/27 for the independent odd crossing number

[![Lean proof](https://github.com/philipphungerlaender-coder/odd-crossing-lemma-2-27/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/odd-crossing-lemma-2-27/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25832938.svg)](https://doi.org/10.5281/zenodo.25832938)

**Status: proved.** The seventeen theorems in [`Challenge.lean`](Challenge.lean) have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and [comparator](https://github.com/leanprover/comparator) confirms that they show exactly these statements.

The *independent odd crossing number* iocr(G) of a graph G is the smallest number of pairs of edges that have no common endpoint and cross an odd number of times, taken over all drawings of G in the plane. It is at most the crossing number, the pair crossing number, the odd crossing number and the algebraic crossing number. So every lower bound on this page also holds for these numbers. We write C(n, k) for the binomial coefficients.

## Results

**All graphs.** Let G be a graph with n vertices and e edges. For every integer r with 1 ≤ r < n we have

> iocr(G) ≥ C(r, 2) · (e − (r + 1)n + C(r + 2, 2)).

**Bipartite graphs.** Let G be a bipartite graph with e edges and with m and n vertices in the two classes. For all integers p, q ≥ 0 with p < m or q < n we have

> iocr(G) ≥ pq · (e − (q + 1)m − (p + 1)n + (p + 1)(q + 1)).

For the crossing number these bounds were [known](https://arxiv.org/abs/2612.44886). For the independent odd crossing number Nie proved them for r ≤ 4 and for p ≤ 3 or q ≤ 3 in December 2026. They contain the lower bounds for K<sub>n</sub> and for K<sub>m,n</sub> from the conjectures of Harary and Hill and of Zarankiewicz. For the crossing number these lower bounds were first proved by OpenAI, and for the independent odd crossing number by Schaefer and Štefankovič.

**The crossing lemma, constant 2/27 = 1/13.5.** For every graph with n ≥ 1 vertices and e ≥ 3n edges we have

> iocr(G) ≥ e(e − 3n)(2e − 3n)/(27n²).

This is the same bound as for the crossing number, and it has the form 2/27 · e³/n² · (1 − 3n/e)(1 − 3n/(2e)). So every constant below 2/27 is possible if e/n is sufficiently large. Version 1 of this project proved this with a larger error term, 1 − 16 · (n/e)^(1/2). Before that, the best constants for the independent odd crossing number were 1/18 (Nie, December 2026) and [8/135](https://github.com/philipphungerlaender-coder/odd-crossing-lemma). No constant larger than 8/(9π²) ≈ 0.0901 is possible (Pach and Tóth), and 2/27 ≈ 0.0741.

**The crossing lemma for bipartite graphs.** For every bipartite graph with N ≥ 1 vertices and e edges we have

> iocr(G) ≥ (e − 2N)(2e − N)²/(27N²).

So every constant below 4/27 is possible if we compare with e³/N². If the classes have m ≥ 1 and n ≥ 1 vertices and if e ≥ m + n, then

> iocr(G) ≥ (e − m − n)³/(27mn) − (m² + mn + n²)/(12mn) · (e − m − n) − (m + n)/8,

and every constant below 1/27 is possible if we compare with e³/(mn).

**Few odd crossings on every edge.** If a graph with n vertices has a drawing in which every edge crosses at most k edges without a common endpoint an odd number of times, then it has at most (9 + 3√(12k + 1))/4 · n edges, and at most (3 + √(13.5k + 1))/2 · n edges if it is bipartite. For drawings with at most k crossings on every edge these bounds were known.

**Chromatic number.** For every graph G with chromatic number c ≥ 18 we have iocr(G) ≥ iocr(K<sub>c</sub>). The corresponding statement for the crossing number and for all c is Albertson's conjecture, and a recent preprint of Sadhu contains a proof.

**A theorem about tournaments.** The main step is a proof of a conjecture of Schulze (Conjecture D). Let T be a tournament with A + B + 1 vertices, where A, B ≥ 1. We take one variable x<sub>p</sub> for every vertex p and consider the field K of rational functions in these variables over the field with two elements. Let c<sub>p</sub> be the product of the numbers 1/(x<sub>p</sub> + x<sub>q</sub>) for all vertices q ≠ p. Then the bilinear form

> Φ(f, g) = Σ c<sub>p</sub>c<sub>q</sub> (x<sub>p</sub> + x<sub>q</sub>) f(x<sub>p</sub>, x<sub>q</sub>) g(x<sub>q</sub>, x<sub>p</sub>), where the sum runs over all arcs p → q of T,

is nonsingular on the space of all polynomials over K in two variables whose degree is less than A in the first and less than B in the second variable. Schaefer and Štefankovič proved this if A and B differ by at most 1, and Schulze proved many other cases. By a theorem of Nie the conjecture implies the bounds above.

The written proof of this theorem takes about three pages. We take an element f ≠ 0 of the radical and divide it by the largest possible power (X + Y)<sup>k</sup>. We compare the quotient h with the same polynomial after a displacement of at most k + 1 of the variables. This comparison is symmetric up to a term that begins with the square of c<sub>v</sub>h(x<sub>v</sub>, x<sub>v</sub>). On the other hand, we can choose f such that nothing changes if we displace all variables by the same amount. It follows that h(x<sub>v</sub>, x<sub>v</sub>) = 0 for every vertex v, and so h is 0 on the diagonal X = Y. This contradicts the choice of k.

**Other surfaces.** On every closed connected surface the bounds for all graphs and for bipartite graphs hold with an additional term for the Euler genus. This is proved in [Crossing numbers on closed surfaces and a conjecture of Ho](https://github.com/philipphungerlaender-coder/crossing-numbers-on-surfaces), version 2.

The paper is in [`paper/`](paper/crossing-lemma-2-27.pdf). It also contains remarks and comparisons that are not part of the formal proof; they are listed at the end of Section 1.

## Changes in version 2

- The proof is new. Version 1 used a theorem about tournaments with an error term (`tournament_semistable`). It is not needed any more and is not part of this version. It can be found in version 1.
- The bounds for all graphs and for bipartite graphs hold for all parameters, and the crossing lemma has the same explicit form as for the crossing number. The explicit bounds of version 1 with the factors 1 − 16 · (n/e)^(1/2) and 1 − 15 · (m/e)^(1/4) follow from it.
- The results about other surfaces have moved to the paper on [crossing numbers on closed surfaces](https://github.com/philipphungerlaender-coder/crossing-numbers-on-surfaces), where they are proved in a stronger form.
- The project now uses Lean 4.37.1 (version 1: Lean 4.34.1). It has about 8,900 lines, and it does not use files from OpenAI's project any more, except for the definitions of graphs and drawings.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/odd-crossing-lemma-2-27
cd odd-crossing-lemma-2-27
lake exe cache get
lake build
```

On two processor cores `lake build` takes about one minute. The library uses Lean 4.37.1 and Mathlib.

To see what is proved, it is enough to read `Challenge.lean`: about 30 lines of definitions for tournaments with the theorem about them, about 100 lines of definitions for graphs and drawings, and the other sixteen statements. That the proofs show exactly these statements is checked by comparator. The full check (Linux only) is in [`verify.yml`](.github/workflows/verify.yml). It builds the proof in a sandbox, compares all definitions and statements with `Challenge.lean`, checks the axioms, and checks the proof with the kernel of Lean and with the two independent kernels nanoda and con-ron. It runs after every change of this repository.

| Paper | Theorem in [`Challenge.lean`](Challenge.lean) (namespace `OddCrossing`, `conjecture_D` in the namespace `ConjectureD`) | Statement |
|---|---|---|
| Section 1 | `independentOddCrossingNumber_le` | iocr(G) ≤ cr(G) |
| Theorem 1(a) | `all_graphs` | all graphs, every integer r |
| Theorem 1(b) | `bipartite_graphs` | bipartite graphs, all integers p and q |
| after Theorem 1 | `complete_graph`, `complete_bipartite` | the lower bounds for K<sub>n</sub> and K<sub>m,n</sub> |
| Theorem 2 | `conjecture_D` | the theorem about tournaments |
| Corollary 3(a), (b), (c) | `crossing_lemma`, `crossing_lemma_bipartite`, `crossing_lemma_classes` | the crossing lemma |
| Corollary 4(a) | `crossing_lemma_ratio`, `crossing_lemma_constant` | graphs with at least cn edges; every constant below 2/27 |
| Corollary 4(b) | `crossing_lemma_bipartite_ratio`, `crossing_lemma_constant_bipartite` | bipartite graphs with N vertices and at least cN edges; every constant below 4/27 |
| Corollary 4(c) | `crossing_lemma_constant_classes` | every constant below 1/27 with respect to e³/(mn) |
| Corollary 5 | `few_odd_crossings`, `few_odd_crossings_bipartite` | few odd crossings on every edge |
| Corollary 6 | `albertson` | graphs with chromatic number at least 18 |

A graph has a finite set of vertices and a finite set of edges, without loops and multiple edges. In a drawing the vertices are different points of the plane, and every edge is an injective continuous path between its endpoints that contains no other vertex. The interiors of two edges have only finitely many common points, the edges cross properly at each of them, and no three edges cross at the same point. Edges with a common endpoint may cross. These are the definitions from OpenAI's formal proof for complete graphs. The statements about earlier work on this page are not part of the formal proof.

## Where the steps of the proof are

The proof of the theorem about tournaments follows the text. Instead of power series it uses polynomials, and it works with the more general form with weights from the remark at the end of Section 2.

| Paper | Step | Lean | File in `ConjectureD/` |
|---|---|---|---|
| Section 1 | The field of rational functions; tournaments; the form Φ | `RatFun`, `var`; `IsTournament`; `weight`, `form` | `Defs.lean` |
| Equation (3) | Interpolation | `sum_weight` | `LocalForm.lean` |
| Section 2, the polynomial h | Coefficients in the sums of two variables, and the division by the largest power of X + Y; equations (4) and (5) | `exists_solution`; `bi_div_pow` | `Translation.lean`; `Polynomials.lean` |
| Lemma 7(a) | For the two systems | `gsum_vanish`, `gsum_vanish'` | `TwoSystems.lean` |
| Lemma 7(b) | The symmetry | `gsum_swap` | `TwoSystems.lean` |
| Section 2, one vertex | The sum Θ for two systems, without denominators; for the displaced variables | `theta`; `TT` | `Comparison.lean`; `Displacement.lean` |
| Property (i) | A larger set S gives the same value | `theta_insert`; `res_TT_eq` | `Comparison.lean`; `Displacement.lean` |
| Property (ii) | The value is 0 for s_v = 0 | `theta_zero`; `res_TT_zero` | `Comparison.lean`; `Displacement.lean` |
| Property (iii) | Exchanging x and y | `theta_swap`; `TT_swap`; `coeff_eq` | `Comparison.lean`; `Displacement.lean`; `Theorem.lean` |
| Property (iv) | All variables are displaced by the same amount | `theta_translate`; `trans_coeff` | `Comparison.lean`; `Theorem.lean` |
| Equation (6) | The polynomial Θ(x; s) and the substitution s_u = ε | `same_monomial`, `dd_zero` | `Theorem.lean` |
| End of the proof, and the remark with weights at the end of Section 2 | The determinant of the matrix of Φ is not 0; the theorem for the form with weights (this statement is not in `Challenge.lean`), and Theorem 2 as a special case; the same for elements that are algebraically independent | `det_polyMatrix_ne_zero`; `conjecture_D_weights`, `conjecture_D`; `radical_eq_bot`, `radical_var_eq_bot` | `Theorem.lean` |

The formal proof of Theorem 1 does not use the transfer theorem of Nie. It follows the proof in Section 4 of the paper on [crossing numbers on closed surfaces](https://github.com/philipphungerlaender-coder/crossing-numbers-on-surfaces) (version 2), for the plane.

| Step | Lean | File in `OddCrossing/` |
|---|---|---|
| Graphs and drawings in the plane; the independent odd crossing number; the properties of the matrix J of a drawing | `Graph`, `AdmissibleDrawing`; `independentOddCrossingNumber`; `IsCrossingMatrix` | `Drawing/Basic.lean`; `Defs.lean` |
| Every graph has a drawing | `exists_drawing` | `Drawing/Exists.lean` |
| iocr(G) ≤ cr(G): a drawing has at least as many crossings as pairs of edges that have no common endpoint and cross an odd number of times | `independentOddCount_le`; `independentOddCrossingNumber_le` | `Drawing/Matrix.lean`; `Theorems.lean` |
| Continuous square roots along an interval and on a rectangle; the parity of the crossings of two edges without a common endpoint | `exists_root`, `ratio`, `exists_root_rect`; `turn_embedded`; `turn_strip`; `turn_count`; `turn_crossings` | `Drawing/SquareRoot.lean`; `Drawing/Turn.lean`; `Drawing/Strip.lean`; `Drawing/Count.lean`; `Drawing/Arcs.lean` |
| The matrix J of a drawing; the tournaments at the vertices | `exists_parityForm`, `parityForm_adjacent`; `exists_crossingMatrix`, `exists_best_matrix` | `Drawing/Parity.lean`; `Drawing/Matrix.lean` |
| The potentials of a cycle; the pairing of two cycles is 0 | `exists_potential`; `Cross.pairs` | `Graphs/Matrix.lean`; `Graphs/Cross.lean` |
| Symmetric polynomials; their dimension; zeros; the exchange lemma | `Sy`, `zero_count`; `finrank_Sy`; `exchange_inj`, `exchange_surj` | `Graphs/Lines.lean`; `Graphs/Dimension.lean`; `Graphs/Exchange.lean` |
| The same for polynomials with bounded degree in each variable, in the namespace `OddCrossing.Grid` | `Gr`, `zero_count`; `finrank_Gr`; `exchange_inj`, `exchange_surj` | `Graphs/Grid.lean`; `Graphs/Dimension.lean`; `Graphs/GridCorner.lean` |
| Chains with moment conditions; families of polynomials at the vertices; their dimensions | `adm`, `mot`, `triv`, `finrank_adm`, `finrank_triv` | `Graphs/Motions.lean`; `Graphs/GridCount.lean` |
| Isotropic subspaces; the inequality if the kernel is 0 | `finrank_isotropic`, `finrank_values_le`; `Cross.isotropic`, `Cross.count`; `count_of_kernel` | `Graphs/LinearAlgebra.lean`; `Graphs/Count.lean`; `Graphs/GridCount.lean` |
| The equations at a vertex; here the theorem about tournaments is used | `local_solution`; `ratCross_radical` | `Graphs/Star.lean`; `Graphs/Bipartite.lean` |
| All graphs: the argument at a vertex; the kernel is 0; the reduction to vertices of large degree; the inequality for matrices | `potential_factor`, `chain_quotient`; `local_zero_of_radical`, `kernel_of_radical`; `odd_count`, `odd_induced`, `odd_bound` | `Graphs/Vertex.lean`; `Graphs/LinesLocal.lean`; `Graphs/AllGraphs.lean` |
| Bipartite graphs: the same steps for the vertices of one class | `potential_true`; `local_zero_of_radical`, `kernel_of_radical`; `odd_count_bipartite`, `odd_induced_bipartite`, `odd_bound_bipartite` | `Graphs/GridKernel.lean`; `Graphs/GridLocal.lean`; `Graphs/Bipartite.lean` |
| Deleting vertices; the number of edges of complete graphs | `IsCrossingMatrix.subgraph`, `card_inside_erase`; `complete_edges`, `complete_bipartite_edges` | `Graphs/Subgraphs.lean` |
| Theorem 1 | `all_graphs`, `bipartite_graphs` | `Theorems.lean` |
| Corollaries 3 to 5; if every edge crosses at most k edges without a common endpoint an odd number of times, then iocr(G) ≤ ke/2 | `crossing_lemma`, `crossing_lemma_bipartite`, `crossing_lemma_classes`; `two_mul_independentOddCrossingNumber_le`, `few_odd_crossings`, `few_odd_crossings_bipartite` | `Corollaries.lean` |
| Corollary 6: a smallest induced subgraph that cannot be colored with c − 1 colors; disjoint pairs of vertices that are not joined; two bounds for the number of edges; the proof | `induced_bound`, `le_degree`; `exists_maximal_pairs`, `FreePairs.lt_card`; `edges_lower`; `albertson` | `Chromatic.lean` |

The project contains about 8,900 lines of Lean, and about 3,500 of them are new compared with version 1 and with the formal proofs for the [crossing number](https://github.com/philipphungerlaender-coder/crossing-lemma), for the [constant 8/135](https://github.com/philipphungerlaender-coder/odd-crossing-lemma) and for [other surfaces](https://github.com/philipphungerlaender-coder/crossing-numbers-on-surfaces) (version 1). The definitions of graphs and drawings come from [openai/math](https://github.com/openai/math), see [`NOTICE`](NOTICE).

## Use of AI

The author initiated and directed this work, and he decided which questions were pursued and which results are in the paper. The large language model Claude Opus 5.6 (Anthropic) developed most of the mathematical arguments, wrote the new parts of the Lean proof, searched the literature and drafted parts of the text. The other arguments come mainly from earlier work, which is cited in the paper. The proof of the theorem about tournaments was found and written with Claude Opus 5.6, after preliminary results to which Claude Fable 5.2 (Anthropic) contributed, and Claude Fable 5.2 checked it independently. Most of the other text was written with Claude Fable 5.2. Claude Fable 5.2 and GPT-6.3 Astra (OpenAI) checked a draft in separate sessions. The author assumes responsibility for all content. Details are in the section "Tool and computational resource disclosure" of the paper.

## License

Lean files: Apache License 2.0, see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Paper: CC BY 4.0.
