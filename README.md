# A crossing lemma with constant 2/27 for the independent odd crossing number

[![Lean proof](https://github.com/philipphungerlaender-coder/odd-crossing-lemma-2-27/actions/workflows/verify.yml/badge.svg)](https://github.com/philipphungerlaender-coder/odd-crossing-lemma-2-27/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25832938.svg)](https://doi.org/10.5281/zenodo.25832938)

**Status: proved.** The twenty-nine theorems in [`Challenge.lean`](Challenge.lean) have a complete proof in Lean 4. The proofs use only the three standard axioms of Lean, and [comparator](https://github.com/leanprover/comparator) confirms that they show exactly these statements.

The *independent odd crossing number* iocr(G) of a graph G is the smallest number of pairs of edges that have no common endpoint and cross an odd number of times, taken over all drawings of G in the plane. It is at most the crossing number, the pair crossing number, the odd crossing number and the algebraic crossing number. So every lower bound on this page also holds for these numbers. For drawings on other surfaces than the plane, one topological lemma is proved in the paper and not in Lean, see below.

## Results

**All graphs, constant 2/27 = 1/13.5.** Every graph with n ≥ 1 vertices and e ≥ 1 edges satisfies

> iocr(G) ≥ 2/27 · e³/n² · (1 − 16 · (n/e)^(1/2)).

So every constant below 2/27 is possible if e/n is sufficiently large. For the crossing number this was [known](https://arxiv.org/abs/2612.44886). For the independent odd crossing number the best earlier constants were 1/18 (Nie, December 2026) and [8/135](https://github.com/philipphungerlaender-coder/odd-crossing-lemma). No constant larger than 8/(9π²) ≈ 0.0901 is possible (Pach and Tóth), and 2/27 ≈ 0.0741.

**Bipartite graphs.** If the classes have m₁ ≥ 1 and m₂ ≥ 1 vertices and m is the larger one of these numbers, then

> iocr(G) ≥ 1/27 · e³/(m₁m₂) · (1 − 15 · (m/e)^(1/4)).

**Bounds with the degrees.** Let d(v) be the degree of the vertex v. For every real number s with 1 ≤ s ≤ (n − 1)/2 we have

> iocr(G) ≥ 2s²(e − 2sn + 2s²) − s(e − sn) − 1/8 · Σ d(v)(d(v) − 1).

The largest terms are the same as in the best known bound for the crossing number, and the bound is almost sharp for complete graphs. There is a similar bound with two parameters for bipartite graphs. For regular graphs with c = e/n they give

> iocr(G) ≥ 2/27 · e³/n² · (1 − 39/(4c)), and iocr(G) ≥ 4/27 · e³/n² · (1 − 39/(8c)) if G is bipartite.

**Other surfaces.** Let S be a closed connected surface of Euler genus h (h = 1 for the projective plane, h = 2 for the torus and the Klein bottle).

- For the projective plane, the torus and the Klein bottle, the two bounds above and the bounds for regular graphs are true without any change.
- For every such surface and every k < 2/27, the independent odd crossing number on S is at least k · e³/n² if e/n is sufficiently large and e/n² is sufficiently small. It is at least 3/(64(h + 1)²) · e³/n² for all graphs with e ≥ 100(h + 1)²n.
- For complete graphs we get lower bounds that are, for large n, larger than the earlier bounds for the crossing number on the projective plane, the torus and the Klein bottle by factors of about 1.6, 1.7 and 2.0.
- For complete bipartite graphs with m ≥ 3 and n vertices in the classes the independent odd crossing number on S is at least (m − 2)²n²/(4(m − 2 + h)) − (m − 1)(m − 2)n/4. For m = 3 and m = 4 the coefficient of n² is best possible.

For the crossing number itself there are bounds on every closed connected surface that do not contain the degrees, see *Crossing numbers on closed surfaces and a conjecture of Ho* (in preparation).

In Lean these statements are proved for a matrix with entries 0 and 1 that has a certain form (`IsCrossingMatrix`). Lemma 23 in the paper says that every drawing on S gives such a matrix, and that its entries tell which pairs of edges cross an odd number of times. For the plane this lemma is part of the formal proof, for the other surfaces it is not.

**A theorem about tournaments.** The main step is the following statement. Let T be a tournament with N vertices, and let 1 ≤ b < N. We take n copies of every vertex and assign different elements of an infinite field K of characteristic 2 to them. Let A be the space of all vectors with nN coordinates, one for every copy, and let C be the space of the vectors of the values of all polynomials of degree less than nb. For a set S of vertices let E(S) be the subspace {(c, [1_S c]) : c ∈ C} of C ⊕ A/C, where 1_S replaces the coordinates outside of S by 0. For suitable elements of K and all subspaces F of C ⊕ A/C, the sum of the dimensions of F ∩ E(S) for the 2N sets S = N(q) and S = N[q] is at most 2b · dim F + o(n). So these subspaces form a semistable system up to a small error. For graphs instead of tournaments the statement is false.

The paper is in [`paper/`](paper/crossing-lemma-2-27.pdf). It also contains remarks and comparisons that are not part of the formal proof; they are listed at the end of Section 1.

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed:

```
git clone https://github.com/philipphungerlaender-coder/odd-crossing-lemma-2-27
cd odd-crossing-lemma-2-27
lake exe cache get
lake build
```

On two processor cores `lake build` takes about five minutes. The library uses Lean 4.34.1 and Mathlib.

To see what is proved, it is enough to read `Challenge.lean`: about 180 lines of definitions, followed by the twenty-nine statements. That the proofs show exactly these statements is checked by comparator. The full check (Linux only) is in [`verify.yml`](.github/workflows/verify.yml). It builds the proof in a sandbox, compares all definitions and statements with `Challenge.lean`, checks the axioms, and checks the proof with the kernel of Lean and with the two independent kernels nanoda and con-ron. It runs after every change of this repository.

| Paper | Theorem in [`Challenge.lean`](Challenge.lean) (namespace `OddCrossing`) | Statement |
|---|---|---|
| Section 1 | `independentOddCrossingNumber_le` | iocr(G) ≤ cr(G) |
| Theorem 1(a) | `crossing_lemma` | all graphs, with the explicit error term |
| Theorem 1(b) | `crossing_lemma_bipartite` | bipartite graphs, with the explicit error term |
| Corollary 2 | `crossing_lemma_constant`, `crossing_lemma_constant_bipartite` | every constant below 2/27, and below 1/27 with respect to e³/(m₁m₂) |
| Theorem 3 | `parameter_bound`, `parameter_bound_bipartite` | bounds with the degrees and with free parameters |
| Corollary 4 | `degree_bound`, `degree_bound_bipartite` | the same without parameters |
| Corollary 5 | `regular_bound`, `regular_bound_bipartite` | regular graphs |
| Theorem 6 | `tournament_semistable` | the theorem about tournaments |
| Theorem 18 | `matrix_pairs_bound`, `pairs_bound` | the main inequality for a matrix (for every Euler genus) and for a drawing of a bipartite graph in the plane |
| Theorem 24(a), (b) | `surface_parameter_bound`, `surface_parameter_bound_bipartite` | the bounds with free parameters for every Euler genus |
| Theorem 24(c) | `surface_crossing_lemma`, `surface_crossing_lemma_bipartite`, `surface_crossing_lemma_constant`, `surface_crossing_lemma_constant_bipartite`, `surface_degree_bound`, `surface_degree_bound_bipartite`, `surface_regular_bound`, `surface_regular_bound_bipartite` | Theorem 1 and Corollaries 2, 4 and 5 for the projective plane, the torus and the Klein bottle |
| Theorem 25(a), (b) | `surface_bound_every_genus`, `surface_constant_every_genus` | every closed connected surface |
| Corollary 26 | `surface_complete_graph`, `surface_complete_bipartite` | complete and complete bipartite graphs |
| Corollary 28 | `surface_complete_bipartite_small` | complete bipartite graphs with a small class |

A graph has a finite set of vertices and a finite set of edges, without loops and multiple edges. In a drawing the vertices are different points of the plane, and every edge is an injective continuous path between its endpoints that contains no other vertex. The interiors of two edges have only finitely many common points, the edges cross properly at each of them, and no three edges cross at the same point. Edges with a common endpoint may cross. These are the definitions from OpenAI's formal proof for complete graphs. The statements about earlier work on this page are not part of the formal proof.

## Where the steps of the proof are

| Paper | Step | Lean | File in `OddCrossing/` |
|---|---|---|---|
| Section 1 | Definitions for drawings | `crossings`, `oddPairs`, `independentOddCrossingNumber`, `degree` | `Defs.lean`; graphs and drawings in `OAI/Combinatorics/CompleteCrossing/Drawing.lean` |
| Section 1 | iocr(G) ≤ cr(G) | `independentOddCount_le` | `Drawing/Matrix.lean` |
| Theorem 1(a) | All graphs, by induction on the number of vertices | `graph_explicit_bound`, `explicit_aux` | `Graphs/AllGraphs.lean` |
| Theorem 1(b) | Bipartite graphs, by induction with three cases | `bipartite_explicit_bound`, `bipartite_explicit_aux`, `case_one`, `case_two`, `case_three` | `Graphs/Bipartite.lean`, `Graphs/BipartiteMatrix.lean` |
| Corollary 2 | Every constant below 2/27 and below 1/27 | `graph_constant_bound`, `bipartite_constant_bound` | `Graphs/AllGraphs.lean`, `Graphs/Bipartite.lean` |
| Theorem 3 | The bounds with free parameters | `graph_parameter_bound`, `bipartite_parameter_bound` | `Graphs/AllGraphs.lean`, `Graphs/Bipartite.lean` |
| Corollary 4 | The bounds in terms of the degrees | `graph_degree_bound`, `bipartite_degree_bound` | `Graphs/AllGraphs.lean`, `Graphs/Bipartite.lean` |
| Corollary 5 | Regular graphs | `graph_regular_bound`, `bipartite_regular_bound` | `Graphs/AllGraphs.lean`, `Graphs/Bipartite.lean` |
| Theorem 6 | The theorem on tournaments; the same theorem in the dual space | `exists_semistable_points`; `exists_dual_points` | `Tournament/Theorem.lean`, `Tournament/Semistable.lean` |
| Section 2.1 | Data: the subspace F_n(𝔡) and the numbers deg, z, f, g_S and Ψ (`gMax` is g_S + z) | `dataSpace`, `deg`, `zMax`, `fVal`, `gMax`, `psiVal` | `Tournament/ConstantData.lean` |
| Lemma 7 | The recursion for the averages | `boundFun_step`, `sum_wordSol_bound` | `Tournament/MomentSystems.lean` |
| Lemma 8 | The dimension of the space of solutions: lower bound and points for the upper bound | `sum_finrank_le_momSol_bot`, `exists_nodes` | `Tournament/MomentSystems.lean` |
| Lemma 9 | The excess of the subspace F_n(𝔡): upper and lower bound | `excess_dataSpace_le`, `le_excess_dataSpace` | `Tournament/ConstantData.lean`, `Tournament/GlueData.lean` |
| Lemmas 10, 11 | Every subspace is almost given by a datum | `excess_le_of_valSpace`, `valSpace_eq_dataSpace`, `exists_family` | `Tournament/MomentSystems.lean`, `Tournament/ConstantData.lean` |
| Lemma 12 | The intersection of the subspaces for two data | `glue`, `dataSpace_inf_le` | `Tournament/GlueData.lean` |
| Section 2.5 | The bound for all subspaces if the datum is extremal | `exists_points` | `Tournament/StableRows.lean` |
| Lemma 13 | An extremal datum that is reduced | `exists_extremal` | `Tournament/ExtremalData.lean` |
| Lemma 14 | A common maximizer for N(q) and N[q] | `exists_common_max` | `Tournament/DualData.lean` |
| Lemma 15(a), (b) | Stability | `Extremal.sum_inf_le`, `Extremal.lt_sum_quotient` | `Tournament/StableRows.lean` |
| Lemma 16(a), (b) | The dual datum | `StableData.dual_neg`; `StableData.psiVal_dual`, `StableData.dualSub_isMax` | `Tournament/DualData.lean` |
| Section 2.9 | The bilinear form and the contradiction | `Extremal.exists_glue`, `StableData.beta_eq_zero`, `psiVal_nonpos` | `Tournament/GlueData.lean`, `Tournament/DualData.lean`, `Tournament/Semistable.lean` |
| Section 3.1 | Crossing matrices: the definition for all graphs and every genus; the conditions (J1) and (J2) in terms of the tails and heads | `HasCrossingForm`, `IsCrossingMatrix`, `oddEntries`; `BipartiteCrossingMatrix` | `Defs.lean`, `Pairs/CrossingMatrix.lean` |
| Lemma 17 | Every drawing gives a crossing matrix, and also a crossing matrix for every bipartite subgraph | `exists_parityForm`; `exists_crossingMatrix`, `crossingMatrix_of_ends` | `Drawing/Parity.lean`, `Drawing/Matrix.lean` |
| Theorem 18 | The main inequality for crossing matrices: integers r, real numbers r; in terms of the graph | `integer_bound`, `real_bound`; `bipartite_matrix_bound` | `Pairs/IntegerBound.lean`, `Pairs/RealBound.lean`, `Graphs/Bipartite.lean` |
| Lemma 19 | The rank inequality for block matrices: the square; the linear form | `sq_sum_blockRank_le`; `le_sum_blockRank_ne` | `Pairs/BlockRank.lean` |
| Lemma 20(a) | The rank of the whole form | `testMap_headMap`, `finrank_ker_headMoment`, `finrank_range_valueMap`, `le_sum_blockRank_ne_of_le` | `Pairs/CopyForm.lean`, `Pairs/BlockRank.lean` |
| Lemma 20(b) | The ranks of the blocks for different tails; both parts together | `finrank_map_pairForm_le`, `sum_card_copies`; `pair_bound` | `Pairs/CopyForm.lean`, `Pairs/IntegerBound.lean` |
| Proposition 21 | One star; common points for all stars | `star_rank`; `exists_common_points`, `exists_common_points'` | `Pairs/StarRank.lean`, `Pairs/CommonPoints.lean` |
| Section 3.5 | From integers r to real numbers r | `crossingMatrix_twin`, `oddCard_twin_le`, `real_bound_factors` | `Pairs/CrossingMatrix.lean`, `Pairs/RealBound.lean` |
| Section 4.2 | The random partition of all vertices; the inequality for all r > 0 | `partition_bound_parameter`; `real_bound_weak` | `Graphs/Partitions.lean`, `Pairs/RealBound.lean` |
| Proposition 22 | The random partition with the set U | `partition_bound`, `partition_bound_best`, `oddEntries_sub` | `Graphs/Partitions.lean`, `Graphs/AllGraphs.lean` |
| Lemma 23 | Only the algebraic part: the matrix with the additional term ω(y_f, y_g) satisfies the conditions | `isCrossingMatrix_parityForm` | `Drawing/Matrix.lean` |
| Theorem 24 | The theorems for Theorems 1, 3 and 18 and Corollaries 2, 4, 5 above are proved for every genus γ, or for γ ≤ 2; the bound after Theorem 24 for h > 2 | `graph_parameter_bound`, `bipartite_parameter_bound`, `graph_explicit_bound`; `graph_degree_bound_genus` | `Graphs/AllGraphs.lean`, `Graphs/Bipartite.lean` |
| Theorem 25(a) | A crossing lemma with an explicit constant for every genus | `graph_small_constant`, `small_constant_aux`, `partition_bound_beta` | `Graphs/AllSurfaces.lean` |
| Theorem 25(b) | Every constant below 2/27 for every genus | `graph_constant_every_genus`, `high_genus_bound` | `Graphs/AllSurfaces.lean` |
| Corollary 26 | Complete graphs and complete bipartite graphs | `graph_complete_bound`, `bipartite_complete_bound` | `Graphs/Complete.lean` |
| Inequality (41) | The rank inequality with the factors 2 and 2 | `sum_blockRank_self_le_lt`, `two_mul_sum_blockRank_self_le` | `Pairs/BlockRank.lean` |
| Lemma 27 | One edge at every vertex of the second class is separated; the same inequality for any division of the edges at every vertex into two sets | `real_bound_heads`, `exists_headSplit`; `HeadSplit`, `headTerm`, `real_bound_split` | `Graphs/SmallClass.lean`, `Pairs/CrossingMatrix.lean`, `Pairs/RealBound.lean` |
| Corollary 28 | Complete bipartite graphs with a small class | `complete_bipartite_small` | `Graphs/SmallClass.lean` |

In the Lean files for the theorem about tournaments the letter `b` stands for N − b and the letter `r` for b, because the proof is carried out in the dual space. Section 6 of the paper lists the differences between the text and the formal proof.

The files in `OddCrossing/` and `Solution.lean` contain about 9,600 lines. Five of the files in `OddCrossing/Drawing/` are the same as in the [repository for the constant 8/135](https://github.com/philipphungerlaender-coder/odd-crossing-lemma). The 176 files in `OAI/` are unchanged copies from [openai/math](https://github.com/openai/math), see [`NOTICE`](NOTICE). They are used for the definitions of graphs and drawings (`Drawing.lean`) and for the existence of a drawing of every graph (`CirclePlacement.lean`); the other files are imported by these two.

## Use of AI

The author initiated and directed this work, and he decided which questions were pursued and which results are in the paper. The large language model Claude Opus 5.6 (Anthropic) developed most of the mathematical arguments, wrote the new parts of the Lean proof, searched the literature and drafted the text. The other arguments come mainly from earlier work, which is cited in the paper. Smaller parts were done with Claude Fable 5.2 and Claude Opus 5.5 (Anthropic). Claude Fable 5.2, GPT-6.3 Astra (OpenAI) and Gemini 4 Neon (Google) checked a draft in separate sessions. The author assumes responsibility for all content. Details are in the section "Tool and computational resource disclosure" of the paper.

## License

Lean files: Apache License 2.0, see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Paper: CC BY 4.0.
