# Short odd cycles and infinite chromatic number

**No.** There is a graph of uncountable chromatic number in which every
triangle-free subgraph has a countable proper coloring. Taking the cutoff
to be three disproves the proposed preservation property.

This is an independent, AI-assisted Lean 4 proof for
[JSP-000608](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0601-0700.md#JSP-000608),
the question of Erdős and Hajnal indexed as [Erdős 740](https://www.erdosproblems.com/740).
The catalog gives the question in prose. The declaration
[`Erdos740.erdos_740`](JSP000608.lean) uses the
[Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/1cb942dd555764d5e0f3e6c52f8fe9410107b3c8/FormalConjectures/ErdosProblems/740.lean#L47-L52)
verbatim, including the arbitrary universe. We use its cardinal-valued chromatic
number and quantify over all subgraphs, allowing both vertex and edge deletion.

## Mathematical proof

Johan Land gave the negative answer in
[*A sequence-tree obstruction to preserving uncountable chromatic number*](https://github.com/beetree/math_erdos_740/blob/e7f5cced536709a0f8053c972ef5aff7bc81a727/erdos_740_full_proof.tex)
(6 September 2026, Sections 2–5). That work has a
[companion Lean formalization](https://github.com/beetree/math_erdos_740/tree/e7f5cced536709a0f8053c972ef5aff7bc81a727).
We use Land’s idea of coloring from an earlier neighbor. The construction
and Lean proof here use partial functions and Zorn’s lemma.

Let $L$ be a set of labels. Vertices are relations $A\subseteq L\times\mathcal P(L)$.
Write $D(A)$ for the first projection. Draw an arrow $A\to B$ with label $i$
if $B$ is a partial function, $A\subseteq B$, $i\notin D(A)$, and
$(i,D(A))\in B$. Forget directions and labels to form a simple graph.
The fresh label prevents a loop.

**Lower bound.** Suppose $f$ properly colors the graph with labels in $L$.
Call a partial function $A$ good if every pair in it has the form
$(f(B),D(B))$ for some $B\subseteq A$ with $f(B)\notin D(B)$.
Unions of chains are good because any two records occur together in a
chain member and each record keeps its witness. The empty chain also works.
Zorn’s lemma gives a maximal good $A$. Every label in $D(A)$ comes from a
witness $B$ with an arrow to $A$, so it differs from $f(A)$.
We can therefore adjoin $(f(A),D(A))$, witnessed by $A$ itself. This strictly
extends $A$, a contradiction. Thus the chromatic cardinal exceeds $|L|$.

**Upper bound on subgraphs.** In any triangle-free subgraph, give a vertex
one of its retained incoming labels, or a separate color if there is none.
If the ends of a retained arrow $A\to B$ get the same color, that color must
be a label $j$. Choose retained arrows $P\to A$ and $Q\to B$ labeled $j$.
The partial function $B$ contains both records at $j$, hence $D(P)=D(Q)$.
Since $P$ and $Q$ are both subrelations of $B$, equality of domains forces
$P=Q$. All three edges of the resulting triangle belong to the subgraph.

Take $L$ to be a universe lift of the natural numbers. The extra color leaves
the palette countable. The result requires no restriction on the size of the
vertex set and no continuum hypothesis. The proof needs only the strict gap
at the countable cardinal.

## Reproduction

Use the pinned Lean and Mathlib v4.34.1 releases. From a clean checkout run

```sh
lake exe cache get
lake build
lake env leanchecker --verbose JSP000608
lake env lean JSP000608.lean
printf 'import JSP000608\n#print axioms Erdos740.erdos_740\n' | lake env lean --stdin
```

The default build includes the entire proof. The main declarations are
`Erdos740.host_lower`, `Erdos740.subgraph_upper`, `Erdos740.obstruction`
and `Erdos740.erdos_740`. Only Lean’s standard classical axioms are needed.

Original proof and exposition by Lluis Eriksson with OpenAI Codex assistance.
See [LICENSE](LICENSE) for the MIT license and [NOTICE](NOTICE) for the
attribution and terms of the statement material.
