# Lean proof of the 3412/213 cyclic-permutation conjecture

**PROVED · Unrefereed · AI-assisted.** The main theorem is `Archer.archer_enumeration`. It concerns every cycle length. It proves existence and uniqueness of the normalized square root and identifies the cycle enumerator using that root. [Main theorem](ArcherCycle.lean) · [Mathematical proof](../proof.pdf)

## The statement Lean checks

A single cycle on the labels $0,\ldots,k$ has a unique cycle word starting at 0. In the code, `w` denotes the remaining $k$ letters. The predicate `ValidCycle k w` requires that those letters permute $1,\ldots,k$, that the full word avoids 213, and that its one-line successor list avoids 3412. The successors are defined by the directed edges between neighboring letters and the final edge back to 0. Both pattern tests use ordered subsequences with strict inequalities. Increasing every label by one gives the convention in the paper. [Cycle definition and correspondence](ArcherCycle/Cycles.lean)

Let $c_k$ be the cardinality of these words. Lean proves $c_0=1$. It defines $S$ over the rational formal power series by $[x^0]S=0$ and $[x^k]S=c_k$ for $k\ge1$. Thus $c_k=a_{k+1}$ in the notation of the paper. The theorem proves that there is exactly one $r$ with
$$
r^2=1-4x+4x^3,\qquad r(0)=1,
$$
and that for this $r$,
$$
S=2x(1-2x+r)^{-1}.
$$
The proof establishes the cycle-to-tree bijection, the counting identities, the quadratic for $S$, and the displayed radical identity. [Series and coefficients](ArcherCycle.lean)

## Reproduce the verification

The project pins Lean 4.36.0 and mathlib v4.36.0. From this directory, run:

```sh
lake exe cache get
lake build
proof_export=$(mktemp)
lake env leanexport ArcherCycle -- Archer.archer_enumeration > "$proof_export"
lake env leanchecker --from-export "$proof_export"
```

The last two commands export the main theorem and its transitive dependencies, then replay them in an empty kernel environment. This check returned `Lean default kernel accepts the solution`. The temporary export can be discarded after verification.

The build prints the axiom audit for `Archer.archer_enumeration`. It lists `propext`, `Classical.choice`, and `Quot.sound`, the standard Lean foundations used here. The project introduces no axioms and contains no proof placeholders.

## Reading the code alongside the paper

| File | Mathematical content |
|---|---|
| [Words](ArcherCycle/Words.lean) | Splits a 3412 occurrence across a cut and identifies the new occurrences created by the final letter. |
| [Tree](ArcherCycle/Tree.lean) | Encodes the low and high blocks. The cycle order and the domain order give the two different words used in the theorem. |
| [Structure](ArcherCycle/Structure.lean) | Proves the maximum-insertion rule and classifies the cycles with a decreasing prefix before the minimum. |
| [Cycles](ArcherCycle/Cycles.lean) | Recovers a unique tree from each eligible cycle word and proves that its computed successors are the actual directed cycle edges. |
| [Counting](ArcherCycle/Counting.lean) | Proves equality of the cycle and tree cardinalities, then counts the possible ordered pairs of subtrees at each size. |
| [ArcherCycle](ArcherCycle.lean) | Converts the counts to power series, solves the quadratic, and proves the normalized-root theorem. |
