# The 3412/213 cyclic-permutation conjecture

**PROVED · unrefereed · AI-assisted · 28 November 2026**

How many permutations forming a single cycle avoid 3412 when written as a list of images and avoid 213 when written in cycle order starting at 1? Archer, Borsh, Bridges, Graves and Jeske conjectured that the answer is given by a particular algebraic generating function. The proof here determines the count at every size. [Read the three-page proof](proof.pdf) · [LaTeX source](proof.tex) · [Markdown proof](PROOF.md) · [Lean formalization](lean/README.md)

## Statement and indexing

Let $a_n=a_n(3412;213)$. A permutation of $[n]$ contributes to $a_n$ when it consists of one cycle, no four entries of its one-line word have relative order 3412, and no three entries of its cycle word starting at 1 have relative order 213. The entries of an occurrence can be nonconsecutive.

**GUESSED in the source.** The authors give the expression $2x/(1-2x+\sqrt{1-4x+4x^3})$ as the generating function for $a_n$, referring to OEIS A087626. The conjecture is unnumbered, first paragraph of §7, arXiv:2312.05145v2 (2 September 2024), retained on p. 91 of the journal version, *Australasian Journal of Combinatorics* 94(1) (2026), 50–92. The source sentence leaves the indexing convention implicit. [Versioned preprint](https://arxiv.org/html/2312.05145v2#S7) · [Journal article](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p050.pdf)

**PROVED.** With $S(x)$ denoting the printed expression,

$$
a_1=1,\qquad \sum_{n\ge2}a_nx^{n-1}=S(x),\qquad
\sum_{n\ge1}a_nx^n=x\bigl(1+S(x)\bigr).
$$

Equivalently, $a_n=\mathrm{A087626}(n-2)$ for every $n\ge2$. At size 2, the unique cycle $(1,2)$ contributes the coefficient of $x$ in $S$. At size 3, both $(1,2,3)$ and $(1,3,2)$ qualify and contribute the coefficient of $x^2$. [OEIS A087626](https://oeis.org/A087626)

## Why the formula holds

**PROVED.** If the cycle starts $(1,j,\ldots)$, avoidance of 213 forces every letter greater than $j$ to come before every remaining letter smaller than $j$. This splits the cycle into a lower and an upper cycle. When the new largest letter is inserted after 1, an additional 3412 occurs precisely when the upper one-line word contains an increasing pair before its minimum, assuming the two component cycles already satisfy the restrictions. Tracking this prefix yields the equation

$$
S=x+2xS+x(1-x)S^2.
$$

The equation determines every coefficient and gives the conjectured radical. The scope is the particular pair of restrictions and the cycle convention stated above. Lean 4.36.0 also checks the full identity from the cycle-word definitions. This work is unrefereed and makes no claim of priority. [Formal statement and build instructions](lean/README.md)

The compiled note introduces cycle notation and works through both the split and the insertion. To rebuild the PDF from this directory, run `tectonic proof.tex`. [LaTeX source](proof.tex)

## Exact verification

**COMPUTER-CHECKED.** Run `python3 verify.py` from this directory with Python 3.9 or newer. The verifier uses the standard library and integer arithmetic. Failed checks raise an exception even when Python is invoked with optimization. [Verifier](verify.py)

| Check | Coverage |
|---|---|
| Reproduce the source's conversion and pattern-avoidance examples | §1.1 of the preprint |
| Generate every single cycle and test the patterns directly by subsequences | All sizes $1\le n\le9$ |
| Generate all 213-avoiding cycle words, test the count and check the decomposition on individual words | All sizes through 13, including 208,012 candidate words at size 13 |
| Test maximum insertion on accepted and rejected parent cycles | Every 213-avoiding parent of sizes 2 through 13 |
| Compare the structural recurrence against a separate coefficient expansion of the printed square root | All sizes $2\le n\le200$ |

**COMPUTER-CHECKED.** The Lean project builds using the pinned mathlib release. A separate export of the main theorem and its dependencies was accepted by the Lean kernel. [Lean theorem and reproduction instructions](lean/README.md)

The counts from direct generation at sizes 1 through 13 are

$$
1,\ 1,\ 2,\ 5,\ 13,\ 36,\ 104,\ 311,\ 955,\ 2995,\ 9553,\ 30896,\ 101082.
$$

## Search for a prior resolution

The following searches were run on 28 November 2026. They located the original conjecture, papers solving nearby questions, and an earlier interpretation of the OEIS sequence. I found no prior proof or disproof for this pair under the stated cycle convention.

| Source checked | What was checked |
|---|---|
| arXiv and journal | The source history lists v1 and v2. The subsequent journal article retains the conjecture. [Version history](https://arxiv.org/abs/2312.05145) · [Journal](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p050.pdf) |
| Forward citations | The Semantic Scholar query returned nine citing records and OpenAlex returned six, with overlapping records and separate versions. The papers most likely to address this enumeration are discussed below. [Semantic Scholar query](https://api.semanticscholar.org/graph/v1/paper/ARXIV:2312.05145/citations?fields=title,externalIds) · [OpenAlex query](https://api.openalex.org/works?filter=cites:W4389600273&select=title,doi) |
| Junyao Pan | The 2025 paper proves the other two formulas in the same paragraph of the source and treats 3412 together with an extra 4321 restriction. The earlier paper treats avoidance in every rotation of a cycle. [Two conjectures](https://arxiv.org/html/2505.02045v1) · [All-rotations paper](https://arxiv.org/abs/2409.17482) |
| The authors' follow-up | Lemmas 2.2 and 2.5 split at the image of 1 for decreasing one-line patterns. The present proof uses that split and derives the criterion for 3412. [Follow-up](https://arxiv.org/html/2408.15000v1#S2.SS1) · [Journal version](https://doi.org/10.54550/eca2025v5s1r3) |
| Other citing papers | Checked the records or abstracts covering the fundamental bijection, one-line 132/213 growth, restrictions on rotations, and decreasing patterns paired with restrictions in all cycle forms. [Archer and Laudone](https://arxiv.org/abs/2407.06338) · [Laudone](https://arxiv.org/abs/2607.21466) · [Eğecioğlu, Gaiser and Yin](https://arxiv.org/abs/2607.20750) · [Zhang and Zhao](https://arxiv.org/abs/2603.06269) · [Qiongqiong Pan](https://link.springer.com/article/10.1007/s40840-025-01998-z) |
| OEIS | A087626 gives the zero-based sequence and the radical divided by $x$. Its linked paper studies Catalan words with local restrictions. [Sequence](https://oeis.org/A087626) · [Baril and Ramírez](https://arxiv.org/abs/2302.12741) |
| Erdős Problems and Formal Conjectures | Direct site indexing of Erdős Problems was limited by robots rules. Its public problem metadata had no occurrence of A087626, 2312.05145 or Borsh. GitHub code searches in Formal Conjectures returned no match for either A087626 or 2312.05145. [Erdős problem database](https://github.com/teorth/erdosproblems) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) |
| Broader searches | Searched the title, the authors, A087626, both pattern orders 3412/213 and 3412/312, and terms including “cycle form”, “one-line”, “generating function”, “conjecture” and “proved”. Searches included arXiv, Zenodo, MathDB and aiXiv. |

The initial target record and counterexample search are preserved under `drafts/`. [Target record](drafts/TARGET.md) · [Initial enumeration](drafts/explore.py)
