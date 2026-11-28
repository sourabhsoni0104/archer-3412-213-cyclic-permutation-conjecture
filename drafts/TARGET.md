# Cycle-form avoidance of 213 and one-line avoidance of 3412

Source recorded before experiments, 2026-11-28. Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves and Millie Jeske, *Cyclic permutations avoiding patterns in both one-line and cycle forms*, arXiv:2312.05145v2, §7, first unnumbered conjecture, also Australasian Journal of Combinatorics 94(1) (2026), p. 91. [arXiv text](https://arxiv.org/html/2312.05145v2#S7) · [Journal](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p050.pdf)

GUESSED in the source. Write an n-cycle starting at 1, and let a_n count cycles whose resulting word avoids 213 and whose word of images of 1 through n avoids 3412. Both restrictions are classical subsequence restrictions. The paper gives the generating function 2x/(1−2x+√(1−4x+4x³)) and points to A087626. It does not specify the exponent convention in that sentence. Check the offset from the actual objects and address the sequence for every length. A mismatch of initial-term conventions alone would be insufficient.

## Prior-resolution search

- The arXiv submission history lists v1 (2023-12-08) and v2 (2024-09-02). The journal version retains this conjecture. [History](https://arxiv.org/abs/2312.05145)
- Searches for citing work by title, author, both patterns, and sequence ID found Junyao Pan's paper treating the other two conjectures in the same paragraph. It is important to distinguish the restriction by 3412 alone from 3412 together with 4321. [Pan](https://arxiv.org/abs/2505.02045)
- OEIS records the series, its quadratic equation and a reference involving Catalan words. The entry retrieved in search did not give a proof of the cyclic-permutation interpretation. [A087626](https://oeis.org/A087626)
- Searched the web index with restriction to erdosproblems.com and to google-deepmind/formal-conjectures for the pattern pair and Archer. No relevant record surfaced. The web tool reported a robots limitation for the Erdős site.
- Searches including arXiv, Zenodo, MathDB and aiXiv with “3412; 213”, “A087626”, and the authors' names returned the source and neighboring problems. This records a search outcome, with no claim of priority.
