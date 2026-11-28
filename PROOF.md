# Counting cycles that avoid 3412 in one-line form and 213 in cycle form

**PROVED · unrefereed · AI-assisted**

Let $\mathcal A_n$ be the set of single cycles on $[n]=\{1,\ldots,n\}$ with the following two properties. The list $\pi(1),\ldots,\pi(n)$ avoids 3412, and the cycle word $(1,\pi(1),\ldots,\pi^{n-1}(1))$ avoids 213. Avoidance means that no subsequence has the indicated relative order. Write $a_n=|\mathcal A_n|$.

**Theorem.** With the square root expanded with constant term 1,

$$
\sum_{n\ge2}a_n x^{n-1}
=\frac{2x}{1-2x+\sqrt{1-4x+4x^3}}.
$$

In particular, $a_1=1$ and $a_n=\mathrm{A087626}(n-2)$ for every $n\ge2$, with the OEIS entry indexed from zero. This makes the starting exponent explicit in the first conjecture of §7 of Archer, Borsh, Bridges, Graves and Jeske. The split at $\pi(1)$ below also occurs in their work on decreasing one-line patterns. We give the crossing-pattern argument for 3412 in full. [Conjecture](https://arxiv.org/html/2312.05145v2#S7) · [Related decomposition, Lemmas 2.2 and 2.5](https://arxiv.org/html/2408.15000v1#S2.SS1) · [OEIS](https://oeis.org/A087626)

## 1. Splitting a cycle at the image of 1

For any word of distinct numbers, a 3412 occurrence is a subsequence $a,b,c,d$ with $c<d<a<b$. It consists of two rises, with both entries of the second below both entries of the first.

For $n\ge2$, let $j=\pi(1)$. Then $2\le j\le n$. In a 213-avoiding cycle word the form is necessarily

$$
C(\pi)=(1,j,H,L),
$$

where $H$ lists $j+1,\ldots,n$ in some order and $L$ lists $2,\ldots,j-1$ in some order. Indeed, a low letter preceding a high letter after $j$ would form a 213 with $j$. Conversely, any such word with 213-avoiding $H$ and $L$ avoids 213. The first letter 1 cannot participate. A triple starting at $j$ would require a low letter followed by a high one. A triple starting in $H$ and ending in $L$ cannot have its largest letter last.

Split the cycle into $\lambda=(1,j,L)$ on $[j]$ and $\upsilon=(j,H)$ on $[j,n]$. We identify a cycle on an integer interval with a cycle on $[m]$ by increasing relabelling, where $m$ is the interval size. The upper cycle can be a singleton. The two cycle words avoid 213 exactly when $L$ and $H$ do. The splitting is reversible by reading the two words and forming $(1,j,H,L)$.

Let $t$ be the first letter of $L$, or 1 when $L$ is empty. Put $D=\lambda(2)\cdots\lambda(j-1)$. The one-line word of $\lambda$ is $jDt$. Write the upper one-line word in original labels, in domain order $j,\ldots,n$, and replace its entry $j$ by $t$ to get a word $E$. Thus all letters of $E$ except its minimum $t$ exceed $j$. We have

$$
\pi(1)\cdots\pi(n)=jDE.
$$

In fact the successors of $2,\ldots,j-1$ are unchanged, and the only upper successor to change is the return to $j$, which goes to $t$ in the joined cycle. This also describes the empty-block cases.

**Splitting criterion.** The word $jDE$ avoids 3412 if and only if both $jDt$ and $E$ do. Each of the latter is a subsequence of $jDE$. In the other direction, consider the first rise of any occurrence in $jDE$. If it lies in $E$, so does the whole occurrence. If it lies in $jD$, all selected later letters must be smaller than its bottom, so the only possible contribution from $E$ is $t$. This occurrence lies in $jDt$. If the first rise starts in $jD$ and ends in $E$, its bottom is at most $j$ and the rest of $E$ contains at most one letter below it. The required second rise is impossible. Since $E$ has the relative order of the upper word, the criterion applies to the two cycles themselves.

Write $\mathcal B_n=\{\pi\in\mathcal A_n:\pi(1)=n\}$ for $n\ge2$. The criterion gives a bijection, for each $j$, between the members of $\mathcal A_n$ with $\pi(1)=j$ and

$$
\mathcal B_j\times\mathcal A_{n-j+1}. \tag{1}
$$

## 2. Inserting the maximum

Say a cycle has property $P$ when the entries strictly before the minimum in its one-line word form a decreasing sequence. This includes prefixes of length zero or one. Let $\mathcal V_n$ consist of the members of $\mathcal A_n$ with property $P$.

Take a 213-avoiding cycle word $C(q)=(1,j,H,L)$ of size $m\ge2$. Insert $N=m+1$ immediately after 1. The new cycle word $(1,N,j,H,L)$ still avoids 213. The letter $N$ could participate only as the last and largest letter of such a triple, and only 1 precedes it. Conversely every 213-avoiding cycle beginning $(1,N,\ldots)$ arises uniquely in this way by deletion.

Use $D,E,t$ for the split of $q$ in §1. The new one-line word is

$$
NDEj. \tag{2}
$$

Indeed, only the image of 1 changes among the old domain points, and $N$ maps to $j$. The initial maximum $N$ cannot occur in a 3412. In $DE$, avoidance of 3412 is equivalent to avoidance in both $Dt$ and $E$, by the same two-rise argument as in §1 with left block $D$. Also $Dt$ avoids 3412 exactly when $jDt$ does, since $j$ is the initial maximum in the latter.

An occurrence using the final $j$ must end with $a,b,c,j$ where $c<j<a<b$. The entries $a,b$ can only come from $E$, and the only later entry below $j$ is $t$ in $E$. Thus such an occurrence exists **exactly when an increasing pair precedes $t$ in $E$**. Its absence is precisely property $P$ for $\upsilon$. For example, inserting 5 in the cycle $(1,2,3,4)$ produces one-line word $5,3,4,1,2$. Here $3,4$ precede 1 and supply the forbidden occurrence with the final 2.

Combining these facts, insertion gives a bijection from the disjoint union over $2\le j\le m$ of

$$
\mathcal B_j\times\mathcal V_{m-j+1}
$$

to $\mathcal B_{m+1}$. Inversion deletes $N$ and splits at $j$. At size 2 there is the additional starting cycle $(1,2)$.

## 3. Which cycles have a decreasing prefix before 1?

First, every member of $\mathcal B_N$ has $P$. We prove this by strong induction on $N$. At $N=2$ the word is $21$. At $N\ge3$ use (2), for which §2 gives $\lambda\in\mathcal B_j$ and $\upsilon\in\mathcal V_{N-j}$ with $j<N$.

- If $j=2$, then $D$ is empty and $t=1$. The prefix in $E$ before 1 decreases by the upper cycle's property $P$. Prepending the maximum $N$ preserves that order.
- If $j\ge3$, then $L$ is nonempty and $t\ge2$. The minimum 1 occurs in $D$ because the last letter of $L$ maps to 1. In the smaller cycle $\lambda$, the prefix of $jDt$ before 1 decreases by induction. In $NDEj$ this prefix changes only by replacing its first letter $j$ with the larger $N$, so it still decreases.

Now take any member of $\mathcal A_n$ with $n\ge3$ and decompose it as $jDE$. If $j\ge3$, the minimum occurs in $D$ and its prefix is identical to the prefix in the lower cycle $\lambda\in\mathcal B_j$, just proved decreasing. If $j=2$, the one-line word starts with 2 and then a letter greater than 2, before the minimum 1. Indeed, the nonempty high block gives a nontrivial upper cycle with $\upsilon(2)>2$. Thus $P$ fails exactly for $j=2$ in these sizes. At sizes 1 and 2 every cycle has $P$.

## 4. The generating function

Weight a cycle of size $n$ by $x^{n-1}$. Let $A,B,V$ be the generating series of $\mathcal A,\mathcal B,\mathcal V$, respectively, with $B$ starting at size 2. Each split in (1) preserves the sum of the component exponents. Section 2 adds one further letter by insertion. In §3 the members with $j=2$ have generating series $xA$ by (1), including the size-two member of weight $x$ that retains $P$. Consequently

$$
A=1+BA,\qquad B=x+xBV,\qquad V=A-xA+x.
$$

Set $S=A-1=\sum_{n\ge2}a_nx^{n-1}$. Multiplying the second identity by $A$ and using $AB=S$ gives

$$
S=x(1+S)+xS\bigl(1+(1-x)S\bigr)
  =x+2xS+x(1-x)S^2.
$$

Every term on the right is divisible by $x$, so the coefficients of $S$ are uniquely determined successively from $S(0)=0$. The quadratic discriminant is $(1-2x)^2-4x^2(1-x)=1-4x+4x^3$. Taking the root with numerator $1-2x-\sqrt{1-4x+4x^3}$ and rationalizing gives

$$
S=\frac{2x}{1-2x+\sqrt{1-4x+4x^3}}.
$$

Its denominator has constant term 2, so this expression is a formal power series with constant term zero, as required. For the ordinary series using exponent $n$ and including the singleton, the result is $x(1+S)$. $\square$
