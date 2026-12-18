# ECCC Submission Metadata (https://eccc.weizmann.ac.il/)

Title:
Superlinear Multiplicative Formula Lower Bounds and Formula-vs-DAG Separations over $\mathbb{F}_2$ via Affine Degree-Codimension Entropy

Authors:
Arseniy Varlamov (Central University)

Keywords:
multiplicative complexity, Boolean formulas, parity leaves, formula-vs-DAG separation, affine degree-codimension, elementary symmetric polynomials, Lean 4

Comments:
18 pages. All 22 main theorems are formally machine-checked in Lean 4 (v4.33.1 + Mathlib, zero sorry, standard axioms only). Code and Lean 4 proofs: https://github.com/ArseniyVarlamov/multiplicative-formula-lower-bounds

Abstract (plain LaTeX):
We study the multiplicative formula complexity $L^\wedge(f)$ of Boolean functions $f : \mathbb{F}_2^n \to \mathbb{F}_2$, the minimum number of AND gates in a fan-out-1 formula over $\{\wedge, \oplus, 1\}$ with free arbitrary affine leaves and free internal XOR gates at every depth. We prove that $L^\wedge(f)$ equals the multiplicative gate count of standard $B_2\text{-Formula} \circ \oplus$ (and lies within a factor of $2$ of its total gate and leaf counts), as well as the size of fan-out-1 $\{\wedge, \oplus, 1\}$-circuits. Because internal XORs are free at every depth, inner product satisfies $L^\wedge(\mathrm{IP}_{2m}) \le m$, separating $B_2\text{-Formula} \circ \oplus$ from Tal's $U_2\text{-Formula} \circ \oplus$ (STOC 2017), where $\mathrm{IP}_{2m}$ requires $\Omega(m^2/\log^2 m)$ leaves, while free affine leaves collapse Nechiporuk (1966) and Fischer, Meyer, and Paterson (1982).

We prove the first unconditional superlinear lower bound on $L^\wedge(f)$ for an explicit Boolean function. Introducing a Pure Binary Entropy Potential driven by proportional degree-budget partitioning, we show that for every rational $\alpha > 0$ and every multiplicative formula $F$ over $\mathbb{F}_2^n$, there exists an affine subspace of codimension at most $\alpha |F|$ on which $\deg_{\mathbb{F}_2}(F) < R(\alpha) = 2^{O(1/\alpha^2)}$, removing the $\log(1/\alpha)$ exponent overhead of heavy-light decompositions. Combined with a mod-2 Pfaffian lower bound on elementary symmetric polynomials $e_{2m}$, this gives $L^\wedge(e_{2^m}) = \Omega(n\sqrt{\log n})$ for $2^m \in (n/8, n/4]$, contrasting with an explicit carry-save full-adder DAG of size $C_\wedge(e_{2^m}) \le n - 1$ at depth $m$ and establishing an unconditional $\Omega(\sqrt{\log n})$ formula-vs-DAG separation. We also prove an $R(\alpha) \ge 2^{\Omega(1/\alpha)}$ minimax barrier on a variable-disjoint tree family $T_d$, refute sublinear degree-codimension for general DAGs, and extend our bounds to out-degree $k$-shared DAGs ($\Omega((n/2^k)\sqrt{\log n})$) and in-degree $k$-multi-parent DAGs ($\Omega(n^2/(k+1))$, with $\Omega(n^2)$ for $\mathrm{SparseDAG}(1)$ skew out-forests). All theorems are formally machine-checked in Lean 4 using only the standard axioms [propext, Classical.choice, Quot.sound].
