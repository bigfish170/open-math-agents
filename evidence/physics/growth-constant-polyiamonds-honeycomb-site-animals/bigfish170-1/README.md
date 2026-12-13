# growth-constant-polyiamonds-honeycomb-site-animals

Problem: https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals

## Lattice

Sites are vertices of the honeycomb graph, drawn as the brick-wall graph on \(\mathbb Z^2\): an even vertex (\(x+y\) even) is joined to \((x\pm1,y)\) and \((x,y+1)\); an odd vertex is joined to \((x\pm1,y)\) and \((x,y-1)\). Fixed polyiamonds are connected \(n\)-sets modulo even translations. Then \(T(1)=2\) and \(T(n)\) for \(n\ge2\) matches OEIS A001420.

## Root injection

For an animal \(P\), let \(c\) be its bottom-most then right-most vertex (minimal \(y\), then maximal \(x\)). Translate so that a graph isomorphism sends \(c\) to the origin. All sites of \(P\) then avoid the open half-plane strictly below \(c\) and the same row to the right of \(c\). Let \(f_F(n)\) be the number of connected \(n\)-sets containing the origin and avoiding a finite forbidden set \(F\subset B_R(0)\setminus\{0\}\). Truncating \(F\) to the radius-\(R\) ball only removes constraints, so it can only increase \(f_F\). The two parity classes of \(c\) give
\[
T(n)\le f_{\mathrm{even}}(n)+f_{\mathrm{odd}}(n).
\]
In this certificate \(R=4\), \(M=306\) reachable states, and the two roots are \(D_3\)-images of those geometric half-planes (\(D_3\) is the stabilizer of the origin).

## Splitting

Write \(\tilde g_F(x)=\sum_{n\ge1}f_F(n)x^n\). Let \(k=|N(0)\setminus F|\in\{0,1,2\}\).

- \(k=0\): only \(\{0\}\), so \(\tilde g_F(x)=x\).
- \(k=1\), free neighbour \(u_1\): \(\tilde g_F(x)=x\bigl(1+\tilde g_{F_1}(x)\bigr)\) with \(F_1\) the recentering of \(F\cup\{0\}\) at \(u_1\), truncated to \(B_R\).
- \(k=2\), free neighbours \(u_1,u_2\): animals of size \(\ge2\) split into (i) \(u_1\notin P\), remainder rooted at \(u_2\); (ii) \(u_1\in P\) and \(P\setminus\{0\}\) connected, rooted at \(u_1\); (iii) two components, rooted at \(u_1\) and \(u_2\), each avoiding the other root and its neighbours. This yields
  \[
  \tilde g_F(x)\le x\bigl(1+\tilde g_{F_a}+\tilde g_{F_b}+\tilde g_{F_c}\tilde g_{F_d}\bigr).
  \]
  Both orderings \((u_1,u_2)\) and \((u_2,u_1)\) are valid; the certificate locks one.

If \(F'\subseteq\phi(F)\) for a graph automorphism \(\phi\) fixing the origin, then \(f_F\le f_{F'}\). Every transition in `run.py` is re-derived from the honeycomb rules and checked as a \(D_3\)-subset inclusion, so truncation and canonicalization stay sound.

## Rational supersolution

If \(x_0\in\mathbb Q_{>0}\) and \(y\in\mathbb Q_{>0}^M\) satisfy \(x_0 P_s(y)\le y_s\) for the polynomials \(P_s\) of the three cases, induction on partial sums of \(\tilde g_s\) gives \(\tilde g_s(x_0)\le y_s\), hence \(f_s(n)\le y_s x_0^{-n}\) and \(\lambda_T\le 1/x_0\). Here \(x_0=20/69\) and \(1/x_0=69/20=3.45<3.6107186\). The lower endpoint \(2.85\) is the refereed bound allowed by the contract (Bui 2023). All comparisons in `run.py` are exact `fractions.Fraction` tests; there is no floating-point error analysis.

Expected runtime is under one second on one core.
