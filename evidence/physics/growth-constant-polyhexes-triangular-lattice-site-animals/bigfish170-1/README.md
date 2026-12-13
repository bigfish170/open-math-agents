# growth-constant-polyhexes-triangular-lattice-site-animals

Problem: https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals

## Lattice and root

Sites are vertices of the triangular lattice in axial coordinates \((q,r)\in\mathbb Z^2\), with six neighbours \((\pm1,0)\), \((0,\pm1)\), \((1,-1)\), \((-1,1)\). Fixed polyhexes are connected \(n\)-sets modulo translation; \(H(1)=1\), \(H(4)=44\) (OEIS A001207). The point group \(D_6\) (12 maps) fixes the origin. Translation \(v\mapsto v-u\) recenters \(u\) at the origin.

For an animal \(P\), let \(c\) be the bottom-most then right-most cell (minimal \(r\), then maximal \(q\)). Translating \(c\) to the origin, every other cell of \(P\) avoids the half-plane \(r<0\) or (\(r=0\) and \(q>0\)). Let \(f_F(n)\) be the number of connected \(n\)-sets containing \(0\) and avoiding a finite forbidden set \(F\subset B_R(0)\setminus\{0\}\). Truncating \(F\) to \(B_R\) removes constraints and can only increase \(f_F\). Thus \(H(n)\le f_{\mathrm{root}}(n)\). This certificate uses \(R=3\).

## Two-variable splitting

Let \(g_F(x)=\sum_{n\ge1}f_F(n)x^n\) and, for a free neighbour \(u\in N(0)\setminus F\), let \(h_{F,u}(x)\) count animals containing both \(0\) and \(u\). Order the free neighbours \(U=(u_1,\dots,u_k)\). Every animal containing \(0\) is \(\{0\}\) or has a first occupied \(u_i\), so
\[
g_F(x)=x+\sum_i h_{F\cup\{u_1,\dots,u_{i-1}\},\,u_i}(x).
\]
For \(h_{F,u}\), let \(C_1\) be the component of \(P\setminus\{0\}\) containing \(u\) and \(P'=P\setminus C_1\). Then \(P'\) contains \(0\) and avoids \(F'=F\cup\{u\}\cup(N(u)\setminus\{0\})\). Let \(W=N(0)\setminus F'\). Either \(P'=\{0\}\), contributing \(x\,g_{\mathrm{rec}(F\cup\{0\},u)}\), or a first \(w_j\in W\) lies in \(P'\), contributing the product of \(g\) for \(C_1\) (which avoids \(F\cup\{0,w_j\}\cup N(w_j)\), and does **not** forbid \(\{w_1,\dots,w_{j-1}\}\)) with \(h_{F'\cup\{w_1,\dots,w_{j-1}\},w_j}\). All generating functions stay quadratic. \(g\)-states are canonical modulo \(D_6\); \(h\)-states rotate \(u\) to \(e_0=(1,0)\) then canonicalize modulo the stabilizer of \(e_0\).

## Rational supersolution

If \(x_0\in\mathbb Q_{>0}\) and positive rationals \(y_s,z_e\) satisfy the corresponding inequalities, induction on partial sums (base: \(g^{(1)}=x_0\le y\), \(h^{(1)}=0\le z\); the right-hand side of each \(h\)-inequality uses strictly smaller degree) yields \(g_{\mathrm{root}}(x_0)\le y_{\mathrm{root}}\), hence \(\lambda_H\le 1/x_0\). Here \(x_0=10/57\) and \(1/x_0=57/10=5.7<5.9047\). The lower endpoint \(4.80\) is the refereed bound allowed by the contract. `run.py` re-derives every transition, checks \(D_6\)/stabilizer subset inclusions, and compares every inequality with `fractions.Fraction`. Runtime is under one second.
