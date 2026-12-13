# polycube-growth-constant-cubic-lattice-animals

Problem: https://lefttosolve.com/physics/p/polycube-growth-constant-cubic-lattice-animals

## Lattice and root

Sites are cells of \(\mathbb Z^3\) with face adjacency (six neighbours \(\pm e_i\)). Fixed polycubes are connected \(n\)-sets modulo translation; \(A_3(1)=1\), \(A_3(5)=534\) (OEIS A001931). The octahedral group \(O_h\) (48 signed permutations) fixes the origin. Translation \(v\mapsto v-u\) recenters \(u\) at the origin.

For an animal \(P\), take the lexicographically minimal cell \(c\) in order \((z,y,x)\) and translate it to the origin. Then \(P\) avoids the half-space \(z<0\), or \(z=0\) and \(y<0\), or \(z=y=0\) and \(x<0\). Let \(f_F(n)\) count connected \(n\)-sets containing \(0\) and avoiding a finite forbidden set \(F\subset B_R(0)\setminus\{0\}\). Truncation to \(B_R\) is monotone, so \(A_3(n)\le f_{\mathrm{root}}(n)\). This certificate uses \(R=3\).

## Two-variable splitting

Let \(g_F(x)=\sum_{n\ge1}f_F(n)x^n\) and let \(h_{F,u}\) count animals containing both \(0\) and a free neighbour \(u\). Ordering the free neighbours of \(0\) gives the exact first-neighbour partition \(g_F(x)=x+\sum_i h_{F\cup\{u_1,\dots,u_{i-1}\},u_i}(x)\). For \(h_{F,u}\), split \(P\setminus\{0\}\) into the component \(C_1\ni u\) and the remainder \(P'\ni 0\), which avoids \(F'=F\cup\{u\}\cup(N(u)\setminus\{0\})\). Either \(P'=\{0\}\), contributing \(x\,g_{\mathrm{rec}(F\cup\{0\},u)}\), or a first remaining free neighbour \(w_j\) of \(0\) lies in \(P'\), contributing a product of a recentered \(g\) for \(C_1\) (forbidding \(F\cup\{0,w_j\}\cup N(w_j)\), and **not** \(\{w_1,\dots,w_{j-1}\}\)) with \(h_{F'\cup\{w_1,\dots,w_{j-1}\},w_j}\). \(g\)-states are canonical modulo \(O_h\); \(h\)-states send \(u\) to \(e_0=(1,0,0)\) then canonicalize modulo the order-8 stabilizer of \(e_0\).

`run.py` rebuilds the reachable catalog (\(R=3\)) from these rules, then checks a stored rational supersolution.

## Rational supersolution

If \(x_0\in\mathbb Q_{>0}\) and positive rationals \(y,z\) satisfy the \(g\)- and \(h\)-inequalities, induction on partial sums (the right-hand side of each \(h\)-inequality has strictly smaller degree) yields \(\lambda_3\le 1/x_0\). Here \(x_0=5/46\) and \(1/x_0=46/5=9.2<9.3835\). The lower endpoint \(6.3795\) is the refereed bound allowed by the contract (Barequet–Shalah from \(A_3(19)\)). All comparisons are exact `fractions.Fraction`. Expected runtime is under a minute on one core.
