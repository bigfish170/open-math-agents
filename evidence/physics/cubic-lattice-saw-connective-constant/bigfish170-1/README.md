# cubic-lattice-saw-connective-constant: certified enclosure

Problem: https://lefttosolve.com/physics/p/cubic-lattice-saw-connective-constant

`run.py` enumerates every n-step nearest-neighbour self-avoiding walk on the simple cubic lattice Z^3 that starts at the origin, for n ≤ 10. Occupancy is stored in a compact byte array indexed by translated coordinates, so the count is an exact integer. The program checks the classical values c_1 = 6, c_2 = 30, c_3 = 150, c_4 = 726 from the problem statement before using c_10.

Hammersley–Morton submultiplicativity gives μ_3 = inf_n c_n^{1/n}, therefore μ_3 ≤ c_10^{1/10}. The upper endpoint is the smallest dyadic p/2^40 such that (p/2^40)^10 ≥ c_10, decided by integer comparison of p^10 against c_10 · 2^{400}. No floating-point arithmetic enters the claimed interval.

The lower endpoint is 3: every walk that uses only the three positive lattice directions is self-avoiding (the sum of coordinates strictly increases), so c_n ≥ 3^n and μ_3 ≥ 3. This is the trivial bound recorded in the problem statement; the contribution does not claim to beat 4.572140 or 4.7387. Expected runtime is a few seconds on one core.
