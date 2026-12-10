# Lieb's Permanental Dominance Conjecture for All Supersolvable Subgroups, Hereditary Wreath Transfer, and Non-Giant Primitive Tops

Qian Peng and Peiwei Wu · Release 2.0.0 · December 11, 2026  
Corresponding author: Qian Peng, `qianpeng@student.unimelb.edu.au`

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Core certificates](verify.py) · [Imprimitive bridge & primitive-top certificates](verify_imprimitive_bridge.py) · [Lean 4 formalization](lean/)

For every supersolvable permutation group, in its given action and in every degree, the permanent of a complex Hermitian positive semidefinite matrix bounds each vector state of every unitary representation. The normalized character inequality follows by taking the trace. The proof includes singular inputs and groups acting across several orbits with a shared kernel.

## Results

1. **Supersolvable groups.** The proof includes a direct nilpotent induction and a nine-point operator estimate for the full wreath product $S_3 \wr S_3$. For affine groups of degrees five and seven, the permanent exceeds the absolute monomial sum by at least one hundredth of the sum of the squared off-diagonal moduli above the diagonal on correlation matrices.
2. **Block transfer.** A reciprocal sum on the top group gives a sufficient condition to transfer a block-diagonal kernel bound to the whole group. For solvable groups this reduces the problem to transitive solvable actions of degree below 512.
3. **Non-giant primitive tops (19,196× threshold reduction from $2^{24}$).** Combining the Liebeck–Saxl minimal-degree theorem, Maróti's order bound, transitivity and 4-transitive Mathieu bounds, and exact finite subset/product histograms establishes transfer for every primitive top $Q \le S_b$ excluding $A_b$ at:
   - $b \ge 874$ for $a \ge 1$ (giving absolute monomial dominance on singleton cells),
   - $b \ge 451$ for $a \ge 2$, $b \ge 334$ for $a \ge 3$, $b \ge 280$ for $a \ge 4$, $b \ge 208$ for $a \ge 5$,
   - $b \ge 145$ for $a \ge 10$, $b \ge 100$ for $a \ge 15$, $b \ge 73$ for $a \ge 31$, $b \ge 46$ for $a \ge 63$, $b \ge 19$ for $a \ge 80$,
   - **$b \ge 5$ (all non-giant primitive tops)** for $a \ge 179$.
4. **Full wreath products, color boost, and frame-operator induction.** We establish:
   - **Frame-operator induction:** for any $L \le S_a$ with property $\mathcal{P}(L)$, $\mathcal{P}(L \wr S_{b-1})$ and $1 + a(b-1) \ge 2^{b-1}$ imply $\mathcal{P}(L \wr S_b)$ (closing $S_3 \wr S_4$ directly);
   - **Intransitive base color boost:** when $L \le S_a$ preserves color classes of sizes $a_1, \dots, a_r$, the transfer parameter $a$ upgrades to $s_* = \prod_{\nu=1}^r (1 + a_\nu) - 1$, yielding a logarithmic full-top threshold for growing color counts;
   - **Triangle-monomial matching threshold $s_b^\triangle$:** improves the one-color full-wreath threshold for all $b \ge 10$ (e.g. $57 \to 47$ at $b = 10$, $77 \to 65$ at $b = 11$, $85 \to 72$ at $b = 12$, $247 \to 226$ at $b = 20$, $1027 \to 983$ at $b = 40$);
   - **Sharp two-cell obstruction:** proves $f(2) = 2$ via rotated orthonormal bases $q = xy, p = (x+iy)(x-iy)$ ($w_{12} = 1, r_{12} = 3$), along with $f(a) \le \min(3^{\lfloor a/2\rfloor}2^{a\bmod 2}-1,\; \binom{3a-1}{a}/\binom{2a-1}{a}-1)$, Chollet equivalence, and the unrestricted Fock Super-Wick counterexample.

The two companion preprints treat the primitive point-action comparison and partition-indexed immanants. [Primitive groups and degree seven](https://doi.org/10.5281/zenodo.25053876) · [Self-conjugate and column-heavy characters](https://doi.org/10.5281/zenodo.25058819)

## Reproducing the checks

Run both standard-library verifiers from the repository root (zero bare `assert` statements, byte-identical output under `-I -B` and `-O -I -B`):

```sh
OMP_NUM_THREADS=1 python3.12 -I -B verify.py
OMP_NUM_THREADS=1 python3.12 -O -I -B verify.py
OMP_NUM_THREADS=1 python3.12 -I -B verify_imprimitive_bridge.py
OMP_NUM_THREADS=1 python3.12 -O -I -B verify_imprimitive_bridge.py
```

The optional command `python3 verify.py --stress` also evaluates complex matrices in floating-point arithmetic.

## Pure-kernel Lean 4 formalization (`lean/`)

The [`lean/`](lean/) directory contains a self-contained, zero-Mathlib Lean 4 (`v4.35.0`) formalization of the exact rational and finite combinatorial certificate suite of `verify.py`:

- **Scope:** 17 Lean files (1,401 lines), 118 public declarations, and 34 definitional `rfl` specification checks in `LiebPaper3/SpecGate.lean` bundled in `LiebPaper3.Audit.verified_bundle`. The analytic supersolvable, wreath-transfer, and asymptotic group-theoretic proofs remain proved in prose in `main.tex`.
- **Kernel hygiene:** Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `unsafe`/`implemented_by`/`extern`; `#print axioms` lies strictly within `{Classical.choice, Quot.sound, propext}`.
- **Independent multi-kernel verification:** Verified across 4,654 exported declarations with zero errors by `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lake env leanchecker --fresh LiebPaper3.Audit`, and the independent Rust kernel `nanoda_bin` (full machine-readable log in [`lean/audit_report.json`](lean/audit_report.json)).

## Building and citing

```sh
shasum -a 256 -c SHA256SUMS.txt
tectonic --keep-logs main.tex
```

The preferred manuscript citation is in [CITATION.cff](CITATION.cff). See [LICENSE](LICENSE) for terms.
