# Lieb's Permanental Dominance Conjecture for All Supersolvable Subgroups, Hereditary Wreath Transfer, and Non-Giant Primitive Tops

Qian Peng and Peiwei Wu · December 11, 2026  
Corresponding author: Qian Peng, `qianpeng@student.unimelb.edu.au`

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Exact certificates](verify.py)

For every supersolvable permutation group, in its given action and in every degree, the permanent of a complex Hermitian positive semidefinite matrix bounds each vector state of every unitary representation. The normalized character inequality follows by taking the trace. The proof includes singular inputs and groups acting across several orbits with a shared kernel.

## Results

1. **Supersolvable groups.** The proof includes a direct nilpotent induction and a nine-point operator estimate for the full wreath product of two copies of the three-point symmetric group. For affine groups of degrees five and seven, the permanent exceeds the absolute monomial sum by at least one hundredth of the sum of the squared off-diagonal moduli above the diagonal on correlation matrices.
2. **Block transfer.** A reciprocal sum on the top group gives a sufficient condition to transfer a block-diagonal kernel bound to the whole group. For solvable groups this reduces the problem to transitive solvable actions of degree below 512. Those smaller actions require separate arguments.
3. **Primitive tops.** The sum test holds for every primitive top excluding the alternating group in degree at least $2^{24}$. This gives transfer for arbitrary kernels satisfying the block-diagonal test, as well as absolute dominance for the top acting on points.
4. **Full wreath products.** A quadratic condition on the block count gives trivial-character dominance. The paper also proves an exact two-block homogeneous-character equivalence, the three-block result for every cell size, and absolute point-monomial dominance in rank at most two for cell size at least two and at least seven cells. On two orthogonal families of factors the wreath inequality is exactly Chollet's comparison. An explicit triple of unrestricted quadratics violates the corresponding Fock inequality.

The two companion preprints treat the primitive point-action comparison and partition-indexed immanants. [Primitive groups and degree seven](https://doi.org/10.5281/zenodo.25053876) · [Self-conjugate and column-heavy characters](https://doi.org/10.5281/zenodo.25058819)

## Reproducing the checks

From the repository root, run the following with Python 3.8 or later. The script uses only the standard library.

```sh
python3 verify.py
```

The default run uses integer and rational arithmetic. It reproduces the 19 spectral comparisons, the individual weights of all 15 and 105 two-edge matchings, the seven-point three-edge incidences, the factorial endpoints in the affine row estimate, and the cubic scaling identities. It checks all 116 prime powers below 512, both large-degree threshold arguments at their starting values, the counts of permutations by matching number through degree eight, the rank-two starting value, and both counterexamples. The manuscript supplies the analytic and group-theoretic arguments extending these checks to all inputs.

The optional command `python3 verify.py --stress` also evaluates complex matrices in floating-point arithmetic. These examples exercise the orbit-Gram transpose, the nine-point block indices, the affine gap and the orthogonal-factor specialization.

## Building and citing

```sh
tectonic -X compile main.tex
```

The build produces [main.pdf](main.pdf) from a single source file. The preferred manuscript citation is in [CITATION.cff](CITATION.cff). The [archive metadata](.zenodo.json) uses InvenioRDM fields, and the [MIT license](LICENSE) matches the companion repository.

