# Inversion of strict dominance: Lean 4 proofs

A Lean 4 formalisation of the proofs of J. Ruiz-Serra, N. Ay and M. Harré, "Bayesian replicator
dynamics and the inversion of strict dominance in bimatrix games" (arXiv:2610.36345).

The formalisation is in `lean/`. Appendix B of the paper says which results are machine-checked;
`lean/README.md` maps each result to its Lean theorem and gives the build and audit commands, and
`lean/FINDINGS.md` collects what the formalisation shows beyond the paper's statements.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean | python3 check_audit.py
```

Licence: MIT (`LICENSE`).
