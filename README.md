# Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry

[![Verify Quantum Marginal & Monogamy Geometry](https://github.com/lluiseriksson/quantum-marginal-monogamy-geometry/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/quantum-marginal-monogamy-geometry/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Licenses:** Manuscript `CC-BY-4.0`, Code & Lean 4 formalization `MIT`

## Main Results

1. **Theorem 2.1 (Three-Qubit Midpoint Duality & Exact Piecewise Heron–Higuchi–Sudbery Three-Tangle Ceiling):** Proves exact monogamy–polygamy midpoint duality, exact linear-entropy mutual-information conservation, and the complete closed-form maximum three-tangle $\tau_3^*(\lambda_A,\lambda_B,\lambda_C)$ over the entire Higuchi–Sudbery polytope $\mathcal{P}_3$, featuring a $C^1$-smooth phase transition across the product-Bloch surface $r_A = r_B r_C$ between the linear polygon ceiling $Q_B + Q_C - Q_A$ and the four-facet Heron–Higuchi–Sudbery ceiling $\sqrt{(Q_B+Q_C-Q_A)^2 - 4(r_A - r_B r_C)^2}$, attained at every point of $\mathcal{P}_3$ by explicit Acín canonical states.
2. **Theorem 3.1 (Polygon Deficits, Critical Exponent $q^* = 2$, & All-$(n,k)$ Dicke Frontier):** Establishes quadratic and linear superadditivity deficits on $\mathcal{P}_n$, proves that $0 < q \le 2$ is the exact positive-exponent regime for single-site concurrence subadditivity, and derives the exact rationalized pairwise concurrence $C(\rho_{12}(D_n^k)) = \frac{2/n}{1+\sqrt{1-(n-1)/(k(n-k))}}$, collapsing at even half-filling $D_{2m}^m$ to $C = \frac{1}{n-1}$ with residual multipartite tangle fraction $\frac{n-2}{n-1}$.
3. **Theorem 4.1 (Unconditional Shadow-Dual Half-System Purity Floors & Scott Ceilings):** Exhibits explicit positive rational dual certificates yielding unconditional lower bounds on $P_{\lfloor n/2\rfloor}$ and upper bounds on Scott's $E_{\lfloor n/2\rfloor}$ over all pure states (without assuming $k$-uniformity) for $n=4$ (all $d\ge 2$), $n=8$ ($d\in\{2,3\}$), and $(n,d)\in\{(9,2),(10,2),(12,2),(12,3)\}$.
4. **Theorem 5.1 (Swap-Shadow Tsallis-2 Triangle Inequalities & $(P_1, P_2)$ Purity Envelope):** Gives a two-line swap-projector proof of both Tsallis-2 subadditivity and Araki–Lieb in arbitrary finite dimensions, yielding the all-$(n,d)$ $I$-concurrence polygon, the piecewise $(P_1, P_2)$ purity floor with sharp crossover $P_1^* = \frac{d+1}{2d}$, and Scott's $E_k$-vs.-$E_1$ hierarchy.
5. **Theorem 6.1 (Tripartite Tsallis-2 Polygamy, Purification Symmetry, & $B|AC$-Separability Witness):** Proves universal tripartite Tsallis-2 mutual-information polygamy $0 \le I_3^{(2)}(\rho_{ABC}) \le 2\min(I_2(A:B),I_2(A:C),I_2(B:C))$, exact $S_4$ purification symmetry $I_3^{(2)}(\rho_{ABC}) = \frac{1}{2}S_4(|\psi\rangle_{ABCD})$, and the swap factorization $\Delta_{\mathrm{SSA}}(A:C|B) = 4\operatorname{Tr}(\rho_{ABC}^{\otimes 2}(\mathbb{F}_B\otimes P_{\mathrm{asym}}^{(A)}\otimes P_{\mathrm{asym}}^{(C)}))$, proving $\Delta_{\mathrm{SSA}} \ge 0$ for every $B|AC$-separable state while $|\Phi_r^+\rangle_{AB}\otimes\mathbb{I}_C/d_C$ saturates $\Delta_{\mathrm{SSA}} = -\frac{1}{2}I_3^{(2)} = -(1-\frac{1}{r})(1-\frac{1}{d_C}) < 0$.

## Independent Machine Verification

- **Standalone Zero-Mathlib Lean 4.36.0** (`lean/QuantumMarginalMonogamy.lean`, `lean/AuditAxioms.lean`): `26/26` exact `Int`-scaled algebraic, dual, and finite-list-inductive certificates, `-DwarningAsError=true`, `0 sorry`, core axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **AST-Audited Zero-Float SymPy Suite** (`scripts/verify_quantum_marginal_monogamy.py`, `tests/test_quantum_marginal_monogamy.py`): `ZERO_FLOAT_AST_CLEAN`, `6/6` pytest checks verifying Hilbert-space semantics directly from explicit state vectors, reduced density matrices, Wootters matrices, Pauli tensors, and $64\times 64$ two-copy swap-projector operators.

```bash
# Lean 4.36.0 build & axiom audit
cd lean && lake build QuantumMarginalMonogamy && lake env lean -DwarningAsError=true AuditAxioms.lean

# Zero-float SymPy & pytest suite
pytest -v tests/test_quantum_marginal_monogamy.py
```
