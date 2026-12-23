# Erdős Problem #97: Disproof of the Equidistant Multiplicity Conjecture for Convex Polygons (`Lean v4.36.0`)

**Authors:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`) & Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem; ORCID: `0009-0007-0497-5998`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the September 2026 negative resolution of Erdős Problem #97 by Liam Kruer, Jensen Kohlmeyer, and Liam Price (*"Unit distances in convex polygons"*), aligned character-for-character with [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/tree/e59248cf36535a88c7294aab38b7e07d6efa4d07) commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`.

## Verified Public Theorems (`comparator.json`)

1. **`Erdos97.erdos_97`** (*Erdős 1946/1987; disproved by Kruer–Kohlmeyer–Price 2026*):
   ```lean
   ¬ ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty 4 A
   ```
2. **`Erdos97.erdos_97.variants.k_equidistant`** (*Erdős 1987; disproved by Kruer–Kohlmeyer–Price 2026*):
   ```lean
   ¬ ∃ k : ℕ, ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty k A
   ```

## Supporting Architecture (`Erdos97Proofs.lean`)

- **`Erdos97Proofs.convexIndep_image_toR2` & `H`**: Maps `ℂ` isometrically to `ℝ² = EuclideanSpace ℝ (Fin 2)` and proves that strict pairwise negativity of the radial supporting functional `H(z, w) = Re(z * conj(w - z)) < 0` implies `ConvexIndep`.
- **`Erdos97Proofs.exists_unit_core`**: Proves by strong finite descent that any finite point set in `ℂ` with unit-distance degree sum strictly exceeding `2(k - 1)|P|` contains a nonempty subset of minimum unit-distance degree `≥ k`.
- **`Erdos97Proofs.lemma_3_1` & `aPt_edge_dist_identity`**: Establishes the base-5 / base-25 dominance bound `27 |T_B - T_A| < 50 (X_B - X_A)^2` and the exact quartic cancellation `|a_A - a_B|^2 = 1 + (ε^4 / 4)(X_A + X_B)^4` across edges of the `d`-regular middle-levels bipartite graph (`d = 4k`).
- **`Erdos97Proofs.arccos_cFun_not_separable` & `exists_subbox_avoiding_list`**: Eliminates multivariate differential calculus and Baire category theory via a 6-point quadratic Lagrange non-separability proof for `arccos((1 - x^2 - y^2) / (2xy))` combined with finite nested-box avoidance, ensuring all `2^|E|` boolean rotation products `Wprod` are distinct.
- **`Erdos97Proofs.exists_convex_unit_distance`**: Internal supporting theorem establishing `∀ k : ℕ, ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ (∀ p ∈ A, (A.filter fun q ↦ dist p q = 1).card ≥ k)`, from which both upstream equidistant theorems follow immediately at `r = 1 > 0`.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

Axiom footprint verified at compile time by `Audit.lean`: strictly `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` `admit`, and `0` `native_decide`.
