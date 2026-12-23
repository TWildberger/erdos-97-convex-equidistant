# Public Exposition & Specification Audit — Erdős Problem #97: Equidistant Vertices in Convex Polygons

**Authors:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`) & Anugya Sood (Department of Philosophy, The Hebrew University of Jerusalem; ORCID: `0009-0007-0497-5998`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`  
**Upstream Reference:** `google-deepmind/formal-conjectures` commit `e59248cf36535a88c7294aab38b7e07d6efa4d07`

---

## 1. Mathematical Overview

### 1.1 Background: Erdős (1946, 1987), Danzer, Fishburn–Reeds (1992), and Kruer–Kohlmeyer–Price (2026)

In 1946, Paul Erdős conjectured that every strictly convex polygon in the Euclidean plane $\mathbb{R}^2$ contains at least one vertex from which no three other vertices are equidistant. Ludwig Danzer disproved the $k = 3$ case with a $9$-vertex convex polygon (with vertex-dependent radii), and Peter Fishburn and James Reeds (1992) constructed a $20$-vertex convex polygon in which every vertex has three neighbors at **unit** distance $1$. Erdős (1987; Problem #97 on `erdosproblems.com/97`) subsequently asked:

1. (**`Erdos97.erdos_97`**) *Does every convex polygon have a vertex with no $4$ other vertices equidistant from it?*
2. (**`Erdos97.erdos_97.variants.k_equidistant`**) *Does there exist a universal constant $k \in \mathbb{N}$ such that every convex polygon has a vertex with no $k$ other vertices equidistant from it?*

In September 2026, Liam Kruer, Jensen Kohlmeyer, and Liam Price (*"Unit distances in convex polygons"*) answered both questions in the **negative**, proving the stronger unit-distance statement that for every $k \in \mathbb{N}$, there exists a finite point set $A \subset \mathbb{R}^2$ in strictly convex position (`ConvexIndep A`) such that every $p \in A$ has at least $k$ neighbors in $A$ at exact Euclidean distance $1$.

### 1.2 Algebraic & Calculus-Free Formalization (`Erdos97Proofs.lean`)

1. **Middle-levels base-5 / base-25 seed (`lemma_3_1` & `aPt_edge_dist_identity`):**
   For $k \ge 1$, set $d = 4k$ and take the $d$-regular middle-levels bipartite graph $G_d = (L \cup R, E)$ on $\mathrm{Fin}(2d - 1)$, where $L = \{A : |A| = d - 1\}$, $R = \{B : |B| = d\}$, and $E = \{(A, B) \in L \times R : A \subseteq B\}$. Assigning subset sums $X_S = \sum_{j \in S} 5^j$ and $T_S = \sum_{j \in S} 25^j$ yields $27 |T_{S'} - T_S| < 50 (X_{S'} - X_S)^2$ for $S \ne S'$, while across every edge $B = A \cup \{j\}$ one has $T_B - T_A = (X_B - X_A)^2$. Placing
   $$a_L(\varepsilon, A) = \varepsilon X_A + i\left(-\frac{1}{2} + \varepsilon^2\left(X_A^2 + \frac{1}{2}T_A\right)\right), \qquad a_R(\varepsilon, B) = -\varepsilon X_B + i\left(\frac{1}{2} + \varepsilon^2\left(-X_B^2 + \frac{1}{2}T_B\right)\right)$$
   cancels the $O(\varepsilon^2)$ distance error identically, leaving $|a_L(A) - a_R(B)|^2 = 1 + \frac{\varepsilon^4}{4}(X_A + X_B)^4$, while ensuring pairwise distinct moduli in $(1/3, 3/4)$ and strict radial separation $H(a_u, a_v) = \operatorname{Re}(a_u \overline{(a_v - a_u)}) \le -\frac{1}{54}\varepsilon^2$ for $u \ne v$.
2. **Closed-form unit rotations & 6-point algebraic non-separability (`edge_rotation_properties` & `arccos_cFun_not_separable`):**
   Rescaling $b_v(\rho) = (1 + \rho_v) a_v(\varepsilon)$ with $\rho_v \in [0, \varepsilon^5]$ determines an exact unit complex multiplier $w_e(\rho) = \mathrm{rot}(\theta_e(\rho))$ satisfying $|b_A(\rho) - b_B(\rho) w_e(\rho)| = 1$ and $|w_e(\rho) - 1| \le 300 M^4 \varepsilon^3$. Instead of multivariate differential calculus or Baire category theory, evaluating a $4$-point mixed finite difference across $3 \times 2 = 6$ grid points reduces additive separability of $\arccos((1 - x^2 - y^2)/(2xy))$ to a quadratic polynomial in $x^2$ with positive leading coefficient $(y_1 - y_0)^2 + 2 y_0 y_1 (1 - \cos\gamma) > 0$ vanishing at three distinct points $x_0^2 < x_1^2 < x_2^2$. Finite nested-box shrinking (`exists_subbox_avoiding_list`) then selects $\rho \in [0, \varepsilon^5]^V$ making all $2^{|E|}$ boolean rotation products $W(\rho, a)$ distinct.
3. **Global strict convexity and $k$-core extraction (`convexIndep_image_toR2` & `exists_unit_core`):**
   At explicit $\varepsilon = \min((10^6 (|E|+1) M^6)^{-1}, \eta_0 (100 M^2)^{-1})$, the rotated cloud $P = \{b_v(\rho) W(\rho, a)\}$ preserves $H(z, w) < 0$ for all $z \ne w \in P$ (certifying `ConvexIndep`) and has $|E| \cdot 2^{|E|} = 2k |P| > 2(k - 1)|P|$ ordered unit-distance pairs. Strong finite descent extracts a nonempty subset $A \subseteq P$ of minimum unit-distance degree $\ge k$, discharging both public theorems at uniform radius $r = 1 > 0$.

---

## 2. Specification & Multi-Kernel Parity Audit

1. **Verbatim Upstream Definition & Signature Alignment (`Challenge.lean` & `Solution.lean`):**
   - `scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)` and `EuclideanGeometry.ConvexIndep`: aligned character-for-character with `FormalConjecturesForMathlib/Geometry/2d.lean`.
   - `Erdos97.{HasNEquidistantPointsAt, HasNEquidistantPointsOn, HasNEquidistantProperty}`, `Erdos97.erdos_97`, and `Erdos97.erdos_97.variants.k_equidistant`: aligned character-for-character with `FormalConjectures/ErdosProblems/97.lean` at `e59248cf36535a88c7294aab38b7e07d6efa4d07`.
   - The stronger unit-distance theorem `Erdos97Proofs.exists_convex_unit_distance` is kept strictly internal to `Erdos97Proofs.lean` so `Challenge.lean` and `comparator.json` expose 100% upstream-aligned declarations (`mismatches=0`).
2. **Axiom & Kernel Replay Hygiene (`Audit.lean` & `leanchecker`):**
   - `Audit.lean` verifies at compile time that both public theorems depend only on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`) and enforces byte-for-byte declaration-skeleton parity between `Challenge.lean` and `Solution.lean`, independently replayed with `leanchecker --fresh Solution`.
