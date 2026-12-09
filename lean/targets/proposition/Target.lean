import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Sym.Card

open scoped BigOperators

/-- The number of adjacency-preserving vertex maps. -/
noncomputable def ErgmGhsMarginal.homCount {v n : ℕ} (G : SimpleGraph (Fin v)) (H : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {f : Fin v → Fin n // ∀ i j, G.Adj i j → H.Adj (f i) (f j)}

/-- The fraction of vertex maps that preserve adjacency. -/
noncomputable def ErgmGhsMarginal.homDensity {m n : ℕ} (h : SimpleGraph (Fin m)) (g : SimpleGraph (Fin n)) : ℝ :=
  (ErgmGhsMarginal.homCount h g : ℝ) / (n : ℝ) ^ m

/-- The homomorphism-density Hamiltonian for an arbitrary finite graph family. -/
noncomputable def ErgmGhsMarginal.hamiltonian {n k : ℕ} (h : Fin k → Σ m, SimpleGraph (Fin m))
    (β : Fin k → ℝ) (g : SimpleGraph (Fin n)) : ℝ :=
  (n : ℝ) ^ 2 * dotProduct β (fun j => ErgmGhsMarginal.homDensity (h j).2 g)

/-- The Gibbs probability of a labeled graph, normalized over all simple graphs. -/
noncomputable def ErgmGhsMarginal.gibbsWeight {n k : ℕ} (h : Fin k → Σ m, SimpleGraph (Fin m))
    (β : Fin k → ℝ) (g : SimpleGraph (Fin n)) : ℝ :=
  Real.exp (ErgmGhsMarginal.hamiltonian h β g) / ∑ g : SimpleGraph (Fin n), Real.exp (ErgmGhsMarginal.hamiltonian h β g)

/-- Expectation under the graph Gibbs law. -/
noncomputable def ErgmGhsMarginal.expectation {n k : ℕ} (h : Fin k → Σ m, SimpleGraph (Fin m))
    (β : Fin k → ℝ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  dotProduct (ErgmGhsMarginal.gibbsWeight h β) f

/-- The indicator of an edge of the complete labeled graph. -/
noncomputable def ErgmGhsMarginal.edgeIndicator {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet)
    (g : SimpleGraph (Fin n)) : ℝ :=
  g.edgeSet.indicator (fun _ => 1) e.val

/-- The third Ursell function, including triples with repeated edges. -/
noncomputable def ErgmGhsMarginal.u3 {n k : ℕ} (h : Fin k → Σ m, SimpleGraph (Fin m)) (β : Fin k → ℝ)
    (e f g : (⊤ : SimpleGraph (Fin n)).edgeSet) : ℝ :=
  ErgmGhsMarginal.expectation h β (fun a => ErgmGhsMarginal.edgeIndicator e a * ErgmGhsMarginal.edgeIndicator f a * ErgmGhsMarginal.edgeIndicator g a) -
  ErgmGhsMarginal.expectation h β (ErgmGhsMarginal.edgeIndicator e) *
    ErgmGhsMarginal.expectation h β (fun a => ErgmGhsMarginal.edgeIndicator f a * ErgmGhsMarginal.edgeIndicator g a) -
  ErgmGhsMarginal.expectation h β (ErgmGhsMarginal.edgeIndicator f) *
    ErgmGhsMarginal.expectation h β (fun a => ErgmGhsMarginal.edgeIndicator e a * ErgmGhsMarginal.edgeIndicator g a) -
  ErgmGhsMarginal.expectation h β (ErgmGhsMarginal.edgeIndicator g) *
    ErgmGhsMarginal.expectation h β (fun a => ErgmGhsMarginal.edgeIndicator e a * ErgmGhsMarginal.edgeIndicator f a) +
  2 * ErgmGhsMarginal.expectation h β (ErgmGhsMarginal.edgeIndicator e) * ErgmGhsMarginal.expectation h β (ErgmGhsMarginal.edgeIndicator f) *
    ErgmGhsMarginal.expectation h β (ErgmGhsMarginal.edgeIndicator g)

/-- The marginal criterion conjectured for general exponential random graphs.
`Fin (k + 1)` indexes every nonempty finite family, with its first graph an edge. -/
def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ) (h : Fin (k + 1) → Σ m, SimpleGraph (Fin m)) (β : Fin (k + 1) → ℝ),
    h 0 = ⟨2, (⊤ : SimpleGraph (Fin 2))⟩ →
    (∀ j, j ≠ 0 → 0 ≤ β j) →
    ((∀ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
      (1 / 2 : ℝ) ≤ ErgmGhsMarginal.expectation h β (ErgmGhsMarginal.edgeIndicator e)) ↔
     ∀ e f g : (⊤ : SimpleGraph (Fin n)).edgeSet, ErgmGhsMarginal.u3 h β e f g ≤ 0)
