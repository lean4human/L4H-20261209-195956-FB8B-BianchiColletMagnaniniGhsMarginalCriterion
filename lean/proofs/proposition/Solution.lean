-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.ErgmGhsMarginalConjectureRefutation

open D5.S3.StatisticalMechanics.ErgmGhsMarginalConjectureRefutation

private theorem homDensity_eq {m n : ℕ} (h : SimpleGraph (Fin m)) (g : SimpleGraph (Fin n)) :
    ErgmGhsMarginal.homDensity h g = homDensity h g := by
  delta ErgmGhsMarginal.homDensity homDensity
  delta ErgmGhsMarginal.homCount
    D5.S3.Combinatorics.ExtremalDensity.ThreeClassHomomorphismLimit.homCount
  rfl

private theorem hamiltonian_eq {n k : ℕ} (h : Fin k → Σ m, SimpleGraph (Fin m))
    (β : Fin k → ℝ) (g : SimpleGraph (Fin n)) :
    ErgmGhsMarginal.hamiltonian h β g = hamiltonian h β g := by
  delta ErgmGhsMarginal.hamiltonian hamiltonian
  simp only [homDensity_eq]

private theorem gibbsWeight_eq {n k : ℕ} (h : Fin k → Σ m, SimpleGraph (Fin m))
    (β : Fin k → ℝ) :
    ErgmGhsMarginal.gibbsWeight (n := n) h β = gibbsWeight (n := n) h β := by
  funext g
  delta ErgmGhsMarginal.gibbsWeight gibbsWeight
  simp only [hamiltonian_eq]

private theorem expectation_eq {n k : ℕ} (h : Fin k → Σ m, SimpleGraph (Fin m))
    (β : Fin k → ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    ErgmGhsMarginal.expectation h β f = expectation h β f := by
  delta ErgmGhsMarginal.expectation expectation
  rw [gibbsWeight_eq]

private theorem edgeIndicator_eq {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    ErgmGhsMarginal.edgeIndicator e = edgeIndicator e := by
  funext g
  rfl

private theorem u3_eq {n k : ℕ} (h : Fin k → Σ m, SimpleGraph (Fin m))
    (β : Fin k → ℝ) (e f g : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    ErgmGhsMarginal.u3 h β e f g = u3 h β e f g := by
  delta ErgmGhsMarginal.u3 u3
  simp only [expectation_eq, edgeIndicator_eq]

private theorem target_eq_claim : wishpool_target_prop = claim := by
  delta wishpool_target_prop claim
  simp only [expectation_eq, edgeIndicator_eq, u3_eq]

/-- The fixed TrureTuring declaration refutes the Section 4 marginal criterion. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rw [target_eq_claim]
  exact result
