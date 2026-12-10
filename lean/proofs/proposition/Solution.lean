-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.ErgmGhsMarginalConjectureRefutation

open D5.S3.StatisticalMechanics.ErgmGhsMarginalConjectureRefutation in
/-- The fixed TrureTuring declaration refutes the Section 4 marginal criterion. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, ErgmGhsMarginal.u3, u3,
    ErgmGhsMarginal.expectation, expectation, ErgmGhsMarginal.edgeIndicator, edgeIndicator,
    ErgmGhsMarginal.gibbsWeight, gibbsWeight, ErgmGhsMarginal.hamiltonian, hamiltonian,
    ErgmGhsMarginal.homDensity, homDensity, ErgmGhsMarginal.homCount,
    D5.S3.Combinatorics.ExtremalDensity.ThreeClassHomomorphismLimit.homCount] using result
