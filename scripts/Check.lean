import OneRound
import Lean.Util.CollectAxioms

-- Type-check the public theorem and each of the guarantees directly.
open OneRound

example : TightGuarantee (2 * (Real.sqrt 39 - 6)) := tight_guarantee
example : ArbitraryAccuracy ratio := tight_guarantee.algorithm
example : Achievable ratio := tight_guarantee.polynomialQueries
example : Hard ratio := tight_guarantee.hardness
example : DistributionalHard ratio := tight_guarantee.commonDistribution
example : IsLUB {s : ℝ | Attainable s} ratio := tight_guarantee.supremum

#print axioms OneRound.Batch.efficient
#print axioms OneRound.Hardness.hardness
#print axioms OneRound.tight_guarantee

open Lean in
run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms ``OneRound.tight_guarantee do
    unless permitted.contains ax do
      throwError "Unexpected axiom {ax}"
