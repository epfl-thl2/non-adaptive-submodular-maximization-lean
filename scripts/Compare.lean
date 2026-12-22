-- Run through scripts/compare.sh --local, which loads Main from the Comparator checkout.
import Main

open Comparator

private def exportModule (mod : Lean.Name) (targets : Array Lean.Name) : IO String := do
  let some path ← IO.getEnv "PROJECT_LEAN_PATH"
    | throw <| IO.userError "Missing project search path"
  IO.println s!"Exporting {mod}"
  IO.Process.run {
    cmd := "lean4export"
    args := #[mod.toString, "--"] ++ targets.map (·.toString)
    env := #[("LEAN_PATH", some path)]
  }

-- Use Comparator's own target lists, comparison, axiom check and kernel replay.
private def compareLocal : M Unit := do
  let targets := (← builtinTargets) ++ (← getTheoremNames) ++ (← getLegalAxioms) ++
    (← primitiveTargets)
  let reference ← exportModule (← getChallengeModule) targets
  let solution ← exportModule (← getSolutionModule) targets
  verifyMatch reference solution
  IO.println "Comparator accepted the proof."

#eval show IO Unit from do
  let json ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile "comparator.json")
  let config : Config ← IO.ofExcept <| Lean.fromJson? json
  M.run compareLocal config
