
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.getRoot == `Proofs || modName.getRoot == `Specification then
      for declName in data.constNames do
        let some info := env.find? declName | throwError "Cannot inspect {declName} in {modName}"
        if info.isTheorem || info.isAxiom then
          for ax in ← collectAxioms declName do
            unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "{modName}: {declName} depends on {ax}"
          count := count + 1
  if count == 0 then throwError "No proof declarations found"
  logInfo m!"Checked {count} proof declarations"
