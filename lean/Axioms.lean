import VJson
import Emit
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Nothing is assumed beyond Lean's standard axioms, checked from outside the library so that no module of it is left out.
    Emit prints the assembly by running compiled code, so a definition may not be compiled as something else either. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for module in env.header.moduleNames, data in env.header.moduleData do
    unless module.getRoot ∈ [`Init, `Std, `Lean] do
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "{name} depends on {ax}"
        if let some other := Compiler.getImplementedBy? env name then
          -- Lean itself does this for the constructor number of an inductive type
          unless name matches .str _ "ctorIdx" && other == name.str "_impl" do throwError "{name} is compiled as {other}"
        if env.find? name matches some (.opaqueInfo _) then throwError "{name} is unknown to the kernel"
        if isExtern env name then throwError "{name} is compiled as foreign code"
        if (getInitFnNameFor? env name).isSome then throwError "{name} is computed when the program starts"
  if count < 1000 then throwError "only {toString count} constants found"
  logInfo m!"{count} constants use only the standard axioms"
