import Emit
import Lean.Elab.Command

/-! `make check-asm` runs this after the build. Lean's kernel computes the files in `asm/` from the
    programs in the theorems, so what ships depends neither on the compiler, nor on a definition that
    is compiled as something else, nor on who wrote the files. Only `vjson.wat` is left out. Nothing
    uses it, and `make check-wat` compares it with `vjson.wasm`. -/

open Lean Elab Command

/-- Let the kernel prove that `name`, a list of `α`, has these elements. -/
def isKernelValue {α : Type} [ToExpr α] (decEq name : Name) (elements : List α) : CoreM Unit := do
  let (item, value) := (toTypeExpr α, toExpr elements)
  let goal := mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``List [0]) item) (mkConst name) value
  let decide := mkApp4 (mkConst ``instDecidableEqList [0]) item (mkConst decEq) (mkConst name) value
  let proof := mkApp3 (mkConst ``of_decide_eq_true) goal decide (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))
  let claim := .thmDecl { name := `Shipped ++ name, levelParams := [], type := goal, value := proof }
  if (← getEnv).addDeclCore 0 0 claim none matches .error _ then throwError "asm/ is not what the kernel computes for {name}"

run_cmd liftCoreM do
  for (name, ending) in [(``aarch64, "S"), (``x86_64, "S"), (``armv7, "S"), (``i686, "S"), (``Parser, "java")] do
    let text ← IO.FS.readFile s!"../asm/{name}.{ending}"
    -- the text ends in a newline, so nothing follows the last one
    let lines := (text.splitOn "\n").dropLast
    unless text == String.join (lines.map (· ++ "\n")) do throwError "asm/{name}.{ending} does not end in a newline"
    isKernelValue ``instDecidableEqString name lines
  isKernelValue ``instDecidableEqUInt8 ``wasm (← IO.FS.readBinFile "../asm/vjson.wasm").toList
  logInfo "the kernel computes the same files"
