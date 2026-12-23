/-
The comparison of `CompareConstants.lean` with little memory: it reads the compiled files of the
modules that are given, without importing them (nor Mathlib).

  lake env lean --run scripts/CompareModules.lean MyPaperChallenge MyPaper.Defs MyPaper.Main …
-/
import Lean
open Lean

/-- The height of a definition, as text. -/
def height : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => toString n

/-- The constants of a compiled module, with the bodies that are not exported. -/
def constantsOf (mod : Name) : IO (Array ConstantInfo) := do
  let base ← findOLean mod
  let mut parts := #[base]
  for ext in ["server", "private"] do
    let p := base.addExtension ext
    if ← p.pathExists then parts := parts.push p
  let data ← readModuleDataParts parts
  let some (d, _) := data.back? | throw <| IO.userError s!"no data for {mod}"
  return d.constants

/-- Compare the constants of the module `args[0]` with those of the other modules. -/
def main (args : List String) : IO UInt32 := do
  let challenge :: mods := args | throw <| IO.userError "usage: CompareModules Challenge Module…"
  initSearchPath (← findSysroot)
  let mut project : NameMap ConstantInfo := {}
  for m in mods do
    for c in ← constantsOf m.toName do project := project.insert c.name c
  let mut bad := 0
  let cs ← constantsOf challenge.toName
  for i in cs do
    let mut what := #[]
    match project.find? i.name with
    | none => what := #["is not in these modules"]
    | some j =>
      if i.type != j.type then what := what.push "type"
      if i.levelParams != j.levelParams then what := what.push "universe levels"
      if let .defnInfo a := i then
        if let .defnInfo b := j then
          if a.value != b.value then what := what.push "value"
          if height a.hints != height b.hints then
            what := what.push s!"height {height a.hints} ≠ {height b.hints}"
        else what := what.push "kind"
    unless what.isEmpty do
      bad := bad + 1
      IO.println s!"{i.name}: {", ".intercalate what.toList}"
  IO.println s!"{cs.size} constants, {bad} different"
  return if bad == 0 then 0 else 1
