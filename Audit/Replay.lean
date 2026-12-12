import Lean

/-! Recheck the project's logical declarations, including private and generated
lemmas. Replay each module against its own imports so file-private names from
different modules remain distinct. See Audit/check.sh. -/
open Lean

private def checkModules (env : Environment) : IO Unit := do
  for path in ← System.FilePath.walkDir "BQL" do
    if path.extension == some "lean" then
      let mod := (String.intercalate "." (path.withExtension "").components).toName
      unless env.header.moduleNames.contains mod do
        throw <| IO.userError s!"BQL does not import {mod}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {}
  let lib ← importModules #[{module := `BQL}] {}
  checkModules lib
  let source ← importModules (#[{module := `BQL}] ++ args.toArray.map (fun n => {module := n.toName})) {}
  let mut axioms : NameSet := {}
  let mut names : NameSet := {}
  let mut auditDecls := 0
  let mut modules := 0
  let mut libraryDecls := 0
  let mut thms := 0
  let mut runtime := 0
  for mod in source.header.moduleNames, data in source.header.moduleData do
    if base.header.moduleNames.contains mod then continue
    let inLib := lib.header.moduleNames.contains mod
    if inLib then modules := modules + 1
    let mut localDecls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      -- Match Lean.Environment.replay. The compiler can encode runtime
      -- helpers as unsafe axiomInfo (e.g. _elambda_1). Check below that
      -- none of these helpers occur in the logical dependency graph.
      if ci.isUnsafe || ci.isPartial then
        runtime := runtime + 1
        continue
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected axiom {ci.name} in {mod}"
      if inLib && ci.isTheorem then thms := thms + 1
      localDecls := localDecls.insert ci.name ci
      if inLib then names := names.insert ci.name
    if inLib then libraryDecls := libraryDecls + localDecls.size
    else auditDecls := auditDecls + localDecls.size
    let imported ← importModules data.imports {}
    let checked ← (imported.setMainModule mod).replay localDecls
    for (name, ci) in localDecls do
      let some result := checked.find? name
        | throw <| IO.userError s!"Missing declaration {name} after replay"
      unless result.type == ci.type && result.value? true == ci.value? true do
        throw <| IO.userError s!"Changed type or value of {name} after replay"
    -- Collect on the replayed module, including every occurrence of shared
    -- generated equations that the aggregate environment would coalesce.
    let inspect : CollectAxioms.M Unit := do
      for (name, _) in localDecls do CollectAxioms.collect name
    let (_, state) := (inspect.run checked).run {}
    for name in state.visited do
      let some info := checked.checked.get.find? name
        | throw <| IO.userError s!"Missing dependency {name}"
      if info.isUnsafe || info.isPartial then
        throw <| IO.userError s!"Logical declaration depends on runtime declaration {name}"
    for name in state.axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains name do
        throw <| IO.userError s!"Unexpected dependency {name} in {mod}"
      axioms := axioms.insert name
  IO.println s!"BQL kernel replay passed for {modules} modules and {names.toList.length} distinct logical declarations."
  IO.println s!"Replayed {libraryDecls} library entries including {thms} theorem entries (also generated lemmas)."
  IO.println s!"Replayed {auditDecls} additional audit entries."
  IO.println s!"Excluded {runtime} unsafe or partial runtime entries. No logical declaration depends on one."
  IO.println s!"Transitive axioms {axioms.toList}"
