import EntropyRealPowers
import Lean.Util.CollectAxioms
import Lean.DeclarationRange

/-!
# Verification of the library and the proof index

Run `lake env lean Audit.lean` from the package directory after `lake build`.
The checks below are independent of the mathematical proofs. They import the
compiled library exactly as an application would. The default check is
read-only. See README.md for updating line numbers after a TeX reflow.
-/

#print axioms RealPowers.Statements.monotonicity
#print axioms RealPowers.Statements.hyperbolicity
#print axioms RealPowers.Statements.transversality
#print axioms RealPowers.Statements.speed

#print axioms RealPowers.monotonicity_of_entropy
#print axioms RealPowers.density_of_hyperbolicity
#print axioms RealPowers.transversality_at_period
#print axioms RealPowers.preimage_speed_at_parameter
#print axioms RealPowers.first_return_bound
#print axioms RealPowers.sign_on_inverse
#print axioms RealPowers.negative_cycle_estimate

open Lean Elab Command

/- The four propositions are written with Mathlib alone. Check both
that their definitions contain no reference to the proof library and
that the type of each public proof is the corresponding proposition. -/
private def checkStatements : CommandElabM Unit := do
  let env ← getEnv
  let pairs := #[
    (`RealPowers.Statements.Theorem1_1, `RealPowers.Statements.monotonicity),
    (`RealPowers.Statements.Theorem1_2, `RealPowers.Statements.hyperbolicity),
    (`RealPowers.Statements.Theorem1_3, `RealPowers.Statements.transversality),
    (`RealPowers.Statements.Theorem1_4, `RealPowers.Statements.speed)]
  for (statement, proof) in pairs do
    let some (.defnInfo prop) := env.find? statement | throwError "Missing statement {statement}"
    -- Lean shares the elementary proof of (1 + 1).AtLeastTwo used by
    -- numerals. In the compiled module this internal proof has a name
    -- under Theorem1_1 even where it occurs again in 1.2 and 1.4.
    -- Check both its type and its body. No definition or theorem from
    -- a proof file may enter through such an auxiliary declaration.
    for dep in prop.value.getUsedConstants do
      let some idx := env.getModuleIdxFor? dep | continue
      let mod := env.header.moduleNames[idx]!
      if !(`EntropyRealPowers).isPrefixOf mod then continue
      unless mod == `EntropyRealPowers.Statements && dep.isInternal do
        throwError "{statement} depends on the project declaration {dep}"
      let some (.thmInfo aux) := env.find? dep
        | throwError "Unexpected local definition {dep} in {statement}"
      for expr in [aux.type, aux.value] do
        for ref in expr.getUsedConstants do
          if let some j := env.getModuleIdxFor? ref then
            if (`EntropyRealPowers).isPrefixOf env.header.moduleNames[j]! then
              throwError "The auxiliary proof {dep} uses the project declaration {ref}"
    let some (.thmInfo thm) := env.find? proof | throwError "Missing proof {proof}"
    unless thm.type.isConstOf statement do
      throwError "{proof} should have type {statement}"
  logInfo "All four statements use only external definitions and have proofs of exactly those types."

/- Looking only at the terms would miss an unused import. Check the
module dependencies as well, so a reader can still load the statements
without the proof files. The second check allows the proof modules to
use the analytic argument directly but keeps them independent of Main. -/
private def checkImports : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? `EntropyRealPowers.Statements
    | throwError "Missing Statements.lean"
  for imp in env.header.moduleData[idx]!.imports do
    unless (`Init).isPrefixOf imp.module || (`Mathlib).isPrefixOf imp.module do
      throwError "Unexpected import {imp.module} in Statements.lean"
  let mut pending := [`EntropyRealPowers.StatementProofs]
  let mut seen : NameSet := {}
  repeat
    let mod :: rest := pending | break
    pending := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    if mod == `EntropyRealPowers.Main then
      throwError "StatementProofs.lean depends on Main.lean"
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    for imp in env.header.moduleData[idx]!.imports do
      if (`EntropyRealPowers).isPrefixOf imp.module then
        pending := imp.module :: pending
  logInfo "Statements imports only Mathlib and neither file depends on Main."

/- This check concerns every declaration of the library, including
auxiliary results outside the two main proofs. The module name comes
from Lean's environment, so private names are included as well. -/
private def checkProofAxioms : CommandElabM Unit := do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if !(`EntropyRealPowers).isPrefixOf name then continue
    modules := modules + 1
    for decl in data.constNames do
      declarations := declarations + 1
      for ax in ← collectAxioms decl do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {decl} from {name}"
  if declarations == 0 then throwError "The library has no imported declarations"
  logInfo m!"Checked the axiom dependencies of {declarations} declarations in {modules} modules."

/- Check that every source file in the library directory is imported by
the single entry point. Run this file from the directory of the package. -/
private def checkLibraryModules : CommandElabM Unit := do
  let env ← getEnv
  -- Include subdirectories so that adding a new proof in a nested
  -- module cannot silently leave it outside the axiom check and replay.
  for path in ← System.FilePath.walkDir "EntropyRealPowers" do
    if path.extension != some "lean" then continue
    let modName ← moduleNameOfFileName path none
    unless env.header.moduleNames.contains modName do
      throwError "Library module {modName} is absent from the main import"

/- Each row in the proof index starts with a link to the manuscript.
Each following link in that row contains one theorem name in backticks.
A renamed declaration or a link to a different module fails the check.
When Lean supplies the declaration range we also verify the line number. -/
private def checkTheoremLinks : CommandElabM Unit := do
  let env ← getEnv
  let index ← IO.FS.readFile "ProofIndex.md"
  let mut rows : Nat := 0
  let mut references : Nat := 0
  for line in index.splitOn "\n" do
    if !line.startsWith "| [" then continue
    rows := rows + 1
    let links := (line.splitOn "[`").drop 1
    if links.isEmpty then throwError "Missing theorem link in {line}"
    for link in links do
      let parts := link.splitOn "`](EntropyRealPowers/"
      let [relative, path] := parts | throwError "Malformed link in {line}"
      let name := `RealPowers ++ relative.toName
      let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
      let some idx := env.getModuleIdxFor? name | throwError "Unimported theorem {name}"
      let [file, anchor] := path.splitOn ".lean#L" | throwError "Missing line number in {line}"
      let some pos := (anchor.splitOn ")").head!.toNat? | throwError "Invalid line number in {line}"
      if let some ranges ← findDeclarationRanges? name then
        let actual := ranges.selectionRange.pos.line
        unless actual == pos do throwError "Update the link to {name}. Its line is {actual}"
      unless env.header.moduleNames[idx]! == `EntropyRealPowers ++ file.toName do
        throwError "Wrong module for {name} in {line}"
      references := references + 1
  unless rows == 70 do throwError "Expected 70 numbered statements, found {rows}"
  logInfo m!"Verified {references} links to Lean theorems for {rows} numbered statements."

/- The PDF can be compiled on its own. Check the embedded source against
Statements.lean, including indentation and line numbers. Reading the four
definitions up to the next blank line also detects a newly added hypothesis
or conclusion which was left out of the guide. Each line must appear
once in the explanation and once in a complete statement at the end. -/
private def checkGuide : CommandElabM Unit := do
  let src := (← IO.FS.readFile "EntropyRealPowers/Statements.lean").splitOn "\n"
  let guide := (← IO.FS.readFile "docs/reading-the-lean-statements.tex").splitOn "\n"
  let mut expected : Array (Nat × String) := #[]
  let mut inStatement := false
  let mut total := 0
  for line in src, i in [1:src.length+1] do
    if line.startsWith "def Theorem" then
      inStatement := true
      total := total + 1
    if line.isEmpty then inStatement := false
    if inStatement then expected := expected.push (i, line)
  unless total == 4 do throwError "Expected four definitions in Statements.lean"
  let marker := "\\begin{Lean}[firstnumber="
  let copies := expected ++ expected
  let mut complete := 0
  let mut appendix := false
  let mut number := 0
  let mut count := 0
  for line in guide do
    if line.endsWith "\\label{app:full}" then
      unless !appendix && count == expected.size && number == 0 do
        throwError "The explanations must cover all four statements before the appendix."
      appendix := true
    if line.startsWith marker then
      unless number == 0 do throwError "Unclosed Lean block in the guide"
      let some first := ((line.drop marker.length).dropEnd 1).copy.toNat?
        | throwError "Invalid line number in {line}"
      if appendix then
        let name := "def Theorem1_" ++ toString (complete + 1) ++ " "
        let some (_, text) := copies[count]? | throwError "Extra block in the appendix"
        unless text.startsWith name do
          throwError "Expected an uninterrupted copy starting with {name}"
        complete := complete + 1
      number := first
    else if line == "\\end{Lean}" then
      if number == 0 then throwError "Unexpected end of a Lean block in the guide"
      number := 0
    else if number > 0 then
      let some (i, text) := copies[count]? | throwError "Extra Lean code in the guide"
      unless i == number && line == text do
        throwError "Update the guide at line {i} of Statements.lean. Expected '{text}'."
      number := number + 1
      count := count + 1
  unless appendix && number == 0 && count == copies.size && complete == total do
    throwError "Incomplete Lean excerpts in the reading guide"
  logInfo m!"Verified both copies of all {expected.size} statement lines in the guide."

/- The article uses a common counter for theorems, propositions and lemmas,
reset at each numbered section. We compare the titles, the order and the
source positions without needing a TeX installation or an auxiliary file.

Reflowing a paragraph changes many line numbers at once. If the author
explicitly requests a refresh, only the positions in the TeX links may
change. A new result, a change in title or an error in an earlier check
must still be resolved before writing anything. -/
private def checkManuscript : CommandElabM Unit := do
  let path : System.FilePath := "docs/entropy-and-hyperbolicity-real-powers.tex"
  let refresh := (← IO.getEnv "REAL_POWERS_REFRESH_LINKS") == some "1"
  if ← path.pathExists then
    let article ← IO.FS.readFile path
    let src := article.splitOn "\n"
    let index ← IO.FS.readFile "ProofIndex.md"
    let rows := (index.splitOn "\n").filter (fun line ↦ line.startsWith "| [")
    let mut revised := index
    let mut sectionNo := 0
    let mut resultNo := 0
    let mut total := 0
    let mut changes : Nat := 0
    for line in src, i in [1:src.length+1] do
      if line.startsWith "\\section{" then
        sectionNo := sectionNo + 1
        resultNo := 0
      for kind in ["theorem", "proposition", "lemma"] do
        if !line.startsWith ("\\begin{" ++ kind ++ "}[") then continue
        let some title := (line.splitOn "[")[1]? | throwError "No title at line {i}"
        let title := (title.splitOn "]").head!
        resultNo := resultNo + 1
        let start := s!"| [{kind.capitalize} {sectionNo}.{resultNo}]({path}#L"
        let header := s!"{start}{i}) | {title} |"
        let some row := rows[total]? | throwError "Missing row for {header}"
        unless row.startsWith start do throwError "Expected {header} in the proof index"
        let anchor := ((row.drop start.length).copy.splitOn ")").head!
        let old := s!"{start}{anchor}) | {title} |"
        unless anchor.toNat?.isSome && row.startsWith old do
          throwError "Expected {header} in the proof index"
        unless row.startsWith header do
          unless refresh do
            throwError "Stale TeX line. Expected {header}. See the link check in README.md."
          revised := revised.replace old header
          changes := changes + 1
        total := total + 1
    unless total == rows.length do throwError "The proof index has extra rows"
    if revised != index then
      if (← get).messages.hasErrors then throwError "Resolve the errors before updating links"
      unless (← IO.FS.readFile "ProofIndex.md") == index && (← IO.FS.readFile path) == article do
        throwError "The manuscript or the index changed during the check. Please run it again."
      IO.FS.writeFile "ProofIndex.md" revised
      logInfo m!"Updated {changes} TeX line numbers in ProofIndex.md."
    logInfo m!"Matched all {total} entries to the numbered statements of the manuscript."
  else
    throwError "The manuscript at {path} is required for the audit."

/- Run the checks in order. A failed check stops the command before
the optional final update of source positions. -/
run_cmd do
  checkStatements
  checkImports
  checkProofAxioms
  checkLibraryModules
  checkTheoremLinks
  checkGuide
  checkManuscript
