import Lean
import RankLab

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut todo : List Name := []
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`RankLab).isPrefixOf m then
      logInfo m!"{m} {d.constNames.size}"
      for n in d.constNames do
        let some c := env.toKernelEnv.find? n | throwError "missing {n}"
        if c.isAxiom then throwError "unexpected {n}"
        if c.isUnsafe || c.isPartial then
          logInfo m!"{n} isUnsafe {c.isUnsafe}, partial {c.isPartial}, direct uses {c.getUsedConstantsAsSet.toList}"
          continue
        todo := n :: todo
  logInfo m!"roots {todo.length}"
  let mut seen : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.toKernelEnv.find? n | throwError "missing {n}"
    if c.isUnsafe || c.isPartial then throwError "non-total or untrusted declaration {n}"
    if c.isAxiom then
      axs := axs.insert n
      unless [`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected foundation {n}"
    for dep in c.getUsedConstantsAsSet do
      todo := dep :: todo
  logInfo m!"reachable {seen.size} axioms {axs.toList}"
