import LeanBellDerivation

open Lean Elab Command C19Bell

#check Trial.ofRegions
#check Trial.separated
#check native_bound
#check sharp
#check common_bound
#check comparison
#print axioms native_bound
#print axioms comparison

-- Inspect the compiled declarations, including auxiliary proofs.
run_cmd do
  let env ← getEnv
  for h : i in *...env.header.moduleNames.size do
    let mod := env.header.moduleNames[i]
    if (`LeanBellDerivation).isPrefixOf mod then
      let names := env.header.moduleData[i]!.constNames
      for name in names do
        for ax in (← Lean.collectAxioms name) do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} uses {ax}"
      logInfo m!"CHECKED_MODULE {mod}"

-- Guard against accidentally replacing either experiment by a stipulated table.
run_cmd do
  let env ← getEnv
  let checks := [
    (``Trial.ofRegions, [``axis_bound]),
    (``Trial.separated, [``trace_eq, ``layers, ``step_local, ``C19Born.free,
      ``C19Born.unique_step, ``C19Born.gradient, ``LeanEinstein.v37_site_slope,
      ``LeanEinstein.Stage1.incident_is_native]),
    (``native_bound, [``trial_bound, ``four_numbers, ``Trial.separated]),
    (``face_table, [``C19Born.Angles.realize, ``C19Born.Optics.combined,
      ``C19Born.Optics.response, ``C19Born.Angles.aligned_share,
      ``C19Born.Angles.component_ratio, ``LeanEinstein.V37Substrate.action]),
    (``comparison, [``common_bound, ``trial_bound, ``Trial.separated,
      ``face_table, ``contrast_score, ``mismatch, ``above_two])]
  for (root, deps) in checks do
    let mut seen : NameSet := {}
    let mut queue := [root]
    while !queue.isEmpty do
      let decl := queue.head!
      queue := queue.tail!
      if seen.contains decl then continue
      seen := seen.insert decl
      if let some info := env.find? decl then
        for k in info.getUsedConstantsAsSet do
          if !seen.contains k then queue := k :: queue
    for dep in deps do
      unless seen.contains dep do throwError "{root} missing dependency {dep}"
    logInfo m!"Checked {deps.length} dependencies of {root}"
