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

#check C19Bell.CornerPair.exchange
#print axioms C19Bell.CornerPair.exchange
#check C19Bell.CornerPair.bonds
#print axioms C19Bell.CornerPair.bonds
#check C19Bell.CornerPair.full_sector
#print axioms C19Bell.CornerPair.full_sector
#check C19Bell.CornerPair.live_record
#print axioms C19Bell.CornerPair.live_record
#check C19Bell.DirectExclusion.classification
#print axioms C19Bell.DirectExclusion.classification
#check C19Bell.DirectExclusion.comparison
#print axioms C19Bell.DirectExclusion.comparison
#check C19Bell.Creation.no_exclusion
#print axioms C19Bell.Creation.no_exclusion
#check C19Bell.CornerPair.no_sum_decision
#print axioms C19Bell.CornerPair.no_sum_decision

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
    (``CornerPair.full_sector, [``SpinDimension.characterize, ``Whole.nonzero,
      ``CornerPair.dirac_iff, ``CornerPair.verdict]),
    (``CornerPair.no_sum_decision, [``DirectExclusion.same_total, ``CornerPair.zero_iff,
      ``CornerPair.verdict, ``C19Born.run]),
    (``CornerPair.exchange, [``Bits.relations, ``Creation.raiseBits]),
    (``CornerPair.components, [``Creation.raiseBits, ``LeanEinstein.V37Substrate.wedge]),
    (``CornerPair.area, [``CornerPair.components]),
    (``CornerPair.native, [``CornerPair.area, ``Count.W, ``Arrival.memory]),
    (``CornerPair.bonds, [``CornerPair.native, ``C19Born.areaLap]),
    (``CornerPair.amplitude, [``CornerPair.components, ``C19Pauli.Action.lift2]),
    (``CornerPair.spin_test, [``Creation.twice, ``CornerPair.exchange, ``SpinTest.determinant]),
    (``CornerPair.zero_iff, [``CornerPair.amplitude]),
    (``CornerPair.dirac_iff, [``CornerPair.zero_iff, ``Whole.nonzero, ``SpinDimension.mode]),
    (``CornerPair.live_record, [``CornerPair.native, ``SharedCorner.live, ``SharedCorner.recorded]),
    (``CornerPair.verdict, [``CornerPair.spin_test, ``CornerPair.zero_iff,
      ``SpinDimension.opposite, ``Creation.no_exclusion]),
    (``DirectExclusion.loop_sign, [``LeanDirac.cubical_gamma_anticommute,
      ``LeanDirac.cubical_gamma_square]),
    (``DirectExclusion.joint_loop, [``DirectExclusion.loop_sign]),
    (``DirectExclusion.one_word, [``DirectExclusion.joint_loop, ``Exchange.self_neg_zero]),
    (``DirectExclusion.exchange_sign, [``SpinDimension.mode, ``Exchange.self_neg_zero]),
    (``DirectExclusion.classification, [``DirectExclusion.exchange_sign, ``SharedCorner.recorded]),
    (``DirectExclusion.opposite_iff, [``DirectExclusion.classification, ``SharedCorner.controls]),
    (``DirectExclusion.native_zero, [``NativePair.labels, ``NativePair.mixed,
      ``DirectExclusion.exchange_sign, ``C19Born.next_step]),
    (``DirectExclusion.order_error, [``NativePair.labels]),
    (``DirectExclusion.comparison, [``DirectExclusion.order_error, ``SpinDimension.opposite,
      ``SharedCorner.controls]),
    (``DirectExclusion.same_total, [``SpinDimension.mode, ``SpinTest.other_axis]),
    (``DirectExclusion.same_decision, [``DirectExclusion.same_total, ``C19Born.free]),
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
