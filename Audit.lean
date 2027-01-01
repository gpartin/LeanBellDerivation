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

#check SharedCorner.recorded
#check SharedCorner.substrate
#check C19Born.Optics.overlap_angle
#check SingletLaw.partition
#check SingletLaw.correlation_law
#check SingletLaw.joint_readout
#check SingletLaw.all_angles
#check SingletLaw.separated_gap
#print axioms SingletLaw.joint_readout
#print axioms SingletLaw.all_angles
#print axioms SingletLaw.separated_gap

#check C19Born.unique_run
#check SharedMemory.reverse_step
#check SharedMemory.reverse_run
#check SharedMemory.recover_corner
#check SharedMemory.recover_local
#check SharedMemory.angle_gap
#check SharedMemory.after_corner
#print axioms SharedMemory.recover_local
#print axioms SharedMemory.after_corner

#check Whole.translated
#check SharedCorner.controls
#check InternalChoice.global_dependence
#check InternalChoice.four_choices
#check InternalChoice.same_marginals
#check InternalChoice.joint_rates
#check InternalChoice.distinction
#print axioms InternalChoice.four_choices
#print axioms InternalChoice.distinction

#check Repeated.flat_memory
#check Repeated.exceptional_coverage
#check Repeated.no_open_selection
#check Repeated.required_spread
#check Repeated.required_bias
#check Repeated.singlet_excluded
#check Repeated.original_runs
#print axioms Repeated.exceptional_coverage
#print axioms Repeated.no_open_selection
#print axioms Repeated.original_runs
#check CornerPair.exchange
#check FullRecord.lab_window
#check FullRecord.balanced
#check FullRecord.long_run
#check FullRecord.prefix_local
#check FullRecord.required_change
#check FullRecord.sampling_gap
#check FullRecord.exceptional_success
#check FullRecord.unstable_success
#check SingletCoefficients.singlet
#check SingletCoefficients.not_product
#check SingletCoefficients.axis_weights
#print axioms FullRecord.balanced
#print axioms FullRecord.long_run
#print axioms FullRecord.sampling_gap
#print axioms FullRecord.exceptional_success
#print axioms SingletCoefficients.not_product
#print axioms SingletCoefficients.axis_weights
#check Opposite.reflected
#check Opposite.twin
#check Side.both
#check Side.substrate
#check Outgoing.three_records
#check Outgoing.physical_dials
#check Outgoing.separated
#check Outgoing.same_preparations
#check Outgoing.joint_test
#print axioms Side.substrate
#print axioms Outgoing.joint_test
#print axioms Outgoing.separated
#check SharedMemory.recover_local
#check Front.leading
#check Front.lab_leading
#check Readback.earlier
#check Readback.received
#check Readback.recover
#check Readback.distinguish
#check Readback.timing
#check Readback.local_test
#print axioms Readback.earlier
#print axioms Readback.distinguish
#print axioms Readback.timing
#print axioms Readback.local_test
#check Point.first
#check Point.no_early
#check Point.dial_only
#check Point.identifies
#check Point.Turn.tie
#check Point.simultaneous
#print axioms Point.three_signs
#print axioms Point.Turn.station_alternatives
#print axioms Point.simultaneous
#check LeanDirac.c19_complex_difference_is_transport_symbol
#check LeanDirac.cubic_character_neighbor
#check LeanDirac.periodic_quantized_add_char_bijective
#check C19Pauli.native_power
#check SpinDimension.characterize
#check Crossing.complete_inputs
#check Crossing.response
#check Crossing.no_ordered_area
#check Crossing.across_sites
#check Crossing.not_two_local_words
#check PacketPair.two_profiles
#check PacketPair.action_plane
#check PacketPair.separated
#print axioms Crossing.complete_inputs
#print axioms Crossing.no_ordered_area
#print axioms Crossing.not_two_local_words
#print axioms PacketPair.two_profiles
#print axioms PacketPair.separated
#check LeanDirac.cubicalBoundaryAxis
#check Bits.relations
#check CornerPair.native_memory
#check OneWord.entries
#check OneWord.sector_pair
#check OneWord.equal_energy_control
#check Unequal.inputs
#check Unequal.extra
#check OneWord.example_pair
#check OneWord.one_history
#check OneWord.control
#print axioms OneWord.sector_pair
#print axioms OneWord.one_history
#print axioms OneWord.control
#check Origin.before
#check Origin.trace
#check Origin.change_iff
#check Origin.switch_on
#check Origin.equal_size
#check Origin.spatial
#check Origin.any_layers
#check Origin.interaction_only
#print axioms Origin.balance
#print axioms Origin.verdict
#print axioms Origin.trace
#check CommonTurn.both
#check CommonTurn.half
#check CommonTurn.quarters
#check CommonTurn.fixed_iff
#check CommonTurn.classify
#check CommonTurn.from_geometry
#check CommonTurn.on_word
#print axioms CommonTurn.invariant_iff
#print axioms CommonTurn.unique_project
#print axioms CommonTurn.selection
#check CommonTurn.existing
#check CommonTurn.only_shape
#print axioms CommonTurn.native_word
#check FixedPair.amplitude
#check FixedPair.weight_law
#check FixedPair.weights
#check FixedPair.law
#check FixedPair.ceiling
#check FixedPair.optimal
#check FixedPair.gap
#print FixedPair.result
#print FixedPair.separatedLimit
#print axioms FixedPair.bell
#print axioms FixedPair.example_family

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


-- The eight accepted types and proof terms from LeanPool #1511 at 3c51ce2.
-- Adapted as standalone examples. See THIRD_PARTY_NOTICES.md and LICENSE-LeanPool.
section SubmittedStatements

open LeanDirac (UniformCell2 CubicalCell8 LatticeMomentum)
open LeanEinstein.Stage1 LeanEinstein.V37Substrate C19Born
open C19Bell C19Bell.CornerPair C19Bell.SpinDimension C19Bell.NativePair
open C19Bell.Creation (raiseBits Weights electron)
open C19Bell.SpinTest (partner)
open C19Bell.DirectExclusion (Test diagonal amp)
open C19Bell.SharedCorner (record)

-- problem_exchange
example :
    ∀ (u v : C3) (w : CubicalCell8),
      raiseBits u (raiseBits v w) = -raiseBits v (raiseBits u w) :=
  _root_.C19Bell.CornerPair.exchange

-- problem_bonds
example :
    ∀ (q : C19Born.Field) (w : CubicalCell8) (_root : w 0 = 1),
      lap (fun x => twoBits (raiseBits (q.chi x) (raiseBits (q.psi x) w))) = areaLap q :=
  _root_.C19Bell.CornerPair.bonds

-- problem_full_sector
example :
    ∀ (b : Bool) (k : LatticeMomentum) (x y : CubicalCell8)
      (_hx : x ∈ copySpace b) (_ex : shell8 k x) (_hy : y ∈ copySpace b) (_ey : shell8 k y)
      (_nx : x ≠ 0),
      ∃ u v : UniformCell2, mode b k u = x ∧ mode b k v = y ∧
        (∀ a, mode b k a = x → a = u) ∧ (∀ a, mode b k a = y → a = v) ∧
        (pair u v = 0 ↔ ∃ z : ℂ, y = z • x) ∧
        pair u (partner u) ≠ 0 ∧ LinearIndependent ℂ ![x,mode b k (partner u)] :=
  _root_.C19Bell.CornerPair.full_sector

-- problem_live_record
example :
    ∀ (h : ℝ) (u v : UniformCell2) (w : CubicalCell8),
      let f := SharedCorner.flow h u v
      FreelyEvolves h f ∧
      raiseBits ((f 2).psi (Optics.tip 0)) (raiseBits ((f 3).psi (Optics.tip 0)) w) 6 =
        128 * (h:ℂ)^6 * pair u v w 6 :=
  _root_.C19Bell.CornerPair.live_record

-- problem_classification
example :
    ∀ {h : ℝ} (_hh : 0 < h) (B : Test) (b : Bool) (k : LatticeMomentum),
      diagonal B b k ↔
        ∃! c : ℂ, ∀ u v, amp B b k u v = c * record h u v :=
  _root_.C19Bell.DirectExclusion.classification

-- problem_comparison
example :
    ∀ {h : ℝ} (_hh : 0 < h) (bg : Data) (load : CubicalCell8 → Data)
      (read : History → ℂ) (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (_hu : u ≠ 0),
      let v := partner u
      let L := fun w => load (mode b k w)
      let R := fun a c => read (launch h bg (L a) (L c))
      LinearIndependent ℂ ![mode b k u,mode b k v] ∧
      record h u u = 0 ∧ record h u v ≠ 0 ∧
      Creation.electron b k (C19Pauli.Receiver.transverse (SharedCorner.changeP h u u)) ≠ 0 ∧
      (‖record h u v‖ ≤ ‖R u v - record h u v‖ ∨
        ‖record h u v‖ ≤ ‖R v u - record h v u‖) ∧
      ¬ (R u v = record h u v ∧ R v u = record h v u) :=
  _root_.C19Bell.DirectExclusion.comparison

-- problem_no_exclusion
example :
    ∀ (copy : Bool) (k : LatticeMomentum),
      ¬ ∃ choose : UniformCell2 → Weights, ∀ v : UniformCell2, v ≠ 0 →
        raiseBits (choose v) (electron copy k v) = 0 ∧
        raiseBits (choose v) (electron copy k (SpinTest.partner v)) ≠ 0 :=
  _root_.C19Bell.Creation.no_exclusion

-- problem_no_sum_decision
example :
    ∀ (h : ℝ) (prep : CubicalCell8 → Data) (b : Bool)
      (k : LatticeMomentum) {u : UniformCell2} (_hu : u ≠ 0),
      let start := fun x y => prep (mode b k x + mode b k y)
      let f := fun x y => run h (start x y).1 (start x y).2
      ¬ ∃ accept : History → Prop, ∀ x y : UniformCell2,
        Angles.size x = Angles.size u → Angles.size y = Angles.size u →
        (accept (f x y) ↔ pair x y ≠ 0) :=
  _root_.C19Bell.CornerPair.no_sum_decision

end SubmittedStatements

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
    (``Bits.address, [``Bits.relations]),
    (``SpinTest.determinant, [``SpinTest.partner_determinant, ``Exchange.repeated]),
    (``SharedCorner.relay, [``SharedCorner.first_area, ``Whole.atD_ne_second, ``vacant_axial]),
    (``SharedCorner.flow, [``C19Born.Optics.quarter, ``C19Born.run]),
    (``SharedCorner.record_partner_ne_zero, [``SpinTest.partner_determinant, ``SharedCorner.recorded]),
    (``SharedCorner.record_self, [``SharedCorner.recorded, ``Exchange.repeated]),
    (``SharedCorner.record_swap, [``SharedCorner.recorded]),
    (``Creation.exchange, [``Bits.relations, ``Creation.raiseBits]),
    (``Creation.twice, [``Creation.exchange]),
    (``CornerPair.exchange, [``Creation.exchange]),
    (``CornerPair.components, [``Creation.raiseBits, ``LeanEinstein.V37Substrate.wedge]),
    (``CornerPair.area, [``CornerPair.components]),
    (``CornerPair.native_area, [``CornerPair.area, ``Count.W]),
    (``CornerPair.native_memory, [``CornerPair.area, ``Arrival.memory]),
    (``CornerPair.native, [``CornerPair.native_area, ``CornerPair.native_memory]),
    (``CornerPair.bonds, [``CornerPair.native_area, ``C19Born.areaLap]),
    (``CornerPair.amplitude, [``CornerPair.components, ``C19Pauli.Action.lift2]),
    (``CornerPair.spin_test, [``Creation.twice, ``CornerPair.exchange, ``SpinTest.partner_determinant]),
    (``CornerPair.zero_iff, [``CornerPair.amplitude]),
    (``CornerPair.dirac_iff, [``CornerPair.zero_iff, ``SpinDimension.mode_injective, ``Whole.nonzero]),
    (``CornerPair.live_record, [``CornerPair.native_memory, ``SharedCorner.live, ``SharedCorner.recorded]),
    (``CornerPair.verdict, [``CornerPair.spin_test, ``CornerPair.zero_iff,
      ``SpinDimension.opposite, ``Creation.no_exclusion]),
    (``DirectExclusion.loop_sign, [``LeanDirac.cubical_gamma_anticommute,
      ``LeanDirac.cubical_gamma_square]),
    (``DirectExclusion.joint_loop, [``DirectExclusion.loop_sign]),
    (``DirectExclusion.one_word, [``DirectExclusion.joint_loop, ``Exchange.self_neg_zero]),
    (``DirectExclusion.exchange_sign, [``SpinDimension.mode, ``Exchange.self_neg_zero]),
    (``DirectExclusion.classification, [``AlternatingMap.eq_smul_basis_det,
      ``SharedCorner.recorded, ``SharedCorner.record_self]),
    (``DirectExclusion.opposite_iff, [``DirectExclusion.classification,
      ``SharedCorner.record_partner_ne_zero]),
    (``NativePair.labels, [``NativePair.launch_comm, ``C19Born.next_step]),
    (``NativePair.mixed, [``NativePair.response_comm]),
    (``DirectExclusion.native_zero, [``NativePair.launch_comm, ``NativePair.response_comm,
      ``DirectExclusion.exchange_sign]),
    (``DirectExclusion.order_error, [``NativePair.launch_comm]),
    (``DirectExclusion.comparison, [``DirectExclusion.order_error, ``SpinDimension.opposite,
      ``SharedCorner.record_partner_ne_zero, ``SharedCorner.arrives, ``SharedCorner.record_swap]),
    (``DirectExclusion.same_total, [``SpinDimension.mode, ``SpinTest.other_axis]),
    (``DirectExclusion.same_decision, [``DirectExclusion.same_total, ``C19Born.free]),
    (``SingletLaw.correlation_law, [``SharedCorner.recorded, ``SpinTest.other_axis,
      ``C19Born.Optics.overlap_angle, ``SingletLaw.partition]),
    (``SingletLaw.joint_readout, [``SharedCorner.substrate, ``SingletLaw.correlation_law]),
    (``SingletLaw.all_angles, [``C19Born.Angles.realize, ``C19Born.Angles.unique_axis,
      ``SharedCorner.live, ``SingletLaw.correlation_law]),
    (``SingletLaw.separated_gap, [``SingletLaw.table_witness, ``SingletLaw.correlation_law,
      ``SharedCorner.live, ``contrast_score, ``common_bound, ``Trial.separated, ``mismatch]),
    (``SharedMemory.recover_local, [``layers, ``step_local]),
    (``SharedMemory.recover_corner, [``SharedCorner.live, ``SharedCorner.recorded,
      ``SharedMemory.reverse_step, ``C19Born.unique_step, ``C19Born.next_step]),
    (``SharedMemory.angle_gap, [``memory_bound, ``Trial.separated, ``four_numbers,
      ``mismatch, ``contrast_score]),
    (``SharedMemory.after_corner, [``SharedMemory.recover_corner,
      ``SharedMemory.same_history, ``SharedMemory.angle_gap, ``C19Born.unique_run]),
    (``InternalChoice.global_dependence, [``SharedMemory.resume, ``C19Born.unique_run]),
    (``InternalChoice.four_choices, [``InternalChoice.three_traces, ``SharedCorner.controls,
      ``SharedMemory.reverse_step, ``Whole.translated, ``trace_eq, ``axis_bound, ``C19Born.gradient]),
    (``InternalChoice.distinction, [``InternalChoice.global_dependence,
      ``InternalChoice.four_choices, ``InternalChoice.same_marginals, ``InternalChoice.joint_rates,
      ``InternalChoice.independent_sample, ``InternalChoice.dependent_sample]),
    (``Repeated.exceptional_coverage, [``Repeated.run_poly, ``Repeated.forces,
      ``Repeated.flat_memory, ``Whole.translated, ``Polynomial.finite_setOfPred_isRoot,
      ``Repeated.locked, ``Repeated.missing]),
    (``Repeated.no_open_selection, [``Repeated.avoid, ``Repeated.countable_exceptions,
      ``Repeated.locked, ``C19Born.free, ``C19Born.gradient]),
    (``Repeated.required_spread, [``Repeated.split, ``Repeated.output_score, ``four_numbers]),
    (``Repeated.required_bias, [``Repeated.binary_identity, ``four_numbers]),
    (``Repeated.original_runs, [``Repeated.limit_bound, ``Repeated.bias_bound,
      ``Repeated.binary_identity, ``InternalChoice.four_choices, ``C19Born.gradient, ``above_two]),
    (``FullRecord.balanced, [``FullRecord.vanishes, ``FullRecord.left_trace,
      ``FullRecord.right_trace, ``trace_eq, ``InternalChoice.four_choices,
      ``C19Born.gradient, ``four_numbers]),
    (``FullRecord.long_run, [``FullRecord.local_bound, ``above_two]),
    (``FullRecord.prefix_local, [``trace_eq, ``step_local]),
    (``FullRecord.sampling_gap, [``FullRecord.pooled_bound, ``four_numbers,
      ``FullRecord.observed_replay]),
    (``FullRecord.exceptional_success, [``Repeated.exceptional_coverage, ``Repeated.run_poly]),
    (``SingletCoefficients.not_product, [``SingletCoefficients.singlet,
      ``SingletCoefficients.flip, ``CornerPair.exchange, ``CornerPair.live_record,
      ``CornerPair.native_memory, ``SharedCorner.recorded]),
    (``SingletCoefficients.axis_weights, [``SingletLaw.partition, ``SingletLaw.channels,
      ``SingletLaw.intensity_law, ``SharedCorner.recorded]),
    (``Opposite.twin, [``Opposite.reflected, ``C19Born.next]),
    (``Side.both, [``Side.recorded, ``Side.relay, ``Opposite.twin,
      ``SharedCorner.recorded, ``Arrival.locked]),
    (``Side.substrate, [``Side.relay, ``C19Born.gradC, ``SharedCorner.live]),
    (``Outgoing.physical_dials, [``InternalChoice.signal_bit, ``trace_eq, ``Whole.translated]),
    (``Outgoing.separated, [``Outgoing.overlap_bound, ``Outgoing.physical_dials,
      ``trial_bound, ``Trial.separated]),
    (``Outgoing.joint_test, [``Outgoing.three_records, ``Side.both, ``SharedMemory.reverse_run,
      ``Outgoing.physical_dials, ``memory_bound, ``Trial.separated, ``axis_bound,
      ``step_local, ``C19Born.gradient, ``four_numbers]),
    (``Front.leading, [``Front.advance_edge, ``Front.off_ray, ``Front.untouched,
      ``C19Born.gradP, ``C19Born.gradC, ``C19Born.gradient]),
    (``Front.lab_leading, [``Front.leading, ``InternalChoice.delayed, ``Outgoing.local_live,
      ``layers, ``step_local]),
    (``Readback.earlier, [``trace_eq, ``axis_bound]),
    (``Readback.distinguish, [``Readback.received, ``SingletCoefficients.flip,
      ``SharedCorner.record_partner_ne_zero]),
    (``Readback.timing, [``axis_bound]),
    (``Readback.local_test, [``Readback.recover, ``Readback.received, ``Front.lab_leading,
      ``SharedCorner.substrate, ``Outgoing.three_records, ``Outgoing.joint_test,
      ``Outgoing.physical_dials, ``Trial.separated, ``four_numbers]),
    (``Point.three_signs, [``Point.identifies, ``Point.collisions, ``Point.first,
      ``Point.station_pos, ``Repeated.run_poly, ``SharedCorner.record_partner_ne_zero]),
    (``Point.no_early, [``Readback.earlier, ``axis_bound]),
    (``Point.dial_only, [``Outgoing.physical_dials]),
    (``Point.Turn.station_alternatives, [``Point.Turn.tie, ``Point.Turn.strength,
      ``Point.Turn.continuous_history, ``Point.Turn.run_path, ``C19Born.gradC, ``C19Born.gradP]),
    (``Point.simultaneous, [``Point.three_signs, ``Point.both_live, ``Point.both_off,
      ``Point.first, ``Whole.translated, ``Repeated.run_poly]),
    (``Crossing.complete_inputs, [``Crossing.launch_phase, ``Crossing.centered,
      ``SpinDimension.complete, ``SpinDimension.characterize, ``Whole.nonzero]),
    (``Crossing.response, [``LeanDirac.c19_transport_symbol_nonnegative]),
    (``Crossing.no_ordered_area, [``Crossing.common, ``Crossing.update,
      ``Crossing.matter, ``Crossing.substrate, ``Crossing.even_symbol,
      ``LeanDirac.c19_complex_difference_is_transport_symbol, ``C19Born.next_step]),
    (``Crossing.across_sites, [``Crossing.common, ``Crossing.update]),
    (``Crossing.not_two_local_words, [``Crossing.one_each, ``Crossing.two_required,
      ``SpinDimension.mode_injective]),
    (``PacketPair.action_plane, [``Arrival.invariant, ``Arrival.plane]),
    (``PacketPair.two_profiles, [``PacketPair.synthesize, ``PacketPair.together,
      ``PacketPair.release, ``C19Pauli.charge_pos]),
    (``PacketPair.complete, [``C19Pauli.native_power, ``SpinDimension.characterize]),
    (``PacketPair.separated, [``PacketPair.complete, ``PacketPair.release,
      ``SharedMemory.same_history, ``SharedMemory.angle_gap]),
    (``OneWord.entries, [``Bits.relations, ``LeanDirac.cubicalBoundaryAxis]),
    (``OneWord.sector_pair, [``CornerPair.full_sector, ``OneWord.nonproduct]),
    (``OneWord.equal_energy_control, [``Crossing.no_ordered_area, ``CornerPair.native_memory]),
    (``OneWord.one_history, [``Unequal.inputs, ``Unequal.live, ``Unequal.nonzero,
      ``Unequal.record, ``Unequal.kick, ``Crossing.spectral, ``C19Born.next_step,
      ``CornerPair.native_memory, ``OneWord.normalized, ``OneWord.full, ``OneWord.nonproduct]),
    (``OneWord.control, [``Unequal.no_extra_area, ``Unequal.extra, ``OneWord.entries]),
    (``Origin.trace, [``OneWord.entries, ``OneWord.value, ``Bits.relations]),
    (``Origin.balance, [``C19Born.next_step, ``C19Born.gradP, ``C19Born.areaLap]),
    (``Origin.spatial, [``Arrival.invariant, ``Arrival.plane, ``Unequal.live]),
    (``Origin.switch_on, [``Origin.balance, ``Origin.change_iff, ``OneWord.value]),
    (``Origin.equal_size, [``Origin.prepared, ``Unequal.record]),
    (``Origin.interaction_only, [``Unequal.extra, ``Unequal.kick]),
    (``Origin.verdict, [``Origin.before, ``Origin.initial_nonzero, ``Origin.prepared,
      ``Origin.common_shape, ``OneWord.control, ``Unequal.record]),
    (``CommonTurn.both, [``LeanDirac.cubical_continuous_turn_intertwines_minus,
      ``LeanDirac.cubical_continuous_turn_intertwines_plus]),
    (``CommonTurn.invariant_iff, [``CommonTurn.half, ``CommonTurn.quarters,
      ``CommonTurn.stays, ``LeanDirac.standardCubicalContinuousTurn,
      ``LeanDirac.native_cubical_spin_scale_eq_half]),
    (``CommonTurn.from_geometry, [``CommonTurn.sum_turns, ``Origin.trace]),
    (``CommonTurn.on_word, [``CommonTurn.classify, ``CommonTurn.line_fixed, ``Origin.trace]),
    (``CommonTurn.unique_project, [``CommonTurn.projects, ``CommonTurn.sum_turns,
      ``CommonTurn.classify, ``CommonTurn.line_fixed]),
    (``CommonTurn.selection, [``Origin.verdict, ``CommonTurn.invariant_iff,
      ``CommonTurn.from_geometry, ``Unequal.live]),
    (``CommonTurn.native_word, [``CommonTurn.existing, ``CommonTurn.only_shape,
      ``CommonTurn.whole_word, ``CornerPair.amplitude, ``Arrival.invariant,
      ``Origin.verdict, ``OneWord.entries]),
    (``FixedPair.weights, [``FixedPair.contraction, ``FixedPair.normalized,
      ``OneWord.normalized, ``SingletLaw.complement, ``C19Born.Optics.overlap_angle]),
    (``FixedPair.ceiling, [``FixedPair.axes, ``FixedPair.law, ``C19Born.Angles.axis_unit_of_input]),
    (``FixedPair.optimal, [``FixedPair.correlation, ``SingletLaw.realize_axis,
      ``input_unit, ``analyzer_unit, ``contrast_score]),
    (``FixedPair.gap, [``memory_bound, ``Trial.separated, ``four_numbers, ``mismatch]),
    (``FixedPair.bell, [``OneWord.one_history, ``Unequal.inputs, ``CommonTurn.native_word,
      ``CommonTurn.whole_word, ``OneWord.nonproduct, ``FixedPair.weights,
      ``FixedPair.ceiling, ``FixedPair.optimal, ``FixedPair.gap,
      ``C19Born.gradient, ``LeanEinstein.v37_site_slope, ``step_local]),
    (``FixedPair.example_family, [``FixedPair.bell, ``OneWord.example_pair]),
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
    if root == ``FixedPair.bell then
      for banned in [``optical_score, ``contrast, ``SingletLaw.table_witness,
          ``SingletLaw.correlation_law, ``SharedCorner.flow] do
        if seen.contains banned then throwError "Fixed-word result reused {banned}"
    logInfo m!"Checked {deps.length} dependencies of {root}"

#print axioms C19Bell.binary_native_CHSHTuple
#print axioms C19Bell.binary_trial_mathlib_bound
#print axioms C19Bell.binary_ensemble_mathlib_bound

#print axioms C19Bell.FixedPair.native_joint_CHSHTuple
#print axioms C19Bell.FixedPair.native_expectation_corr
#print axioms C19Bell.FixedPair.native_joint_mathlib_operator_bound
#print axioms C19Bell.FixedPair.native_joint_mathlib_score_bound

run_cmd do
  let env ← getEnv
  let checks := [
    (``binary_ensemble_mathlib_bound,
      [``CHSH_inequality_of_comm, ``Trial.separated]),
    (``FixedPair.native_joint_mathlib_score_bound,
      [``tsirelson_inequality, ``FixedPair.normalized, ``FixedPair.correlation])]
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
      unless seen.contains dep do throwError "{root} missing exact external dependency {dep}"
    logInfo m!"Checked exact independent target dependencies of {root}"

#print axioms C19Bell.TauCetiExclusion.native_pair_iff_full_wedge_nonzero
#print axioms C19Bell.TauCetiExclusion.fullGram_eq_det
#print axioms C19Bell.TauCetiExclusion.native_pair_zero_iff_fullGram_zero
#print axioms C19Bell.TauCetiExclusion.native_record_iff_full_wedge_nonzero
#print axioms C19Bell.TauCetiExclusion.explicit_rest_gram_witness

run_cmd do
  let env ← getEnv
  let checks := [
    (``C19Bell.TauCetiExclusion.native_pair_iff_full_wedge_nonzero,
      [``exteriorPower.ιMulti_ne_zero_iff, ``C19Bell.CornerPair.dirac_iff]),
    (``C19Bell.TauCetiExclusion.fullGram_eq_det,
      [``LinearMap.sesqExteriorPower_ιMulti_ιMulti]),
    (``C19Bell.TauCetiExclusion.native_pair_zero_iff_fullGram_zero,
      [``exteriorPower.sesqExteriorPower_innerₛₗ_self_eq_zero_iff]),
    (``C19Bell.TauCetiExclusion.explicit_rest_gram_witness,
      [``C19Bell.SharedCorner.recorded, ``C19Bell.SharedCorner.live,
        ``exteriorPower.sesqExteriorPower_innerₛₗ_self_pos])]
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
      unless seen.contains dep do throwError "{root} missing exact external/native dependency {dep}"
    logInfo m!"Checked exact independent exclusion dependencies of {root}"


/- Regression checks: the direct imported Pauli/Kronecker operators retain the
original component-by-component definitions for every native direction. -/
section
open C19Bell.FixedPair C19Born.Angles C19Pauli
open scoped Matrix Kronecker ComplexConjugate

example (a : Direction) (i j : Fin 2) : analyzerMatrix a i j =
    (if i = 0 then
      if j = 0 then (a.z : ℂ) else (a.x : ℂ) - Complex.I * a.y
    else if j = 0 then (a.x : ℂ) + Complex.I * a.y else -(a.z : ℂ)) := by
  fin_cases i <;> fin_cases j <;> simp [analyzerMatrix, TauCeti.pauli_apply]
  all_goals ring

example (a : Direction) (i j : JointIndex) : leftMatrix a i j =
    (if i.2 = j.2 then analyzerMatrix a i.1 j.1 else 0) := by
  change analyzerMatrix a i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2 = _
  rw [Matrix.one_apply]
  split_ifs <;> simp

example (a : Direction) (i j : JointIndex) : rightMatrix a i j =
    (if i.1 = j.1 then analyzerMatrix a i.2 j.2 else 0) := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * analyzerMatrix a i.2 j.2 = _
  rw [Matrix.one_apply]
  split_ifs <;> simp

example (a b : Direction) (i j : JointIndex) : tensorMatrix a b i j =
    analyzerMatrix a i.1 j.1 * analyzerMatrix b i.2 j.2 := by
  rfl

end

run_cmd do
  let env ← getEnv
  let root := ``C19Bell.FixedPair.native_joint_CHSHTuple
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
  for dep in [``TauCeti.isHermitian_pauli, ``TauCeti.pauli_mul_self,
    ``Matrix.mul_kronecker_mul, ``Matrix.conjTranspose_kronecker] do
    unless seen.contains dep do throwError "{root} missing exact Pauli/tensor dependency {dep}"
  logInfo "Checked exact independent Pauli and tensor dependencies of the native CHSH tuple"
