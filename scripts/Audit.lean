import Collatz.polymaps.OddConjugacy
import Collatz.polymaps.RunEntry
import Collatz.polymaps.UniformParity
import Collatz.polymaps.PeriodicLift
import Collatz.TurnReuse
import Collatz.TurnDeadline
import Collatz.DropGrowth
import Collatz.WideVisits
import Collatz.RangeTenth
import Collatz.PrimitiveProbes
import Collatz.PrimeAssignment
import Collatz.TurnHits
import Collatz.SmallHits
import Collatz.ForcedOverlap
import Collatz.SharpCylinder
import Collatz.DiagonalProduct
import Collatz.CylinderIncidence
import Collatz.polymaps.TwoPrimeTarget
import Collatz.polymaps.ParityStrips
import Collatz.polymaps.ModFour
import Collatz.polymaps.CeilingTransfer
import Collatz.polymaps.RationalSurvival
import Collatz.polymaps.SurvivalPaths
import Collatz.polymaps.SurvivalCount
import Collatz.polymaps.TransferTail
import Collatz.polymaps.TransferClock
import Collatz.polymaps.SidonCollision
import Collatz.polymaps.SignedGap
import Collatz.polymaps.RatioBound
import Collatz.polymaps.RegisterTime
import Collatz.polymaps.SupportCost
import Collatz.polymaps.GuardedReturns
import Collatz.polymaps.PackedReturn
import Collatz.polymaps.ChainReach
import Collatz.polymaps.ThreeBits
import Collatz.polymaps.OddFactor
import Collatz.polymaps.Rank
import Collatz.Exclusive
import Collatz.WaveSupport
import Collatz.Waves
import Collatz.Moving
import Collatz.Dwell
import Collatz.Crossings
import Collatz.Tracking
import Collatz.Prediction
import Collatz.Frequency
import Collatz.Excursion
import Collatz.Ratio
import Collatz.Branch
import obstructions.observations.Spacing
import obstructions.observations.Shadow
import obstructions.observations.Ceiling
import obstructions.observations.Record
import obstructions.observations.OddWindows
import obstructions.observations.Magnification
import obstructions.observations.Observation
import Collatz.Band
import obstructions.digits.PrefixFlow
import obstructions.digits.DigitGrid
import Collatz.Range
import Collatz.FactorCycle
import Collatz.Factors
import Collatz.Centered
import obstructions.ternary.Approach
import obstructions.ternary.Spacing
import obstructions.ternary.Excess
import obstructions.ternary.Ternary
import obstructions.ternary.Competitors
import obstructions.ternary.MaximalMirror
import obstructions.ternary.Maximal
import Collatz.NearBudget
import Collatz.Scale
import Collatz.Combined
import Collatz.Census
import Collatz.Fiber
import Collatz.Slots
import Collatz.Exclusion
import Collatz.Invariants
import Collatz.Pump
import Collatz.Imitate
import Collatz.PairSums
import Collatz.Normalized
import Collatz.Family
import obstructions.overlap.JointCycles
import obstructions.overlap.Grouping
import obstructions.rotations.Rotations
import obstructions.sparse.Diophantine
import obstructions.neighbors.MeetingRate
import obstructions.neighbors.Meeting
import obstructions.sign.NearReturn
import obstructions.sign.Correction
import obstructions.sign.Reflection
import obstructions.certificate.Fence
import obstructions.certificate.MirrorTail
import obstructions.certificate.Certificate
import obstructions.transport.TiltBlocks
import obstructions.transport.Tilt
import obstructions.transport.ThreeWindows
import obstructions.transport.Persistence
import obstructions.transport.Fresh
import obstructions.transport.Energy
import obstructions.density.Distinct
import obstructions.density.TopDelay
import obstructions.density.TopBit
import obstructions.density.Balanced
import obstructions.density.Delay
import obstructions.density.Compression
import obstructions.neighbors.SquareRoot
import obstructions.density.LogGap
import obstructions.least.Cut
import obstructions.neighbors.Translate
import Collatz.Mirror
import Collatz.polymaps.Polymaps
import Collatz.polymaps.Decide
import Collatz.polymaps.Universal
import Collatz.polymaps.Linear
import Collatz.polymaps.OnePrime
#print axioms Collatz.no_short_cycles
#print axioms Mirror.mirror_conjecture_false
#print axioms Collatz.obstruction
#print axioms Collatz.Progressions.uniform_time
#print axioms Collatz.Progressions.one_progression
#print axioms Collatz.Forest.table
#print axioms Collatz.Forest.progression_count
#print axioms Collatz.Forest.bad_in_progression
#print axioms Collatz.Forest.tests_iff
#print axioms Collatz.Windows.local_count
#print axioms Collatz.Routes.fixed_slope
#print axioms Collatz.Routes.shell
#print axioms Collatz.Routes.two_basins
#print axioms Collatz.Routes.coalescence
#print axioms Collatz.Boundaries.many_changes
#print axioms Collatz.Boundaries.frequent_islands
#print axioms Collatz.Boundaries.neighbors_iff
#print axioms Collatz.Horizon.horizon
#print axioms Collatz.Horizon.cutoff
#print axioms Collatz.Return.balance_time
#print axioms Collatz.Return.return_bound
#print axioms Collatz.Return.offset_example
#print axioms Collatz.Translate.parallel
#print axioms Collatz.Translate.merge
#print axioms Collatz.Translate.block
#print axioms Collatz.Translate.block_count
#print axioms Collatz.Translate.bad_blocks
#print axioms Collatz.Translate.bounded_gaps_iff
#print axioms Collatz.Gaps.no_early_pair
#print axioms Collatz.Gaps.two_extra_iff
#print axioms Collatz.Gaps.three_extra
#print axioms Collatz.Gaps.First.residue
#print axioms Collatz.Gaps.quarter_iff
#print axioms Collatz.Gaps.no_uniform_quarter
#print axioms Collatz.Gaps.First.quadruple
#print axioms Collatz.Exit.least_exists
#print axioms Collatz.Exit.Least.single
#print axioms Collatz.Exit.Least.exit
#print axioms Collatz.Ladders.families
#print axioms Collatz.Ladders.consecutive
#print axioms Collatz.Cut.barrier
#print axioms Collatz.Cut.across
#print axioms Collatz.Cut.frequent
#print axioms Collatz.LogGap.minority
#print axioms Collatz.LogGap.same_outcome
#print axioms Collatz.LogGap.log_iff
#print axioms Collatz.SquareRoot.square_score
#print axioms Collatz.SquareRoot.deadline
#print axioms Collatz.Compression.err_sum
#print axioms Collatz.Compression.sparse
#print axioms Collatz.Compression.forced
#print axioms Collatz.Compression.packet_iff
#print axioms Collatz.Delay.delayed
#print axioms Collatz.Balanced.moment
#print axioms Collatz.Balanced.forced
#print axioms Collatz.Balanced.excludes_linear
#print axioms Collatz.Balanced.balanced_iff
#print axioms Collatz.TopBit.independent
#print axioms Collatz.TopBit.pressure
#print axioms Collatz.TopBit.forced
#print axioms Collatz.TopBit.top_iff
#print axioms Collatz.TopDelay.count
#print axioms Collatz.TopDelay.few
#print axioms Collatz.TopDelay.deadline
#print axioms Collatz.Distinct.four
#print axioms Collatz.Distinct.row
#print axioms Collatz.Distinct.distinct
#print axioms Collatz.Distinct.distinct_iff
#print axioms Collatz.Energy.propagation
#print axioms Collatz.Energy.detection
#print axioms Collatz.Energy.of_control
#print axioms Collatz.Energy.fresh_both
#print axioms Collatz.Energy.beyond
#print axioms Collatz.Energy.of_outside
#print axioms Collatz.Persistence.level
#print axioms Collatz.Persistence.of_test
#print axioms Collatz.ThreeWindows.witness
#print axioms Collatz.ThreeWindows.forced
#print axioms Collatz.ThreeWindows.three_iff
#print axioms Collatz.Tilt.column
#print axioms Collatz.Tilt.average
#print axioms Collatz.Tilt.of_transfer
#print axioms Collatz.Tilt.exceptional
#print axioms Collatz.Tilt.transfer_iff
#print axioms Collatz.Forest.bounded_root
#print axioms Collatz.Distribution.mirror_rejects
#print axioms Collatz.Distribution.double
#print axioms Collatz.Distribution.fast_of_count
#print axioms Collatz.Distribution.amplify
#print axioms Collatz.Distribution.logarithmic
#print axioms Collatz.Distribution.finish
#print axioms Mirror.Tail.table
#print axioms Mirror.Tail.lower
#print axioms Mirror.Tail.eventually_fails
#print axioms Collatz.Fence.excess
#print axioms Collatz.Reflection.reflect
#print axioms Collatz.Reflection.example_boundary
#print axioms Collatz.Correction.edge
#print axioms Collatz.Correction.survives
#print axioms Collatz.NearReturn.near
#print axioms Collatz.NearReturn.near_up
#print axioms Collatz.NearReturn.any_pattern
#print axioms Collatz.Coupling.rate
#print axioms Collatz.Coupling.translates
#print axioms Collatz.Coupling.sharp
#print axioms Collatz.Diophantine.first_two
#print axioms Collatz.Diophantine.second_rise
#print axioms Collatz.Diophantine.limit
#print axioms Collatz.Diophantine.mirror_breaks
#print axioms Collatz.Diophantine.sharp
#print axioms Collatz.Diophantine.five_limit
#print axioms Collatz.Diophantine.match_iff
#print axioms Collatz.Diophantine.transfer
#print axioms Collatz.Diophantine.same_length
#print axioms Collatz.Diophantine.two_cycles
#print axioms Collatz.Diophantine.short
#print axioms Collatz.Diophantine.rare
#print axioms Collatz.Diophantine.shadow_bound
#print axioms Collatz.Diophantine.both
#print axioms Collatz.Sparse.sparse
#print axioms Collatz.Sparse.beyond
#print axioms Collatz.Sparse.shadowing
#print axioms Collatz.Sparse.rises
#print axioms Collatz.Sparse.five
#print axioms Collatz.Sparse.sharp
#print axioms Collatz.Sparse.cycles
#print axioms Collatz.Sparse.late
#print axioms Collatz.Sparse.late_turns
#print axioms Collatz.Sparse.mirror_late_fails
#print axioms Collatz.Grouping.stripped
#print axioms Collatz.Grouping.obstruction
#print axioms Collatz.Grouping.radical
#print axioms Collatz.Diophantine.ABC.zero_case
#print axioms Collatz.Plane.resonance
#print axioms Collatz.Joint.union_bound
#print axioms Collatz.Joint.cover
#print axioms Collatz.Joint.cuts_length
#print axioms Collatz.Joint.shared
#print axioms Collatz.Joint.late_shared
#print axioms Collatz.Joint.dichotomy
#print axioms Collatz.Joint.approximate
#print axioms Collatz.Joint.all_cuts
#print axioms Collatz.Joint.plus_repeat
#print axioms Collatz.Joint.minus_repeat
#print axioms Collatz.Joint.equal_blocks

#print axioms Collatz.Family.realize
#print axioms Collatz.Family.periodic
#print axioms Collatz.Family.affine_trace
#print axioms Collatz.Family.normalized
#print axioms Collatz.Family.denominator
#print axioms Collatz.Family.examples
#print axioms Collatz.PairSums.one_assignment
#print axioms Collatz.PairSums.correction_pairs
#print axioms Collatz.PairSums.block
#print axioms Collatz.Pump.pump
#print axioms Collatz.Pump.increment
#print axioms Collatz.Pump.certificate
#print axioms Collatz.Pump.minimum
#print axioms Collatz.Pump.two_insertions
#print axioms Collatz.Pump.correction_append
#print axioms Collatz.Pump.rotate
#print axioms Collatz.PairSums.word_correction
#print axioms Collatz.PairSums.word_count
#print axioms Collatz.PairSums.coefficients
#print axioms Collatz.Invariants.gcd_run
#print axioms Collatz.Invariants.class_run
#print axioms Collatz.Slots.correction_fill
#print axioms Collatz.Slots.slots_chain
#print axioms Collatz.Slots.correction_fill_inj
#print axioms Collatz.Slots.slots_cls_getD
#print axioms Collatz.Slots.fill_cls_inj
#print axioms Collatz.Slots.len_cls
#print axioms Collatz.Invariants.unit_denominator
#print axioms Collatz.Exclusion.divides
#print axioms Collatz.Exclusion.swap
#print axioms Collatz.Exclusion.ordinary_swap
#print axioms Collatz.Family.high_cycle
#print axioms Collatz.Combined.setup
#print axioms Collatz.Combined.window
#print axioms Collatz.Combined.combined
#print axioms Collatz.Combined.uniform
#print axioms Collatz.Combined.frame
#print axioms Collatz.Combined.frame_gen
#print axioms Collatz.Combined.census
#print axioms Collatz.Imitate.run_mod
#print axioms Collatz.Imitate.parity_mod
#print axioms Collatz.Imitate.imitate
#print axioms Collatz.Exclusion.prefix_equiv
#print axioms Collatz.Fiber.correction_inj
#print axioms Collatz.Fiber.realize_reduced
#print axioms Collatz.Capacity.visit
#print axioms Collatz.Capacity.capacity
#print axioms Collatz.Capacity.budget
#print axioms Collatz.Capacity.small_translation
#print axioms Collatz.Capacity.abc_translation
#print axioms Collatz.Capacity.relative_gap
#print axioms Collatz.Capacity.demand
#print axioms Collatz.NearBudget.hit
#print axioms Collatz.NearBudget.joint
#print axioms Collatz.NearBudget.depth_cap
#print axioms Collatz.NearBudget.escape
#print axioms Collatz.Maximal.no_cross
#print axioms Collatz.Maximal.lift
#print axioms Collatz.Maximal.necessary
#print axioms Collatz.Maximal.cost
#print axioms Collatz.Maximal.maximal_prefix
#print axioms Collatz.Maximal.violated
#print axioms Collatz.Maximal.factory_example
#print axioms Collatz.Maximal.minimal47
#print axioms Collatz.Maximal.separator
#print axioms Collatz.Maximal.mirror_passes
#print axioms Collatz.Maximal.long_survivors
#print axioms Collatz.Maximal.mirror_allowance
#print axioms Collatz.Maximal.deadline
#print axioms Collatz.Maximal.longer
#print axioms Collatz.Maximal.one_more
#print axioms Collatz.Maximal.immune
#print axioms Collatz.Maximal.pairs5
#print axioms Collatz.Maximal.shift5
#print axioms Collatz.Maximal.strip_extra
#print axioms Collatz.Maximal.protected_start
#print axioms Collatz.Maximal.arbitrary_budget
#print axioms Collatz.Maximal.peel
#print axioms Collatz.Maximal.small_seed
#print axioms Collatz.Maximal.seed_from_meeting
#print axioms Collatz.Maximal.late_seed
#print axioms Collatz.Maximal.gain
#print axioms Collatz.Maximal.bounded_seed
#print axioms Collatz.Maximal.escape_from_shortcuts
#print axioms Collatz.Maximal.shortcut_refutes
#print axioms Collatz.Maximal.halves16
#print axioms Collatz.Maximal.halving_time
#print axioms Collatz.Maximal.extra23
#print axioms Collatz.Maximal.first_factors
#print axioms Collatz.Maximal.trim5
#print axioms Collatz.Maximal.shift5_partner
#print axioms Collatz.Maximal.partner_seed
#print axioms Collatz.Maximal.partner_from_meeting
#print axioms Collatz.Maximal.complement_run
#print axioms Collatz.Maximal.complement_odds
#print axioms Collatz.Maximal.revisit
#print axioms Collatz.Maximal.affine_error
#print axioms Collatz.Maximal.dyadic_gap
#print axioms Collatz.Maximal.tight_gap
#print axioms Collatz.Maximal.eventually_tight
#print axioms Collatz.Maximal.spaced
#print axioms Collatz.Maximal.support
#print axioms Collatz.Maximal.uniform_spacing
#print axioms Collatz.Maximal.window
#print axioms Collatz.Maximal.attain
#print axioms Collatz.Maximal.target
#print axioms Collatz.Maximal.approach
#print axioms Collatz.Maximal.syndetic
#print axioms Collatz.Maximal.missed
#print axioms Collatz.Centered.plus
#print axioms Collatz.Centered.minus
#print axioms Collatz.Centered.balance
#print axioms Collatz.Centered.doubles_of_bounded
#print axioms Collatz.Centered.bounded_of_doubles
#print axioms Collatz.Centered.equivalence
#print axioms Collatz.Centered.escape
#print axioms Collatz.Centered.controls
#print axioms Collatz.Factors.divides
#print axioms Collatz.Factors.around
#print axioms Collatz.Factors.initial
#print axioms Collatz.Factors.revisit
#print axioms Collatz.Factors.cycle
#print axioms Collatz.Factors.fast
#print axioms Collatz.Factors.rotated
#print axioms Collatz.Factors.deficit
#print axioms Collatz.Factors.min_power
#print axioms Collatz.Factors.long_cycle
#print axioms Collatz.Factors.floor_of_no_drop
#print axioms Collatz.Factors.short_of_gap
#print axioms Collatz.Factors.short_of_abc
#print axioms Collatz.Factors.collision
#print axioms Collatz.Factors.all_phases
#print axioms Collatz.Range.lap
#print axioms Collatz.Range.push
#print axioms Collatz.Range.boundary
#print axioms Collatz.Range.follow
#print axioms Collatz.Range.unit
#print axioms Collatz.Range.narrow
#print axioms Collatz.Range.wide
#print axioms Collatz.Range.cycle_range
#print axioms Collatz.Range.mirror_test
#print axioms Collatz.DigitGrid.quotient
#print axioms Collatz.DigitGrid.mirror_quotient
#print axioms Collatz.DigitGrid.binary
#print axioms Collatz.DigitGrid.ternary
#print axioms Collatz.DigitGrid.plus
#print axioms Collatz.DigitGrid.minus
#print axioms Collatz.DigitGrid.ledger
#print axioms Collatz.DigitGrid.mirror_ledger
#print axioms Collatz.DigitGrid.cycle
#print axioms Collatz.DigitGrid.mirror_cycle
#print axioms Collatz.DigitGrid.lower
#print axioms Collatz.PrefixFlow.ordinary
#print axioms Collatz.PrefixFlow.mirror
#print axioms Collatz.PrefixFlow.move
#print axioms Collatz.PrefixFlow.flow
#print axioms Collatz.PrefixFlow.cycle
#print axioms Collatz.PrefixFlow.hit
#print axioms Collatz.PrefixFlow.layers
#print axioms Collatz.PrefixFlow.cofinal
#print axioms Collatz.PrefixFlow.escape
#print axioms Collatz.Range.split_at
#print axioms Collatz.Range.squeeze
#print axioms Collatz.Range.band_power
#print axioms Collatz.Range.band_spacing
#print axioms Collatz.Range.surplus
#print axioms Collatz.Range.square
#print axioms Collatz.Observation.detects
#print axioms Collatz.Observation.residue
#print axioms Collatz.Observation.isolate
#print axioms Collatz.Observation.twins
#print axioms Collatz.Observation.common
#print axioms Collatz.Observation.shared
#print axioms Collatz.Observation.faithful
#print axioms Collatz.Observation.compare
#print axioms Collatz.Observation.exact_code
#print axioms Collatz.Observation.interval
#print axioms Collatz.Observation.shift_residue
#print axioms Collatz.Observation.same_clock
#print axioms Collatz.Observation.boundary_ne
#print axioms Collatz.Observation.add_center
#print axioms Collatz.Observation.band
#print axioms Collatz.Observation.limit_shift
#print axioms Collatz.Observation.construct
#print axioms Collatz.Observation.liftable_iff
#print axioms Collatz.Observation.envelope
#print axioms Collatz.Observation.large_lift
#print axioms Collatz.Observation.return_obstruction
#print axioms Collatz.Observation.eventually_liftable_iff
#print axioms Collatz.Observation.upper_power
#print axioms Collatz.Observation.local_bounds
#print axioms Collatz.Observation.controlled
#print axioms Collatz.Observation.concrete
#print axioms Collatz.Observation.counterexample
#print axioms Collatz.Observation.separation
#print axioms Collatz.Observation.odd_window_iff
#print axioms Collatz.Observation.clock_pair
#print axioms Collatz.Observation.over_iff
#print axioms Collatz.Observation.cycle_over
#print axioms Collatz.Observation.extract
#print axioms Collatz.Observation.cut
#print axioms Collatz.Observation.best
#print axioms Collatz.Observation.cycle_record
#print axioms Collatz.Observation.window_iff
#print axioms Collatz.Observation.detect
#print axioms Collatz.Observation.full_iff
#print axioms Collatz.Observation.Full.escape
#print axioms Collatz.Observation.Full.margin
#print axioms Collatz.Observation.Full.avoid
#print axioms Collatz.Observation.transfer
#print axioms Collatz.Observation.price
#print axioms Collatz.Observation.shadow_bound
#print axioms Collatz.Observation.dichotomy
#print axioms Collatz.Observation.Visits.doubles
#print axioms Collatz.Observation.control_cost
#print axioms Collatz.Observation.tail_tight
#print axioms Collatz.Observation.close_clocks
#print axioms Collatz.Observation.sparse_crossings
#print axioms Collatz.Observation.escape_spacing
#print axioms Collatz.Observation.uniform_spacing
#print axioms Collatz.Range.Strip.once
#print axioms Collatz.Range.Strip.decode
#print axioms Collatz.Range.Strip.inject
#print axioms Collatz.Range.Strip.period
#print axioms Collatz.Range.finite_gap
#print axioms Collatz.Range.Strip.long
#print axioms Collatz.Range.Strip.sparse
#print axioms Collatz.Range.Strip.impossible
#print axioms Collatz.Range.ratio
#print axioms Collatz.Range.floor_once
#print axioms Collatz.Range.floor_decode
#print axioms Collatz.Range.code_size
#print axioms Collatz.Range.population
#print axioms Collatz.Range.excursions
#print axioms Collatz.Range.fraction
#print axioms Collatz.Range.rational_gap
#print axioms Collatz.Range.finite_min
#print axioms Collatz.Range.finite_frequency
#print axioms Collatz.Range.long_frequency
#print axioms Collatz.Range.frequency
#print axioms Collatz.Range.Level.shift
#print axioms Collatz.Range.Level.once
#print axioms Collatz.Range.Level.decode_block
#print axioms Collatz.Range.Level.size
#print axioms Collatz.Range.Level.recover
#print axioms Collatz.Range.Track.order
#print axioms Collatz.Range.Track.bounds
#print axioms Collatz.Range.Track.parity
#print axioms Collatz.Range.separation
#print axioms Collatz.Range.short_stay
#print axioms Collatz.Range.sharp
#print axioms Collatz.Range.Level.balance
#print axioms Collatz.Range.Level.must_change
#print axioms Collatz.Range.Level.pace
#print axioms Collatz.Range.Level.travel
#print axioms Collatz.Range.Level.long_travel
#print axioms Collatz.Range.Level.cycle_travel
#print axioms Collatz.Range.residents
#print axioms Collatz.Range.charge
#print axioms Collatz.Range.dwell
#print axioms Collatz.Moving.affine
#print axioms Collatz.Moving.ordered
#print axioms Collatz.Moving.union_bound
#print axioms Collatz.Moving.sparse
#print axioms Collatz.Moving.log_window
#print axioms Collatz.Moving.escape

#print axioms Collatz.Waves.cofinal
#print axioms Collatz.Waves.first_pair
#print axioms Collatz.Waves.escape
#print axioms Collatz.Waves.wave_value
#print axioms Collatz.Waves.shared_gap
#print axioms Collatz.Waves.support_of_primes
#print axioms Collatz.Waves.wave_budget
#print axioms Collatz.Waves.gaps_bound
#print axioms Collatz.Waves.isolated_prime
#print axioms Collatz.Waves.fresh_prime

#print axioms Collatz.Polymaps.periodic_iff
#print axioms Collatz.Polymaps.dichotomy
#print axioms Collatz.Polymaps.tri_periodic
#print axioms Collatz.Polymaps.rn_periodic
#print axioms Collatz.Polymaps.rn_classification
#print axioms Collatz.Polymaps.tri_preimage
#print axioms Collatz.Polymaps.tri_classification
#print axioms Collatz.Polymaps.periodic_iff_chain
#print axioms Collatz.Polymaps.decide_correct
#print axioms Collatz.Polymaps.rn_decidable
#print axioms Collatz.Polymaps.halting_reduction
#print axioms Collatz.Polymaps.Universal.simulate
#print axioms Collatz.Polymaps.Universal.halts_iff_fixed
#print axioms Collatz.Polymaps.Universal.k_affine
#print axioms Collatz.Polymaps.Universal.transfer_fixed
#print axioms Collatz.Polymaps.Universal.per_iff
#print axioms Collatz.Polymaps.Universal.bounce_per
#print axioms Collatz.Polymaps.h7_preimage
#print axioms Collatz.Polymaps.lin7_classification
#print axioms Collatz.Polymaps.lin_generic
#print axioms Collatz.Polymaps.lin3_classification
#print axioms Collatz.Polymaps.lin5_classification
#print axioms Collatz.Polymaps.decidePre_correct
#print axioms Collatz.Polymaps.special_bound
#print axioms Collatz.Polymaps.lin_uniform
#print axioms Collatz.Polymaps.sq_classification
#print axioms Collatz.Polymaps.pow_classification
#print axioms Collatz.Polymaps.not_powPre_one
#print axioms Collatz.Polymaps.powPre_two
#print axioms Collatz.Polymaps.OnePrime.search_correct
#print axioms Collatz.Polymaps.OnePrime.cert_complete
#print axioms Collatz.Polymaps.OnePrime.decidable_mulMap
#print axioms Collatz.Polymaps.OnePrime.reach_correct
#print axioms Collatz.Polymaps.OnePrime.decidable_mulMap_reach
#print axioms Collatz.Diophantine.powers_supported
#print axioms Collatz.Moving.exclusive_pair
#print axioms Collatz.Moving.odd_exception
#print axioms Collatz.Moving.shifted_exception
#print axioms Collatz.Moving.exclusive_escape
#print axioms Collatz.Polymaps.Rank.periodic_correct
#print axioms Collatz.Polymaps.Rank.reach_correct
#print axioms Collatz.Polymaps.Rank.of_no_root
#print axioms Collatz.Polymaps.Rank.square_cert
#print axioms Collatz.Polymaps.OddFactor.certificate
#print axioms Collatz.Polymaps.OddFactor.by_factor
#print axioms Collatz.Polymaps.OddFactor.example_cert
#print axioms Collatz.Polymaps.OddFactor.decide_correct
#print axioms Collatz.Polymaps.OddFactor.lift_certificate
#print axioms Collatz.Polymaps.OddFactor.by_level
#print axioms Collatz.Polymaps.OddFactor.drop_cert
#print axioms Collatz.Polymaps.ThreeBits.preimage
#print axioms Collatz.Polymaps.ThreeBits.classification
#print axioms Collatz.Polymaps.Rank.reach_of_prefix
#print axioms Collatz.Polymaps.ChainReach.correct
#print axioms Collatz.Polymaps.ChainReach.minus
#print axioms Collatz.Polymaps.ChainReach.plus
#print axioms Collatz.Polymaps.ChainReach.separation

#print axioms Collatz.Polymaps.TwoPrimeTarget.code_pos
#print axioms Collatz.Polymaps.TwoPrimeTarget.code_odd
#print axioms Collatz.Polymaps.TwoPrimeTarget.denominator_dvd
#print axioms Collatz.Polymaps.TwoPrimeTarget.transition_mul_div
#print axioms Collatz.Polymaps.TwoPrimeTarget.transition_halving
#print axioms Collatz.Polymaps.TwoPrimeTarget.dvd_of_same_residue
#print axioms Collatz.Polymaps.TwoPrimeTarget.code_mod_state
#print axioms Collatz.Polymaps.TwoPrimeTarget.state_eq_of_same_residue
#print axioms Collatz.Polymaps.ParityStrips.mod_eq_of_odd_of_dvd
#print axioms Collatz.Polymaps.ParityStrips.two_power_product_mod
#print axioms Collatz.Polymaps.ParityStrips.multiplier_eq
#print axioms Collatz.Polymaps.ParityStrips.odd_step_two_pow_dvd_iff
#print axioms Collatz.Polymaps.ModFour.outbound_leg
#print axioms Collatz.Polymaps.ModFour.turn_step
#print axioms Collatz.Polymaps.ModFour.return_leg
#print axioms Collatz.Polymaps.ModFour.stage_interior
#print axioms Collatz.Polymaps.ModFour.stage_sub_one
#print axioms Collatz.Polymaps.ModFour.stage_sub_three
#print axioms Collatz.Polymaps.ModFour.stage_add_one
#print axioms Collatz.Polymaps.ModFour.drain_orbit
#print axioms Collatz.Polymaps.ModFour.growth_orbit
#print axioms Collatz.Polymaps.ModFour.doubling_orbit
#print axioms Collatz.Polymaps.ModFour.code_mod_four
#print axioms Collatz.Polymaps.CeilingTransfer.twice_f
#print axioms Collatz.Polymaps.CeilingTransfer.f_growth
#print axioms Collatz.Polymaps.CeilingTransfer.odd_and_f_odd_iff
#print axioms Collatz.Polymaps.CeilingTransfer.odd_and_next_or_second_odd_iff
#print axioms Collatz.Polymaps.CeilingTransfer.exponent_identity
#print axioms Collatz.Polymaps.CeilingTransfer.turn_increment
#print axioms Collatz.Polymaps.CeilingTransfer.scaled_bound_invariant
#print axioms Collatz.Polymaps.CeilingTransfer.scaled_bound_below_half
#print axioms Collatz.Polymaps.RationalSurvival.code_even_axis
#print axioms Collatz.Polymaps.RationalSurvival.outbound_mul_div
#print axioms Collatz.Polymaps.RationalSurvival.turn_mul
#print axioms Collatz.Polymaps.RationalSurvival.inbound_mul_div
#print axioms Collatz.Polymaps.RationalSurvival.finish_div_three
#print axioms Collatz.Polymaps.RationalSurvival.outbound_leg
#print axioms Collatz.Polymaps.RationalSurvival.turn_exponent
#print axioms Collatz.Polymaps.RationalSurvival.inbound_leg
#print axioms Collatz.Polymaps.RationalSurvival.round_trip
#print axioms Collatz.Polymaps.RationalSurvival.round_trip_code
#print axioms Collatz.Polymaps.RationalSurvival.round_trip_growth
#print axioms Collatz.Polymaps.RationalSurvival.exact_scale_grows
#print axioms Collatz.Polymaps.RationalSurvival.return_coefficient_gt
#print axioms Collatz.Polymaps.RationalSurvival.packed_control
#print axioms Collatz.Polymaps.RationalSurvival.packed_advance
#print axioms Collatz.Polymaps.RationalSurvival.packed_height_lt
#print axioms Collatz.Polymaps.SurvivalCount.step_shift
#print axioms Collatz.Polymaps.SurvivalCount.lift_seed
#print axioms Collatz.Polymaps.SurvivalCount.count_lifts
#print axioms Collatz.Polymaps.SurvivalCount.sibling_injective
#print axioms Collatz.Polymaps.SurvivalPaths.step_gap
#print axioms Collatz.Polymaps.SurvivalPaths.word_gap_identity
#print axioms Collatz.Polymaps.SurvivalPaths.word_gap_dvd
#print axioms Collatz.Polymaps.SurvivalPaths.word_gap_lower_bound
#print axioms Collatz.Polymaps.SurvivalPaths.word_gap_dvd_with_final_residue
#print axioms Collatz.Polymaps.TransferClock.telescope
#print axioms Collatz.Polymaps.TransferTail.three_outgoing
#print axioms Collatz.Polymaps.TransferTail.five_outgoing
#print axioms Collatz.Polymaps.TransferTail.acyclic_outgoing
#print axioms Collatz.Polymaps.TransferTail.three_survival_counts
#print axioms Collatz.Polymaps.TransferTail.five_survival_counts
#print axioms Collatz.Polymaps.TransferTail.acyclic_survival_counts
#print axioms Collatz.Polymaps.TransferTail.three_clocks
#print axioms Collatz.Polymaps.TransferTail.five_clocks
#print axioms Collatz.Polymaps.TransferTail.acyclic_clocks
#print axioms Collatz.Polymaps.TransferTail.clock_fuel_exhausted
#print axioms Collatz.Polymaps.SignedGap.step_odd
#print axioms Collatz.Polymaps.SignedGap.step_ne_zero
#print axioms Collatz.Polymaps.SignedGap.step_bound
#print axioms Collatz.Polymaps.SignedGap.residual_odd
#print axioms Collatz.Polymaps.SignedGap.residual_ne_zero
#print axioms Collatz.Polymaps.SignedGap.gap_bound
#print axioms Collatz.Polymaps.SignedGap.gap_bound_uniform
#print axioms Collatz.Polymaps.SidonCollision.balanced_identity
#print axioms Collatz.Polymaps.SidonCollision.bound
#print axioms Collatz.Polymaps.SidonCollision.balanced_bound
#print axioms Collatz.Polymaps.SidonCollision.mixed_square
#print axioms Collatz.Polymaps.RatioGap.odd_factor
#print axioms Collatz.Polymaps.RatioGap.first_power_le_natAbs
#print axioms Collatz.Polymaps.RatioGap.signed_sum_ne_zero
#print axioms Collatz.Polymaps.RatioGap.gap_bound
#print axioms Collatz.Polymaps.RatioExpansion.first_cons
#print axioms Collatz.Polymaps.RatioExpansion.second_cons
#print axioms Collatz.Polymaps.RatioExpansion.errors
#print axioms Collatz.Polymaps.RatioExpansion.balanced
#print axioms Collatz.Polymaps.RegisterTime.link_bound
#print axioms Collatz.Polymaps.RegisterTime.trace_bound
#print axioms Collatz.Polymaps.RegisterTime.closed_lap_bound
#print axioms Collatz.Polymaps.RegisterTime.mismatch
#print axioms Collatz.Polymaps.RegisterTime.mismatch_bits
#print axioms Collatz.Polymaps.RegisterTime.word_link
#print axioms Collatz.Polymaps.SupportCost.destination_bound
#print axioms Collatz.Polymaps.SupportCost.color_bound
#print axioms Collatz.Polymaps.SupportCost.color_sum_bound
#print axioms Collatz.Polymaps.SupportCost.reverse_step
#print axioms Collatz.Polymaps.SupportCost.descending_step
#print axioms Collatz.Polymaps.SupportCost.divisor_charge
#print axioms Collatz.Polymaps.GuardedReturns.lifted_input_odd
#print axioms Collatz.Polymaps.GuardedReturns.lifted_return
#print axioms Collatz.Polymaps.GuardedReturns.cancel_two_pow_mod
#print axioms Collatz.Polymaps.GuardedReturns.guard_preserved
#print axioms Collatz.Polymaps.PackedReturn.packed_update
#print axioms Collatz.Polymaps.PackedReturn.packed_strip
#print axioms Collatz.Polymaps.PackedReturn.cancel_two_mod_odd
#print axioms Collatz.Polymaps.PackedReturn.residue_update_unique
#print axioms Collatz.Polymaps.PackedReturn.decode_pack
#print axioms Collatz.Polymaps.PackedReturn.pack_injective
#print axioms Collatz.Polymaps.PackedReturn.packed_mod
#print axioms Collatz.Polymaps.PackedReturn.decode_payload_mod
#print axioms Collatz.CylinderIncidence.synchronized
#print axioms Collatz.CylinderIncidence.overlap
#print axioms Collatz.CylinderIncidence.staggered
#print axioms Collatz.CylinderIncidence.reverse_staggered
#print axioms Collatz.CylinderIncidence.reverse_bound
#print axioms Collatz.DiagonalProduct.pivot
#print axioms Collatz.DiagonalProduct.diagonals
#print axioms Collatz.DiagonalProduct.cylinder
#print axioms Collatz.DiagonalProduct.cylinder_bound
#print axioms Collatz.DiagonalProduct.alternating
#print axioms Collatz.DiagonalProduct.separated
#print axioms Collatz.Polymaps.OddConjugacy.lookup_encode
#print axioms Collatz.Polymaps.OddConjugacy.translation_odd
#print axioms Collatz.Polymaps.OddConjugacy.numerator_encode
#print axioms Collatz.Polymaps.OddConjugacy.numerator_mod_four
#print axioms Collatz.Polymaps.OddConjugacy.g_even
#print axioms Collatz.Polymaps.OddConjugacy.g_encode
#print axioms Collatz.Polymaps.OddConjugacy.iterates
#print axioms Collatz.Polymaps.OddConjugacy.returns_iff
#print axioms Collatz.Polymaps.OddConjugacy.least_period_iff
#print axioms Collatz.Polymaps.OddConjugacy.ordinary_cycle
#print axioms Collatz.Polymaps.OddConjugacy.mirror_five_cycle
#print axioms Collatz.Polymaps.OddConjugacy.mirror_seventeen_cycle
#print axioms Collatz.Polymaps.OddConjugacy.plus_five_cycle
#print axioms Collatz.Polymaps.OddConjugacy.shortcut_zero_fixed
#print axioms Collatz.Polymaps.RunEntry.run_pos
#print axioms Collatz.Polymaps.RunEntry.progress
#print axioms Collatz.Polymaps.RunEntry.cost_formula
#print axioms Collatz.Polymaps.RunEntry.entry
#print axioms Collatz.Polymaps.RunEntry.from_zero
#print axioms Collatz.Polymaps.RunEntry.first_four
#print axioms Collatz.Polymaps.RunEntry.first_sixteen
#print axioms Collatz.Polymaps.UniformParity.step_bits
#print axioms Collatz.Polymaps.UniformParity.shortcut_prefix
#print axioms Collatz.Polymaps.UniformParity.extend_at
#print axioms Collatz.Polymaps.UniformParity.uniform_iff
#print axioms Collatz.Polymaps.UniformParity.next_failure
#print axioms Collatz.Polymaps.UniformParity.all_depths
#print axioms Collatz.Polymaps.UniformParity.single_start
#print axioms Collatz.Polymaps.PeriodicLift.lift
#print axioms Collatz.Polymaps.PeriodicLift.linear_increment_period
#print axioms Collatz.Polymaps.PeriodicLift.linear_not_periodic
#print axioms Collatz.SharpCylinder.sharp
#print axioms Collatz.SharpCylinder.certified
#print axioms Collatz.SharpCylinder.exact_bound
#print axioms Collatz.SharpCylinder.staggered
#print axioms Collatz.ForcedOverlap.spacing
#print axioms Collatz.ForcedOverlap.affine_spacing
#print axioms Collatz.ForcedOverlap.boundaries
#print axioms Collatz.ForcedOverlap.visit
#print axioms Collatz.ForcedOverlap.forced
#print axioms Collatz.SmallHits.edge
#print axioms Collatz.SmallHits.budget
#print axioms Collatz.SmallHits.cycle
#print axioms Collatz.SmallHits.escape
#print axioms Collatz.SmallHits.tight
#print axioms Collatz.SmallHits.extract
#print axioms Collatz.SmallHits.loss
#print axioms Collatz.SmallHits.smooth
#print axioms Collatz.TurnHits.edge
#print axioms Collatz.TurnHits.power
#print axioms Collatz.TurnHits.budget
#print axioms Collatz.TurnHits.cycle
#print axioms Collatz.TurnHits.escape
#print axioms Collatz.TurnHits.leaves
#print axioms Collatz.PrimeAssignment.row_dvd
#print axioms Collatz.PrimeAssignment.aggregate
#print axioms Collatz.PrimeAssignment.cylinder
#print axioms Collatz.PrimitiveProbes.residue
#print axioms Collatz.PrimitiveProbes.primitive
#print axioms Collatz.PrimitiveProbes.distinct
#print axioms Collatz.PrimitiveProbes.extract
#print axioms Collatz.PrimitiveProbes.loss
#print axioms Collatz.PowerBracket.certificate
#print axioms Collatz.PowerBracket.ceiling
#print axioms Collatz.PowerBracket.large_test
#print axioms Collatz.Range.Nineteen.Strip.period
#print axioms Collatz.Range.Nineteen.Strip.long
#print axioms Collatz.Range.Nineteen.Strip.sparse
#print axioms Collatz.Range.Nineteen.finite_ratio
#print axioms Collatz.Range.Nineteen.ratio
#print axioms Collatz.SparseBits.unpack
#print axioms Collatz.SparseBits.size
#print axioms Collatz.Range.Nineteen.recover
#print axioms Collatz.Range.Nineteen.population
#print axioms Collatz.Range.Nineteen.excursions
#print axioms Collatz.Range.Nineteen.wide_test
#print axioms Collatz.Range.Nineteen.finite_frequency
#print axioms Collatz.Range.Nineteen.frequency
#print axioms Collatz.Range.Nineteen.local_recover
#print axioms Collatz.Range.Nineteen.exit
#print axioms Collatz.Range.Nineteen.finite_growth
#print axioms Collatz.Range.Nineteen.dichotomy
#print axioms Collatz.SmallHits.power_rate
#print axioms Collatz.TurnHits.streak_size
#print axioms Collatz.TurnHits.deadline
#print axioms Collatz.TurnHits.escape_deadline
#print axioms Collatz.TurnHits.short
#print axioms Collatz.TurnHits.finite_reuse
#print axioms Collatz.TurnHits.reuse
#print axioms Collatz.TurnHits.escape_reuse
#print axioms Collatz.TurnHits.Reuse.disappears
