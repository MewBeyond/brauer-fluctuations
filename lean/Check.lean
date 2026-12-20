import Conventions

/-! Public input definitions, selected signatures and every named proof dependency list. -/

#print Fluct.AC
#print Fluct.incl
#print Fluct.Weil
#print Fluct.Standard.ComplexWeil
#print Fluct.Standard.logLoss
#print Fluct.loss
#print Fluct.single
#print Fluct.total
#print Fluct.special
#print Fluct.Standard.removed
#print Fluct.TorsionRoot
#print Fluct.degQ
#print Fluct.leadingSet
#print Fluct.unitHeight
#print Fluct.BiluGunHong
#print Fluct.fixed
#print Fluct.block
#print Fluct.proj
#print Fluct.ramanujan
#print Fluct.GoodPair
#print Fluct.disc
#print Fluct.blockDisc
#print Fluct.fixDisc
#print Fluct.RankBudget
#print Fluct.Law
#print Fluct.Control
#print Fluct.globalConstant
#print Fluct.tailConstant
#print Fluct.complexity
#print Fluct.error
#print Fluct.MeanResults
#print Fluct.Results
#print Fluct.PeriodicResults
#print Fluct.ZeroResults
#print Fluct.Equivariant
#print Fluct.Equivariant.recovered
#print Fluct.Equivariant.torsionCount
#print Fluct.artinExponent
#print Fluct.surfaceDisc
#print Fluct.ArtinTate
#print Fluct.SurfaceInputs
#print Fluct.Tower
#print Fluct.Tower.Lang
#print Fluct.Fibres
#print Fluct.Fibres.tamagawa
#print Fluct.HeightInputs
#print Fluct.Regulator
#print Fluct.normalizedReg
#print Fluct.tracePoly
#print Fluct.TraceWeights
#print Fluct.Standard.eulerL
#print Fluct.Standard.fullValue
#print Fluct.LeadingBSD
#print Fluct.BSDInputs
#print Fluct.bsdExponent
#print Fluct.Standard.Article
#print Fluct.Example.shear
#print Fluct.Example.sizes
#print Fluct.Example.tower
#print Fluct.Example.components
#print Fluct.Example.half
#print Fluct.Example.reg

#check Fluct.Standard.complex_lift
#check Fluct.Standard.integer_bound
#check Fluct.integer_evaluation
#check Fluct.primitive_evaluation
#check Fluct.torsion_sum
#check Fluct.primitive_charge
#check Fluct.dirichlet
#check Fluct.denominator_unique
#check Fluct.analytic_mean
#check Fluct.short_bound
#check Fluct.ramanujan_projection
#check Fluct.block_saturated
#check Fluct.Standard.block_iff
#check Fluct.Standard.kernel_orthogonal
#check Fluct.Standard.adjoint
#check Fluct.exact_rank
#check Fluct.fixed_nondeg
#check Fluct.projection_index
#check Fluct.disc_matrix
#check Fluct.disc_pull
#check Fluct.block_determinant
#check Fluct.fixed_determinant
#check Fluct.active_determinant
#check Fluct.rank_budget
#check Fluct.projection_charge
#check Fluct.disc_charge
#check Fluct.RankBudget.energy
#check Fluct.RankBudget.tail
#check Fluct.square_identity
#check Fluct.gcd_identity
#check Fluct.Gal.weighted_row
#check Fluct.Gal.large_local
#check Fluct.Gal.rectangular
#check Fluct.Gal.mertens
#check Fluct.weighted_gal
#check Fluct.ordinary_gal
#check Fluct.Standard.primitive_height
#check Fluct.Weil.degree
#check Fluct.Weil.conjugates
#check Fluct.height_bound
#check Fluct.log_cancellation
#check Fluct.tau_submultiplicative
#check Fluct.moment_series
#check Fluct.analytic_tail
#check Fluct.cut_decay
#check Fluct.wide_decay
#check Fluct.tail_uniform
#check Fluct.tail_square
#check Fluct.tail_wide
#check Fluct.global_tail_uniform
#check Fluct.global_constant
#check Fluct.Law.envelope
#check Fluct.control_of_law
#check Fluct.mean_bound
#check Fluct.dyadic_count
#check Fluct.finite_energy
#check Fluct.global_square
#check Fluct.classical_square
#check Fluct.global_tail
#check Fluct.global_count
#check Fluct.Control.mean_results
#check Fluct.Control.results
#check Fluct.periodic_results
#check Fluct.exponent_nonnegative
#check Fluct.separated_roots
#check Fluct.zero_results
#check Fluct.Equivariant.lang
#check Fluct.Equivariant.descent
#check Fluct.Equivariant.coindex_dvd
#check Fluct.Equivariant.count_product
#check Fluct.Equivariant.trace_coindex
#check Fluct.Standard.artin_iff
#check Fluct.Standard.intersection_det
#check Fluct.Standard.surface_torsion
#check Fluct.surface_determinant
#check Fluct.artin_correction
#check Fluct.surface_control
#check Fluct.surface_mean
#check Fluct.surface
#check Fluct.trivial_torsion
#check Fluct.elliptic
#check Fluct.elliptic_mean
#check Fluct.degree_one
#check Fluct.degree_one_point
#check Fluct.ratio_control
#check Fluct.deviation_count
#check Fluct.elliptic_convergence
#check Fluct.Fibres.identity_index
#check Fluct.Fibres.embed_index
#check Fluct.HeightInputs.lift
#check Fluct.HeightInputs.good
#check Fluct.determinant_comparison
#check Fluct.regulator_comparison
#check Fluct.regulator_log
#check Fluct.regulator_lower
#check Fluct.arithmetic_torsion
#check Fluct.trace_dual
#check Fluct.leading_limit
#check Fluct.Standard.fullValue_iff
#check Fluct.bsd_cancellation
#check Fluct.bsd_degree
#check Fluct.abelian_control
#check Fluct.abelian_mean
#check Fluct.abelian
#check Fluct.surface_exponent
#check Fluct.abelian_exponent
#check Fluct.surface_zero
#check Fluct.abelian_zero
#check Fluct.Standard.surface_bounds
#check Fluct.Standard.elliptic_bounds
#check Fluct.Standard.abelian_bounds
#check Fluct.Standard.surface_finite_order
#check Fluct.Standard.abelian_finite_order
#check Fluct.Example.descent_test
#check Fluct.Example.model
#check Fluct.Example.constant_card
#check Fluct.Example.lang
#check Fluct.Example.point_polynomial
#check Fluct.Example.tamagawa
#check Fluct.Example.integral_height
#check Fluct.Example.positive_trace_model
#check Fluct.Example.explicit_normalization

-- Fluct.Integral
#print axioms Fluct.stableInt_cast
#print axioms Fluct.norm_of_stableInt
#print axioms Fluct.prod_of_factors
#print axioms Fluct.integral_of_factor
#print axioms Fluct.galois_factors
#print axioms Fluct.Weil.integral
#print axioms Fluct.Weil.stable
#print axioms Fluct.stable_product

-- Fluct.Loss
#print axioms Fluct.loss_nonneg
#print axioms Fluct.loss_zero
#print axioms Fluct.loss_anti
#print axioms Fluct.neg_log_le_loss
#print axioms Fluct.loss_shift
#print axioms Fluct.loss_le_of_log
#print axioms Fluct.log_two_lower
#print axioms Fluct.log_two_upper
#print axioms Fluct.log_q_lower
#print axioms Fluct.log_q_pos
#print axioms Fluct.sum_const_fin
#print axioms Fluct.joint_loss

-- Fluct.Evaluate
#print axioms Fluct.skipZero_ne
#print axioms Fluct.skipZero_map
#print axioms Fluct.skipZero_log
#print axioms Fluct.int_nat
#print axioms Fluct.joint_evaluation
#print axioms Fluct.single_nonneg
#print axioms Fluct.total_nonneg
#print axioms Fluct.log_norm_upper
#print axioms Fluct.chord_bound
#print axioms Fluct.integer_evaluation

-- Fluct.Logarithm
#print axioms Fluct.error_nn
#print axioms Fluct.logQ_nn
#print axioms Fluct.logQ_mono
#print axioms Fluct.logQ_mul
#print axioms Fluct.logQ_div
#print axioms Fluct.logQ_power
#print axioms Fluct.qpos
#print axioms Fluct.logQ_self
#print axioms Fluct.logQ_two
#print axioms Fluct.logQ_nat
#print axioms Fluct.logQ_prod
#print axioms Fluct.complexity_ge
#print axioms Fluct.within.pos
#print axioms Fluct.within.bound

-- Fluct.SpecialValue
#print axioms Fluct.skipNorm_pos
#print axioms Fluct.log_skipNorm
#print axioms Fluct.special_pos
#print axioms Fluct.special_log
#print axioms Fluct.special_estimates
#print axioms Fluct.Law.logs
#print axioms Fluct.Law.rough
#print axioms Fluct.Law.envelope

-- Fluct.Orbit
#print axioms Fluct.mem_fixed
#print axioms Fluct.periodic
#print axioms Fluct.fixed_mono
#print axioms Fluct.fixed_gcd
#print axioms Fluct.pow_swap
#print axioms Fluct.pow_orbit
#print axioms Fluct.orbit_comm
#print axioms Fluct.orbit_fixed
#print axioms Fluct.orbit_preserves
#print axioms Fluct.orbit_on
#print axioms Fluct.orbit_change
#print axioms Fluct.orbit_twice

-- Fluct.Projection
#print axioms Fluct.divisor_unique
#print axioms Fluct.mem_block
#print axioms Fluct.block_le
#print axioms Fluct.proj_sum
#print axioms Fluct.proj_decompose
#print axioms Fluct.proj_fixed
#print axioms Fluct.proj_preserves
#print axioms Fluct.filter_divisors
#print axioms Fluct.orbit_proj
#print axioms Fluct.proj_range
#print axioms Fluct.orbit_block
#print axioms Fluct.proj_block
#print axioms Fluct.proj_self

-- Fluct.Ramanujan
#print axioms Fluct.sum_periods
#print axioms Fluct.marked_powers
#print axioms Fluct.orbit_marked
#print axioms Fluct.ramanujan_expand
#print axioms Fluct.ramanujan_projection
#print axioms Fluct.fixed_saturated
#print axioms Fluct.block_saturated

-- Fluct.Index
#print axioms Fluct.idx_comp
#print axioms Fluct.idx_det
#print axioms Fluct.idx_pos_basis
#print axioms Fluct.rank_le_of_cover
#print axioms Fluct.bases_of_rank
#print axioms Fluct.Full.rank
#print axioms Fluct.Full.pos

-- Fluct.IndexBound
#print axioms Fluct.index_target
#print axioms Fluct.index_mod
#print axioms Fluct.index_finite
#print axioms Fluct.index_nsmul
#print axioms Fluct.covers_of_idx

-- Fluct.Layers
#print axioms Fluct.mem_layer
#print axioms Fluct.layer_le
#print axioms Fluct.layer_mono
#print axioms Fluct.layer_top
#print axioms Fluct.layer_erase
#print axioms Fluct.layer_empty
#print axioms Fluct.block_in_layer
#print axioms Fluct.joinLayer_val
#print axioms Fluct.take_join
#print axioms Fluct.join_range
#print axioms Fluct.join_full
#print axioms Fluct.layer_index
#print axioms Fluct.projection_index

-- Fluct.Pair
#print axioms Fluct.Nondeg.flip
#print axioms Fluct.Nondeg.inj
#print axioms Fluct.Nondeg.comp
#print axioms Fluct.Nondeg.pull
#print axioms Fluct.disc_matrix
#print axioms Fluct.Nondeg.rank_le
#print axioms Fluct.Nondeg.rank
#print axioms Fluct.disc_pos
#print axioms Fluct.disc_flip
#print axioms Fluct.disc_pull

-- Fluct.PairProduct
#print axioms Fluct.OrthSum.nondeg
#print axioms Fluct.OrthSum.matrix
#print axioms Fluct.OrthSum.factor
#print axioms Fluct.disc_zero

-- Fluct.Orthogonal
#print axioms Fluct.Invariant.flip
#print axioms Fluct.Invariant.powers
#print axioms Fluct.Invariant.right_fixed
#print axioms Fluct.Periodic.trivializes
#print axioms Fluct.Invariant.right_test
#print axioms Fluct.fixed_nondeg
#print axioms Fluct.Invariant.distinct
#print axioms Fluct.block_orthogonal
#print axioms Fluct.proj_orthogonal

-- Fluct.ExactRank
#print axioms Fluct.matrix_order_rank
#print axioms Fluct.block_stable
#print axioms Fluct.block_pow
#print axioms Fluct.block_period
#print axioms Fluct.block_sum_zero
#print axioms Fluct.exact_rank

-- Fluct.LayerPair
#print axioms Fluct.layer_orth
#print axioms Fluct.layer_step
#print axioms Fluct.GoodPair.top
#print axioms Fluct.GoodPair.last
#print axioms Fluct.GoodPair.exact
#print axioms Fluct.layer_factor
#print axioms Fluct.GoodPair.equal_rank
#print axioms Fluct.GoodPair.block_pos
#print axioms Fluct.block_determinant

-- Fluct.KernelSum
#print axioms Fluct.mass_nonneg
#print axioms Fluct.divSum_nonneg
#print axioms Fluct.mass_single
#print axioms Fluct.mass_combine
#print axioms Fluct.mass_ordinary_nn
#print axioms Fluct.mass_primitive_nn

-- Fluct.Totient
#print axioms Fluct.local_tau
#print axioms Fluct.local_square
#print axioms Fluct.prod_small
#print axioms Fluct.phi_prod
#print axioms Fluct.tau_totient
#print axioms Fluct.square_totient

-- Fluct.Multiples
#print axioms Fluct.multiples
#print axioms Fluct.sum_multiples
#print axioms Fluct.sum_div_weight
#print axioms Fluct.mean_mass

-- Fluct.SquareKernel
#print axioms Fluct.zetaTwo_sum
#print axioms Fluct.zetaTwo_nn
#print axioms Fluct.kernel_ordinary
#print axioms Fluct.sum_lcm
#print axioms Fluct.square_identity
#print axioms Fluct.gcd_identity
#print axioms Fluct.finite_square

-- Fluct.PowerTail
#print axioms Fluct.one_step_power
#print axioms Fluct.total_power_range
#print axioms Fluct.power_tail
#print axioms Fluct.power_series_bound

-- Fluct.RankBudget
#print axioms Fluct.RankBudget.size
#print axioms Fluct.RankBudget.length
#print axioms Fluct.RankBudget.mass
#print axioms Fluct.row_entry
#print axioms Fluct.row_bound
#print axioms Fluct.pair_triangle
#print axioms Fluct.RankBudget.energy
#print axioms Fluct.RankBudget.square
#print axioms Fluct.one_tail
#print axioms Fluct.RankBudget.tail

-- Fluct.LatticeRanks
#print axioms Fluct.layer_rank
#print axioms Fluct.sum_ranks
#print axioms Fluct.block_rank_le
#print axioms Fluct.block_divides
#print axioms Fluct.mem_active
#print axioms Fluct.rank_budget

-- Fluct.LatticeProduct
#print axioms Fluct.empty_block
#print axioms Fluct.layer_upper
#print axioms Fluct.fixed_determinant
#print axioms Fluct.GoodPair.fixed_pos
#print axioms Fluct.active_determinant

-- Fluct.Envelope
#print axioms Fluct.projection_charge
#print axioms Fluct.base_charge
#print axioms Fluct.block_charge
#print axioms Fluct.disc_charge
#print axioms Fluct.control_of_law

-- Fluct.Nearest
#print axioms Fluct.closeRat_dvd
#print axioms Fluct.denominator_identity
#print axioms Fluct.den_error
#print axioms Fluct.closeRat_mul
#print axioms Fluct.closeRat_error
#print axioms Fluct.rat_spacing
#print axioms Fluct.rat_unique
#print axioms Fluct.dirichlet

-- Fluct.Residues
#print axioms Fluct.reduce_dvd
#print axioms Fluct.gap_pos
#print axioms Fluct.same_gap
#print axioms Fluct.gap_count
#print axioms Fluct.log_step
#print axioms Fluct.log_cost

-- Fluct.Circle
#print axioms Fluct.norm_turn
#print axioms Fluct.pow_turn
#print axioms Fluct.turn_int
#print axioms Fluct.turn_sub
#print axioms Fluct.turn_sub_int
#print axioms Fluct.turn_dist
#print axioms Fluct.turn_angle
#print axioms Fluct.turn_primitive
#print axioms Fluct.norm_turn_sin
#print axioms Fluct.chord_sin
#print axioms Fluct.chord_lower
#print axioms Fluct.chord_upper
#print axioms Fluct.chord_mono

-- Fluct.Hits
#print axioms Fluct.turn_residual
#print axioms Fluct.residual_le
#print axioms Fluct.multiple_loss
#print axioms Fluct.dirichlet_multiple
#print axioms Fluct.cutoffLog_nonneg
#print axioms Fluct.small_chord
#print axioms Fluct.hit_close
#print axioms Fluct.denominator_unique

-- Fluct.OffPeriod
#print axioms Fluct.gap_comparison
#print axioms Fluct.gap_le_den
#print axioms Fluct.off_loss
#print axioms Fluct.off_mean

-- Fluct.Mean
#print axioms Fluct.angle_mean
#print axioms Fluct.charge_mean
#print axioms Fluct.analytic_mean

-- Fluct.Normalized
#print axioms Fluct.Control.ge
#print axioms Fluct.Control.one
#print axioms Fluct.Control.pos
#print axioms Fluct.Control.degree
#print axioms Fluct.Control.scaled_nonneg
#print axioms Fluct.Control.normalize
#print axioms Fluct.Control.analytic
#print axioms Fluct.mean_bound
#print axioms Fluct.three_squares
#print axioms Fluct.square_sum
#print axioms Fluct.scale_squares

-- Fluct.Cyclotomic
#print axioms Fluct.map_cy
#print axioms Fluct.cy_eq_prod
#print axioms Fluct.int_cy
#print axioms Fluct.norm_cy_le
#print axioms Fluct.cy_ne_of_pow
#print axioms Fluct.primitive_evaluation

-- Fluct.Height
#print axioms Fluct.degQ_pos
#print axioms Fluct.degree_test
#print axioms Fluct.scale_degree_le
#print axioms Fluct.degree_scale
#print axioms Fluct.scale_leading
#print axioms Fluct.height_bound
#print axioms Fluct.Weil.degree
#print axioms Fluct.Weil.conjugates

-- Fluct.GalBasics
#print axioms Fluct.Gal.Prob.le_one
#print axioms Fluct.Gal.wt_pos
#print axioms Fluct.Gal.wt_le
#print axioms Fluct.Gal.entry_nn
#print axioms Fluct.Gal.entry_symm
#print axioms Fluct.Gal.off_symm
#print axioms Fluct.Gal.off_nn
#print axioms Fluct.Gal.radius_pos
#print axioms Fluct.Gal.geo_bound
#print axioms Fluct.Gal.off_row

-- Fluct.GalPartition
#print axioms Fluct.Gal.split_separate
#print axioms Fluct.Gal.prob_fibres
#print axioms Fluct.Gal.rect_split
#print axioms Fluct.Gal.base_card
#print axioms Fluct.Gal.scale_prob

-- Fluct.GalFactors
#print axioms Fluct.Gal.good_support
#print axioms Fluct.Gal.in_support
#print axioms Fluct.Gal.outside
#print axioms Fluct.Gal.separates
#print axioms Fluct.Gal.prod_power
#print axioms Fluct.Gal.prod_weight
#print axioms Fluct.Gal.one_prime_identity
#print axioms Fluct.Gal.pair_identity
#print axioms Fluct.Gal.rect_kernel

-- Fluct.Divisors
#print axioms Fluct.tau_pos
#print axioms Fluct.omega_le
#print axioms Fluct.tau_ge
#print axioms Fluct.logStar_bound

-- Fluct.Unity
#print axioms Fluct.torsionRoot_map
#print axioms Fluct.torsionFactor_int
#print axioms Fluct.torsionFactor_map
#print axioms Fluct.torsion_sum

-- Fluct.BGH
#print axioms Fluct.split_log
#print axioms Fluct.logStar_pos
#print axioms Fluct.one_cyclotomic
#print axioms Fluct.log_cancellation

-- Fluct.DivisorMoment
#print axioms Fluct.tau_submultiplicative
#print axioms Fluct.momentTerm_nn
#print axioms Fluct.splitFactor_inj
#print axioms Fluct.splitFactor_subset
#print axioms Fluct.momentTerm_split
#print axioms Fluct.moment_step
#print axioms Fluct.moment_series

-- Fluct.LongRange
#print axioms Fluct.cut_bounds
#print axioms Fluct.cut_pos
#print axioms Fluct.long_total
#print axioms Fluct.long_bound
#print axioms Fluct.momentCost_pos
#print axioms Fluct.square_power
#print axioms Fluct.analytic_tail

-- Fluct.PrimitiveCharge
#print axioms Fluct.primitive_factor
#print axioms Fluct.near_primitive
#print axioms Fluct.primitive_charge

-- Fluct.Short
#print axioms Fluct.charge_nonneg
#print axioms Fluct.charge_close
#print axioms Fluct.one_denom
#print axioms Fluct.charge_bound
#print axioms Fluct.short_bound

-- Fluct.Cutoff
#print axioms Fluct.log_sqrt
#print axioms Fluct.wide_pos
#print axioms Fluct.cutoff_estimate
#print axioms Fluct.cut_decay
#print axioms Fluct.wide_decay
#print axioms Fluct.short_point

-- Fluct.Tail
#print axioms Fluct.tailConstant_pos
#print axioms Fluct.tail_uniform
#print axioms Fluct.tail_square
#print axioms Fluct.tail_wide

-- Fluct.PrimeLogs
#print axioms Fluct.Gal.logs_of_divisors
#print axioms Fluct.Gal.log_count
#print axioms Fluct.Gal.prime_logs

-- Fluct.PrimeFilter
#print axioms Fluct.Gal.sifted_nonneg
#print axioms Fluct.Gal.sifted_mul
#print axioms Fluct.Gal.sifted_step
#print axioms Fluct.Gal.sifted_series
#print axioms Fluct.Gal.euler_minorant

-- Fluct.ShiftedEuler
#print axioms Fluct.Gal.euler_pos
#print axioms Fluct.Gal.shift_cost
#print axioms Fluct.Gal.shifted
#print axioms Fluct.Gal.mertens

-- Fluct.GalRows
#print axioms Fluct.Gal.rate_pos
#print axioms Fluct.Gal.vector_pos
#print axioms Fluct.Gal.ratio
#print axioms Fluct.Gal.row_prefix
#print axioms Fluct.Gal.row_left
#print axioms Fluct.Gal.row_right
#print axioms Fluct.Gal.weighted_row
#print axioms Fluct.Gal.ordinary_row

-- Fluct.GalProb
#print axioms Fluct.Gal.powered_le_sqrt
#print axioms Fluct.Gal.twice_sqrt_le
#print axioms Fluct.Gal.powered_le
#print axioms Fluct.Gal.deficit_eq
#print axioms Fluct.Gal.deficit_symm
#print axioms Fluct.Gal.deficit_range
#print axioms Fluct.Gal.deficit_pair
#print axioms Fluct.Gal.diag_bound

-- Fluct.GalSchur
#print axioms Fluct.Gal.row_sum_le
#print axioms Fluct.Gal.schur
#print axioms Fluct.Gal.small_local

-- Fluct.GalCost
#print axioms Fluct.Gal.row_nn
#print axioms Fluct.Gal.col_nn
#print axioms Fluct.Gal.costs_sum
#print axioms Fluct.Gal.weighted_young
#print axioms Fluct.Gal.off_cost

-- Fluct.GalLarge
#print axioms Fluct.Gal.off_sum
#print axioms Fluct.Gal.split_entry
#print axioms Fluct.Gal.total_entry
#print axioms Fluct.Gal.large_local

-- Fluct.GalTensor
#print axioms Fluct.Gal.inv_range
#print axioms Fluct.Gal.primeCost_pos
#print axioms Fluct.Gal.local_bound
#print axioms Fluct.Gal.rect_step
#print axioms Fluct.Gal.rectangular

-- Fluct.PrimeCosts
#print axioms Fluct.Gal.large_product
#print axioms Fluct.Gal.growth_mono
#print axioms Fluct.Gal.growth_mul
#print axioms Fluct.Gal.small_factor
#print axioms Fluct.Gal.growth_prod
#print axioms Fluct.Gal.small_product

-- Fluct.Gal
#print axioms Fluct.log_scale
#print axioms Fluct.ell_ge
#print axioms Fluct.sqrt_ell_ge
#print axioms Fluct.ceil_log_bounds
#print axioms Fluct.Gal.cost_pos
#print axioms Fluct.Gal.size_power
#print axioms Fluct.Gal.total_cost
#print axioms Fluct.Gal.gcd_bound
#print axioms Fluct.weighted_gal
#print axioms Fluct.ordinary_gal

-- Fluct.Energy
#print axioms Fluct.shortConstant_nn
#print axioms Fluct.globalConstant_pos
#print axioms Fluct.shape_ge
#print axioms Fluct.shape_bound
#print axioms Fluct.weighted_square
#print axioms Fluct.one_squares
#print axioms Fluct.short_square
#print axioms Fluct.finite_energy

-- Fluct.Markov
#print axioms Fluct.count_transfer
#print axioms Fluct.mean_real
#print axioms Fluct.dyadic_count
#print axioms Fluct.global_count

-- Fluct.Series
#print axioms Fluct.zero_summand
#print axioms Fluct.global_summable
#print axioms Fluct.global_square
#print axioms Fluct.classical_square
#print axioms Fluct.remainder_summable
#print axioms Fluct.global_tail
#print axioms Fluct.global_tail_uniform
#print axioms Fluct.Control.mean_results
#print axioms Fluct.Control.results

-- Fluct.FiniteOrder
#print axioms Fluct.all_roots_term
#print axioms Fluct.all_roots_point
#print axioms Fluct.all_roots_sum
#print axioms Fluct.all_roots_energy
#print axioms Fluct.all_roots_square
#print axioms Fluct.all_roots_tail
#print axioms Fluct.all_roots_count
#print axioms Fluct.periodic_results

-- Fluct.Flat
#print axioms Fluct.exponent_nonnegative
#print axioms Fluct.special_except
#print axioms Fluct.separated_roots
#print axioms Fluct.combined_ge
#print axioms Fluct.combined_log
#print axioms Fluct.zero_results

-- Fluct.RealGram
#print axioms Fluct.gram_left
#print axioms Fluct.cast_det
#print axioms Fluct.volume_left
#print axioms Fluct.volume_flip
#print axioms Fluct.volume_pull
#print axioms Fluct.integral_volume
#print axioms Fluct.volume_scaled

-- Fluct.Compare
#print axioms Fluct.determinant_comparison

-- Fluct.Quotient
#print axioms Fluct.Equivariant.powers
#print axioms Fluct.Equivariant.difference
#print axioms Fluct.Equivariant.maps
#print axioms Fluct.Equivariant.coindex_eq
#print axioms Fluct.Equivariant.torsion_eq
#print axioms Fluct.Equivariant.torsion_le
#print axioms Fluct.Equivariant.adjust
#print axioms Fluct.Equivariant.lift_difference
#print axioms Fluct.Equivariant.lang

-- Fluct.Descent
#print axioms Fluct.Equivariant.kernel_torsion
#print axioms Fluct.Equivariant.defect_card
#print axioms Fluct.Equivariant.coindex_dvd
#print axioms Fluct.Equivariant.descent
#print axioms Fluct.Equivariant.full
#print axioms Fluct.Equivariant.count_pos

-- Fluct.Trace
#print axioms Fluct.Equivariant.count_product
#print axioms Fluct.Equivariant.trace_image
#print axioms Fluct.Equivariant.trace_coindex
#print axioms Fluct.Equivariant.trace_full

-- Fluct.FixedRank
#print axioms Fluct.multiplicity_le
#print axioms Fluct.fixed_rank
#print axioms Fluct.total_rank

-- Fluct.Tower
#print axioms Fluct.Tower.geometric_pos
#print axioms Fluct.Tower.fixed_pos
#print axioms Fluct.Tower.fixed_le
#print axioms Fluct.Tower.arithmetic_count
#print axioms Fluct.Tower.full
#print axioms Fluct.Tower.coindex_bound
#print axioms Fluct.Tower.rank_bound
#print axioms Fluct.Tower.arithmetic_kernel_finite
#print axioms Fluct.Fibres.size_pos
#print axioms Fluct.Fibres.tamagawa_bounds

-- Fluct.Components
#print axioms Fluct.Fibres.mem_identity
#print axioms Fluct.Fibres.stable
#print axioms Fluct.Fibres.action_pow
#print axioms Fluct.Fibres.periodic
#print axioms Fluct.Fibres.identity_index
#print axioms Fluct.Fibres.full
#print axioms Fluct.Fibres.embed_range
#print axioms Fluct.Fibres.embed_index
#print axioms Fluct.Fibres.embed_full

-- Fluct.DegreePair
#print axioms Fluct.integral_pair_exists
#print axioms Fluct.HeightInputs.lift
#print axioms Fluct.HeightInputs.good

-- Fluct.Regulator
#print axioms Fluct.regulator_comparison

-- Fluct.Leading
#print axioms Fluct.central_one
#print axioms Fluct.central_derivative
#print axioms Fluct.central_limit
#print axioms Fluct.simple_zero
#print axioms Fluct.local_limit
#print axioms Fluct.factor_limit
#print axioms Fluct.numerator_limit

-- Fluct.Denominator
#print axioms Fluct.inverse_local
#print axioms Fluct.norm_trace_prod
#print axioms Fluct.trace_dual
#print axioms Fluct.trace_positive
#print axioms Fluct.trace_limit
#print axioms Fluct.denominator_limit
#print axioms Fluct.leading_limit

-- Fluct.BSD
#print axioms Fluct.bsd_degree
#print axioms Fluct.bsd_shift
#print axioms Fluct.cancel_factors
#print axioms Fluct.bsd_cancellation

-- Fluct.Identities
#print axioms Fluct.within_sq
#print axioms Fluct.surface_law
#print axioms Fluct.within_of_one
#print axioms Fluct.within_ratio
#print axioms Fluct.within_correction
#print axioms Fluct.abelian_law

-- Fluct.Surface
#print axioms Fluct.SurfaceInputs.good
#print axioms Fluct.surface_determinant
#print axioms Fluct.SurfaceInputs.disc_pos
#print axioms Fluct.SurfaceInputs.law
#print axioms Fluct.surface_control
#print axioms Fluct.surface_mean
#print axioms Fluct.surface

-- Fluct.Abelian
#print axioms Fluct.torsion_pos
#print axioms Fluct.abelian_special
#print axioms Fluct.abelian_control
#print axioms Fluct.abelian_mean
#print axioms Fluct.abelian

-- Fluct.SingleLog
#print axioms Fluct.tight_ratio
#print axioms Fluct.regulator_log
#print axioms Fluct.arithmetic_torsion

-- Fluct.Elliptic
#print axioms Fluct.artin_correction
#print axioms Fluct.surface_complexity
#print axioms Fluct.elliptic_size
#print axioms Fluct.trivial_torsion
#print axioms Fluct.elliptic_mean
#print axioms Fluct.elliptic
#print axioms Fluct.degree_one

-- Fluct.Boundary
#print axioms Fluct.surface_exponent
#print axioms Fluct.surface_zero
#print axioms Fluct.degree_one_point
#print axioms Fluct.combined_upper
#print axioms Fluct.abelian_exponent
#print axioms Fluct.regulator_lower
#print axioms Fluct.abelian_zero

-- Fluct.TorsionExample
#print axioms Fluct.Example.shear_powers
#print axioms Fluct.Example.descent_test
#print axioms Fluct.Example.unit_pair
#print axioms Fluct.Example.unit_disc
#print axioms Fluct.Example.unit_weil
#print axioms Fluct.Example.identity
#print axioms Fluct.Example.model

-- Fluct.TraceExample
#print axioms Fluct.Example.odd_pos
#print axioms Fluct.Example.odd_surjective
#print axioms Fluct.Example.torsionParam_bij
#print axioms Fluct.Example.difference_double
#print axioms Fluct.Example.odd_difference
#print axioms Fluct.Example.constant_surjective
#print axioms Fluct.Example.constant_card

-- Fluct.PointExample
#print axioms Fluct.Example.lift_pow
#print axioms Fluct.Example.shift_constant
#print axioms Fluct.Example.lang
#print axioms Fluct.Example.trace_count
#print axioms Fluct.Example.no_torsion
#print axioms Fluct.Example.rank_one
#print axioms Fluct.Example.tamagawa

-- Fluct.BSDExample
#print axioms Fluct.Example.half_apply
#print axioms Fluct.Example.integral_height
#print axioms Fluct.Example.bases
#print axioms Fluct.Example.weights
#print axioms Fluct.Example.point_polynomial
#print axioms Fluct.Example.rank_formula
#print axioms Fluct.Example.formula
#print axioms Fluct.Example.positive_trace_model
#print axioms Fluct.Example.explicit_normalization

-- Fluct.BlockCriterion
#print axioms Fluct.Standard.orbit_short
#print axioms Fluct.Standard.block_iff
#print axioms Fluct.Standard.proj_test
#print axioms Fluct.Standard.kernel_orthogonal
#print axioms Fluct.Standard.adjoint

-- Fluct.ComplexRoots
#print axioms Fluct.Standard.complex_lift
#print axioms Fluct.Standard.logLoss_eq
#print axioms Fluct.Standard.integer_bound
#print axioms Fluct.Standard.omitted_product

-- Fluct.Constants
#print axioms Fluct.zetaTwo_bound
#print axioms Fluct.exp_bound
#print axioms Fluct.gal_constant
#print axioms Fluct.global_constant

-- Fluct.LFunction
#print axioms Fluct.Standard.shift_eq
#print axioms Fluct.Standard.euler_numerator
#print axioms Fluct.Standard.euler_trace
#print axioms Fluct.Standard.absL_eq
#print axioms Fluct.Standard.fullValue_iff

-- Fluct.PrimitiveHeight
#print axioms Fluct.Standard.abs_leading_mem
#print axioms Fluct.Standard.least_primitive
#print axioms Fluct.Standard.primitive_height

-- Fluct.Ratio
#print axioms Fluct.nat_logQ
#print axioms Fluct.ratio_control
#print axioms Fluct.deviation_count
#print axioms Fluct.elliptic_convergence

-- Conventions
#print axioms Fluct.Standard.of_results
#print axioms Fluct.Standard.artin_iff
#print axioms Fluct.Standard.surface_torsion
#print axioms Fluct.Standard.intersection_det
#print axioms Fluct.Standard.surface_bounds
#print axioms Fluct.Standard.elliptic_bounds
#print axioms Fluct.Standard.surface_finite_order
#print axioms Fluct.Standard.abelian_bounds
#print axioms Fluct.Standard.abelian_finite_order
