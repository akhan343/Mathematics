import FR09

/-! Statements and transitive dependencies of the partial results on FR-09. -/
#print FR09.ETF
#print FR09.ExistsETF
#print FR09.Conjecture
#print FR09.Conference
#print FR09.Reverses
#print FR09.PhasePair
#print FR09.SkewCore
#print FR09.Admissible
#print FR09.OutsideBasicFamilies
#print FR09.QS.Model
#print FR09.HasPair
#print FR09.Reg.Sol
#print FR09.Reg.good
#print FR09.Reg.one
#print FR09.HasSkew
#print FR09.Orbit.Ready
#print FR09.Orbit.Covers
#print FR09.Orbit.Input.coverOK
#print FR09.Orbit.Input.readyOK
#print FR09.Bits.test
#print FR09.Cert.squareSystem
#print FR09.Cert.Selection
#print FR09.Two.Good
#print FR09.Two.Ready
#print FR09.Two.total
#print FR09.Two.Input.readyOK
#print FR09.Two.casesList
#print FR09.Census.combined
#print FR09.VectorETF
#print FR09.Remaining
#print FR09.Cert.Reduction
#print FR09.Cert.Reduction.Separates
#print FR09.Cross.count
#print FR09.Cross.opp
#print FR09.Cross.total
#print FR09.Cross.Good
#print FR09.Cross.Ready
#print FR09.Cross.Input.readyOK
#print FR09.Census.catalogue
#print FR09.Census.keep
#print FR09.Census.residualCases
#print FR09.RealPair
#print FR09.RealPair.mix

#check FR09.Conference.gram_herm
#print axioms FR09.Conference.gram_herm
#check FR09.Conference.gram_diag
#print axioms FR09.Conference.gram_diag
#check FR09.Conference.gram_angle
#print axioms FR09.Conference.gram_angle
#check FR09.Conference.gram_sq
#print axioms FR09.Conference.gram_sq
#check FR09.Conference.gram_psd
#print axioms FR09.Conference.gram_psd
#check FR09.Conference.gram_trace
#print axioms FR09.Conference.gram_trace
#check FR09.Conference.gram_rank
#print axioms FR09.Conference.gram_rank
#check FR09.Conference.gram_charpoly
#print axioms FR09.Conference.gram_charpoly
#check FR09.Conference.factor
#print axioms FR09.Conference.factor
#check FR09.ETF.conference
#print axioms FR09.ETF.conference
#check FR09.existsETF_iff
#print axioms FR09.existsETF_iff
#check FR09.Conference.existsETF
#print axioms FR09.Conference.existsETF
#check FR09.block_sq_iff
#print axioms FR09.block_sq_iff
#check FR09.block_iff
#print axioms FR09.block_iff
#check FR09.double_conference
#print axioms FR09.double_conference
#check FR09.ExistsETF.double
#print axioms FR09.ExistsETF.double
#check FR09.ExistsETF.pow_two_mul
#print axioms FR09.ExistsETF.pow_two_mul
#check FR09.corr_entry
#print axioms FR09.corr_entry
#check FR09.complementary_iff
#print axioms FR09.complementary_iff
#check FR09.complementary_frame
#print axioms FR09.complementary_frame
#check FR09.paley_pair
#print axioms FR09.paley_pair
#check FR09.paley_skew
#print axioms FR09.paley_skew
#check FR09.paley_seed
#print axioms FR09.paley_seed
#check FR09.paley_etf
#print axioms FR09.paley_etf
#check FR09.SkewCore.odd_etf
#print axioms FR09.SkewCore.odd_etf
#check FR09.graph_etf
#print axioms FR09.graph_etf
#check FR09.odd_prime_power
#print axioms FR09.odd_prime_power
#check FR09.Reverses.disjoint
#print axioms FR09.Reverses.disjoint
#check FR09.product_square
#print axioms FR09.product_square
#check FR09.product_conference
#print axioms FR09.product_conference
#check FR09.multiply
#print axioms FR09.multiply
#check FR09.split_weights
#print axioms FR09.split_weights
#check FR09.SkewCore.phasePair
#print axioms FR09.SkewCore.phasePair
#check FR09.odd_trace_bound
#print axioms FR09.odd_trace_bound
#check FR09.PhasePair.size_bound
#print axioms FR09.PhasePair.size_bound
#check FR09.phasePair_iff
#print axioms FR09.phasePair_iff
#check FR09.Conference.endpoint_pair
#print axioms FR09.Conference.endpoint_pair
#check FR09.endpoint
#print axioms FR09.endpoint
#check FR09.endpoint_etf
#print axioms FR09.endpoint_etf
#check FR09.etf105
#print axioms FR09.etf105
#check FR09.product_etf
#print axioms FR09.product_etf
#check FR09.product_etf_double
#print axioms FR09.product_etf_double
#check FR09.etf133
#print axioms FR09.etf133
#check FR09.etf413
#print axioms FR09.etf413
#check FR09.progression
#print axioms FR09.progression
#check FR09.unbounded_products
#print axioms FR09.unbounded_products
#check FR09.QS.Model.inversion
#print axioms FR09.QS.Model.inversion
#check FR09.QS.Model.ft_convolution
#print axioms FR09.QS.Model.ft_convolution
#check FR09.QS.Model.pair
#print axioms FR09.QS.Model.pair
#check FR09.QS.Model.make_pair
#print axioms FR09.QS.Model.make_pair
#check FR09.QS.Available.cube
#print axioms FR09.QS.Available.cube
#check FR09.QS.Available.odd_power
#print axioms FR09.QS.Available.odd_power
#check FR09.QS.available_five
#print axioms FR09.QS.available_five
#check FR09.Quartic.jacobian
#print axioms FR09.Quartic.jacobian
#check FR09.Quartic.local_solution
#print axioms FR09.Quartic.local_solution
#check FR09.Quartic.spectrum_balance
#print axioms FR09.Quartic.spectrum_balance
#check FR09.Quartic.eventually_solvable
#print axioms FR09.Quartic.eventually_solvable
#check FR09.QS.Available.apply_system
#print axioms FR09.QS.Available.apply_system
#check FR09.quartic_multiply
#print axioms FR09.quartic_multiply
#check FR09.powers_of_five
#print axioms FR09.powers_of_five
#check FR09.quartic_etf
#print axioms FR09.quartic_etf
#check FR09.quartic_217
#print axioms FR09.quartic_217
#check FR09.odd_powers
#print axioms FR09.odd_powers
#check FR09.odd_five_etf
#print axioms FR09.odd_five_etf
#check FR09.Cert.norm_q
#print axioms FR09.Cert.norm_q
#check FR09.Cert.q_neg
#print axioms FR09.Cert.q_neg
#check FR09.Cert.q_secant
#print axioms FR09.Cert.q_secant
#check FR09.Cert.phase_admissible
#print axioms FR09.Cert.phase_admissible
#check FR09.Cert.phase_corr
#print axioms FR09.Cert.phase_corr
#check FR09.Cert.R_secant
#print axioms FR09.Cert.R_secant
#check FR09.Cert.system_secant
#print axioms FR09.Cert.system_secant
#check FR09.Cert.zero_of_secant
#print axioms FR09.Cert.zero_of_secant
#check FR09.Cert.zero_of_scaled_secant
#print axioms FR09.Cert.zero_of_scaled_secant
#check FR09.Cert.zero_of_right_inverse
#print axioms FR09.Cert.zero_of_right_inverse
#check FR09.Cert.frame_of_residual_zero
#print axioms FR09.Cert.frame_of_residual_zero
#check FR09.Cert.frame_of_right_inverse
#print axioms FR09.Cert.frame_of_right_inverse
#check FR09.Cert.grid_lower
#print axioms FR09.Cert.grid_lower
#check FR09.Cert.jacobian_lower
#print axioms FR09.Cert.jacobian_lower
#check FR09.Cert.right_inverse
#print axioms FR09.Cert.right_inverse
#check FR09.Cert.frame_of_gram_certificate
#print axioms FR09.Cert.frame_of_gram_certificate
#check FR09.Cert.frame_of_grid
#print axioms FR09.Cert.frame_of_grid
#check FR09.Cert.patch_exists
#print axioms FR09.Cert.patch_exists
#check FR09.Cert.patch_distortion
#print axioms FR09.Cert.patch_distortion
#check FR09.Cert.patch_of_gram_certificate
#print axioms FR09.Cert.patch_of_gram_certificate
#check FR09.Cert.cyclic_grid
#print axioms FR09.Cert.cyclic_grid
#check FR09.Cert.CheckTwo.grid_two
#print axioms FR09.Cert.CheckTwo.grid_two
#check FR09.Cert.CheckThree.grid_three
#print axioms FR09.Cert.CheckThree.grid_three
#check FR09.Census.primeTest_sound
#print axioms FR09.Census.primeTest_sound
#check FR09.Census.pp_sound
#print axioms FR09.Census.pp_sound
#check FR09.Census.Route.sound
#print axioms FR09.Census.Route.sound
#check FR09.Census.Batch.sound
#print axioms FR09.Census.Batch.sound
#check FR09.Census.verified
#print axioms FR09.Census.verified
#check FR09.QS.available_quartic
#print axioms FR09.QS.available_quartic
#check FR09.odd_quartic_etf
#print axioms FR09.odd_quartic_etf
#check FR09.QS.available_integral
#print axioms FR09.QS.available_integral
#check FR09.gap_of_integral
#print axioms FR09.gap_of_integral
#check FR09.quartic_inputs
#print axioms FR09.quartic_inputs
#check FR09.Reg.regular_radius
#print axioms FR09.Reg.regular_radius
#check FR09.Reg.Bounded.jacobian
#print axioms FR09.Reg.Bounded.jacobian
#check FR09.Reg.Bounded.local_solution
#print axioms FR09.Reg.Bounded.local_solution
#check FR09.Reg.Bounded.uniform_eventual
#print axioms FR09.Reg.Bounded.uniform_eventual
#check FR09.Reg.bounded
#print axioms FR09.Reg.bounded
#check FR09.Rescale.jacobian
#print axioms FR09.Rescale.jacobian
#check FR09.Rescale.local_solution
#print axioms FR09.Rescale.local_solution
#check FR09.Rescale.uniform_small
#print axioms FR09.Rescale.uniform_small
#check FR09.Rescale.residual_identities
#print axioms FR09.Rescale.residual_identities
#check FR09.Rescale.recover_solution
#print axioms FR09.Rescale.recover_solution
#check FR09.Rescale.sol_of_system
#print axioms FR09.Rescale.sol_of_system
#check FR09.Reg.large
#print axioms FR09.Reg.large
#check FR09.small_h
#print axioms FR09.small_h
#check FR09.QS.signed_squares
#print axioms FR09.QS.signed_squares
#check FR09.QS.signed_balance
#print axioms FR09.QS.signed_balance
#check FR09.QS.Model.signed_pair
#print axioms FR09.QS.Model.signed_pair
#check FR09.QS.Available.signed
#print axioms FR09.QS.Available.signed
#check FR09.edge_pair
#print axioms FR09.edge_pair
#check FR09.HasPair.multiply
#print axioms FR09.HasPair.multiply
#check FR09.uniform_quartic
#print axioms FR09.uniform_quartic
#check FR09.uniform_product
#print axioms FR09.uniform_product
#check FR09.HasSkew.double
#print axioms FR09.HasSkew.double
#check FR09.HasSkew.odd_etf
#print axioms FR09.HasSkew.odd_etf
#check FR09.HasSkew.product
#print axioms FR09.HasSkew.product
#check FR09.skew_pp
#print axioms FR09.skew_pp
#check FR09.SkewCore.double
#print axioms FR09.SkewCore.double
#check FR09.Bits.pop_eq
#print axioms FR09.Bits.pop_eq
#check FR09.Bits.gram
#print axioms FR09.Bits.gram
#check FR09.Bits.square
#print axioms FR09.Bits.square
#check FR09.Bits.skew_core
#print axioms FR09.Bits.skew_core
#check FR09.Bits.graph
#print axioms FR09.Bits.graph
#check FR09.Bits.full
#print axioms FR09.Bits.full
#check FR09.Bits.half
#print axioms FR09.Bits.half
#check FR09.Bits.knownSkew_sound
#print axioms FR09.Bits.knownSkew_sound
#check FR09.Bits.knownDim_sound
#print axioms FR09.Bits.knownDim_sound
#check FR09.Bits.etf245
#print axioms FR09.Bits.etf245
#check FR09.Bits.extendCheck
#print axioms FR09.Bits.extendCheck
#check FR09.Bits.checkedRows
#print axioms FR09.Bits.checkedRows
#check FR09.Census.Skew.sound
#print axioms FR09.Census.Skew.sound
#check FR09.Orbit.frame
#print axioms FR09.Orbit.frame
#check FR09.Orbit.Input.residue_eq
#print axioms FR09.Orbit.Input.residue_eq
#check FR09.Orbit.Input.jacNumer_eq
#print axioms FR09.Orbit.Input.jacNumer_eq
#check FR09.Orbit.Input.jacError_eq
#print axioms FR09.Orbit.Input.jacError_eq
#check FR09.Orbit.Input.ready
#print axioms FR09.Orbit.Input.ready
#check FR09.Orbit.Input.covers
#print axioms FR09.Orbit.Input.covers
#check FR09.Orbit.etf77
#print axioms FR09.Orbit.etf77
#check FR09.Orbit.etf209
#print axioms FR09.Orbit.etf209
#check FR09.Orbit.etf253
#print axioms FR09.Orbit.etf253
#check FR09.Orbit.etf259
#print axioms FR09.Orbit.etf259
#check FR09.Orbit.etf185
#print axioms FR09.Orbit.etf185
#check FR09.Orbit.etf267
#print axioms FR09.Orbit.etf267
#check FR09.Census.interval
#print axioms FR09.Census.interval
#check FR09.Cert.square_zero
#print axioms FR09.Cert.square_zero
#check FR09.Cert.selected_bound
#print axioms FR09.Cert.selected_bound
#check FR09.Cert.square_secant
#print axioms FR09.Cert.square_secant
#check FR09.Cert.frame_of_square
#print axioms FR09.Cert.frame_of_square
#check FR09.Two.intersection
#print axioms FR09.Two.intersection
#check FR09.Two.rel_rev
#print axioms FR09.Two.rel_rev
#check FR09.Two.frame
#print axioms FR09.Two.frame
#check FR09.Two.solve
#print axioms FR09.Two.solve
#check FR09.Two.reflected
#print axioms FR09.Two.reflected
#check FR09.Two.Input.residue_eq
#print axioms FR09.Two.Input.residue_eq
#check FR09.Two.Input.jacNumer_eq
#print axioms FR09.Two.Input.jacNumer_eq
#check FR09.Two.Input.jacError_eq
#print axioms FR09.Two.Input.jacError_eq
#check FR09.Two.Input.ready
#print axioms FR09.Two.Input.ready
#check FR09.Two.of_input
#print axioms FR09.Two.of_input
#check FR09.Two.primes
#print axioms FR09.Two.primes
#check FR09.Two.verified
#print axioms FR09.Two.verified
#check FR09.Census.separate
#print axioms FR09.Census.separate
#check FR09.Census.extra
#print axioms FR09.Census.extra
#check FR09.Census.all_verified
#print axioms FR09.Census.all_verified
#check FR09.Two.etf4169
#print axioms FR09.Two.etf4169
#check FR09.Two.etf4213
#print axioms FR09.Two.etf4213
#check FR09.Two.etf4393
#print axioms FR09.Two.etf4393
#check FR09.Two.etf4429
#print axioms FR09.Two.etf4429
#check FR09.Two.etf4577
#print axioms FR09.Two.etf4577
#check FR09.Two.etf4601
#print axioms FR09.Two.etf4601
#check FR09.Two.etf4609
#print axioms FR09.Two.etf4609
#check FR09.Two.etf4661
#print axioms FR09.Two.etf4661
#check FR09.Two.etf4741
#print axioms FR09.Two.etf4741
#check FR09.Two.etf4757
#print axioms FR09.Two.etf4757
#check FR09.Two.etf4829
#print axioms FR09.Two.etf4829
#check FR09.Two.etf4841
#print axioms FR09.Two.etf4841
#check FR09.Two.etf4853
#print axioms FR09.Two.etf4853
#check FR09.Two.etf4873
#print axioms FR09.Two.etf4873
#check FR09.Two.etf4897
#print axioms FR09.Two.etf4897
#check FR09.Two.etf5029
#print axioms FR09.Two.etf5029
#check FR09.Two.etf5093
#print axioms FR09.Two.etf5093
#check FR09.Two.etf5129
#print axioms FR09.Two.etf5129
#check FR09.Two.etf5221
#print axioms FR09.Two.etf5221
#check FR09.Two.etf5269
#print axioms FR09.Two.etf5269
#check FR09.Two.etf5293
#print axioms FR09.Two.etf5293
#check FR09.Two.etf5357
#print axioms FR09.Two.etf5357
#check FR09.Two.etf5401
#print axioms FR09.Two.etf5401
#check FR09.Two.etf5461
#print axioms FR09.Two.etf5461
#check FR09.Two.etf5489
#print axioms FR09.Two.etf5489
#check FR09.Two.etf5533
#print axioms FR09.Two.etf5533
#check FR09.Two.etf5561
#print axioms FR09.Two.etf5561
#check FR09.Two.etf5609
#print axioms FR09.Two.etf5609
#check FR09.Two.etf5633
#print axioms FR09.Two.etf5633
#check FR09.Two.etf5753
#print axioms FR09.Two.etf5753
#check FR09.Two.etf5773
#print axioms FR09.Two.etf5773
#check FR09.Two.etf5893
#print axioms FR09.Two.etf5893
#check FR09.Two.etf5969
#print axioms FR09.Two.etf5969
#check FR09.Two.etf6017
#print axioms FR09.Two.etf6017
#check FR09.Two.etf6077
#print axioms FR09.Two.etf6077
#check FR09.Two.etf6157
#print axioms FR09.Two.etf6157
#check FR09.Two.etf6193
#print axioms FR09.Two.etf6193
#check FR09.Two.etf6233
#print axioms FR09.Two.etf6233
#check FR09.Two.etf6281
#print axioms FR09.Two.etf6281
#check FR09.Two.etf6313
#print axioms FR09.Two.etf6313
#check FR09.Two.etf6457
#print axioms FR09.Two.etf6457
#check FR09.Two.etf6493
#print axioms FR09.Two.etf6493
#check FR09.Two.etf6509
#print axioms FR09.Two.etf6509
#check FR09.Two.etf6533
#print axioms FR09.Two.etf6533
#check FR09.Two.etf6557
#print axioms FR09.Two.etf6557
#check FR09.Two.etf6677
#print axioms FR09.Two.etf6677
#check FR09.Two.etf6809
#print axioms FR09.Two.etf6809
#check FR09.Two.etf6901
#print axioms FR09.Two.etf6901
#check FR09.Two.etf6941
#print axioms FR09.Two.etf6941
#check FR09.Two.etf7009
#print axioms FR09.Two.etf7009
#check FR09.Two.etf7061
#print axioms FR09.Two.etf7061
#check FR09.Two.etf7073
#print axioms FR09.Two.etf7073
#check FR09.Two.etf7097
#print axioms FR09.Two.etf7097
#check FR09.Two.etf7117
#print axioms FR09.Two.etf7117
#check FR09.Two.etf7153
#print axioms FR09.Two.etf7153
#check FR09.Two.etf7169
#print axioms FR09.Two.etf7169
#check FR09.Two.etf7181
#print axioms FR09.Two.etf7181
#check FR09.Two.etf7249
#print axioms FR09.Two.etf7249
#check FR09.Two.etf7313
#print axioms FR09.Two.etf7313
#check FR09.Two.etf7493
#print axioms FR09.Two.etf7493
#check FR09.Two.etf7513
#print axioms FR09.Two.etf7513
#check FR09.Two.etf7601
#print axioms FR09.Two.etf7601
#check FR09.Two.etf7613
#print axioms FR09.Two.etf7613
#check FR09.Two.etf7661
#print axioms FR09.Two.etf7661
#check FR09.Two.etf7697
#print axioms FR09.Two.etf7697
#check FR09.Two.etf7729
#print axioms FR09.Two.etf7729
#check FR09.Two.etf7849
#print axioms FR09.Two.etf7849
#check FR09.Two.etf7981
#print axioms FR09.Two.etf7981
#check FR09.Two.etf7997
#print axioms FR09.Two.etf7997
#check FR09.Two.etf8129
#print axioms FR09.Two.etf8129
#check FR09.Two.etf8173
#print axioms FR09.Two.etf8173
#check FR09.inner_column
#print axioms FR09.inner_column
#check FR09.operator_column
#print axioms FR09.operator_column
#check FR09.vector_iff_matrix
#print axioms FR09.vector_iff_matrix
#check FR09.vectors_iff
#print axioms FR09.vectors_iff
#check FR09.vectors_iff_conference
#print axioms FR09.vectors_iff_conference
#check FR09.conjecture_iff_vectors
#print axioms FR09.conjecture_iff_vectors
#check FR09.forbidden_multiplier
#print axioms FR09.forbidden_multiplier
#check FR09.Cert.Reduction.jacobian_entry
#print axioms FR09.Cert.Reduction.jacobian_entry
#check FR09.Cert.Reduction.frame_of_zero
#print axioms FR09.Cert.Reduction.frame_of_zero
#check FR09.Cert.Reduction.secant
#print axioms FR09.Cert.Reduction.secant
#check FR09.Cert.zero_of_reduced_gram
#print axioms FR09.Cert.zero_of_reduced_gram
#check FR09.Cert.frame_of_reduced_gram_certificate
#print axioms FR09.Cert.frame_of_reduced_gram_certificate
#check FR09.Cert.frame_of_reduced_grid
#print axioms FR09.Cert.frame_of_reduced_grid
#check FR09.Census.mem_mask
#print axioms FR09.Census.mem_mask
#check FR09.Census.complete_mask
#print axioms FR09.Census.complete_mask
#check FR09.Census.split_range
#print axioms FR09.Census.split_range
#check FR09.Census.up_to_8192_iff
#print axioms FR09.Census.up_to_8192_iff
#check FR09.Census.vector_interval
#print axioms FR09.Census.vector_interval
#check FR09.Census.vector_list
#print axioms FR09.Census.vector_list
#check FR09.remaining_cases
#print axioms FR09.remaining_cases
#check FR09.Cross.tag_neg
#print axioms FR09.Cross.tag_neg
#check FR09.Cross.intersection
#print axioms FR09.Cross.intersection
#check FR09.Cross.frame
#print axioms FR09.Cross.frame
#check FR09.Cross.count_symm
#print axioms FR09.Cross.count_symm
#check FR09.Cross.weight_symm
#print axioms FR09.Cross.weight_symm
#check FR09.Cross.reflected
#print axioms FR09.Cross.reflected
#check FR09.Cross.covers
#print axioms FR09.Cross.covers
#check FR09.Cross.solve
#print axioms FR09.Cross.solve
#check FR09.Cross.Input.residue_eq
#print axioms FR09.Cross.Input.residue_eq
#check FR09.Cross.Input.jacNumer_eq
#print axioms FR09.Cross.Input.jacNumer_eq
#check FR09.Cross.Input.jacError_eq
#print axioms FR09.Cross.Input.jacError_eq
#check FR09.Cross.Input.ready
#print axioms FR09.Cross.Input.ready
#check FR09.Cross.of_input
#print axioms FR09.Cross.of_input
#check FR09.Cross.passed
#print axioms FR09.Cross.passed
#check FR09.Cross.verified
#print axioms FR09.Cross.verified
#check FR09.Orbit.etf377
#print axioms FR09.Orbit.etf377
#check FR09.Orbit.etf483
#print axioms FR09.Orbit.etf483
#check FR09.Census.known_frame
#print axioms FR09.Census.known_frame
#check FR09.Census.valid_mask
#print axioms FR09.Census.valid_mask
#check FR09.Census.included
#print axioms FR09.Census.included
#check FR09.Census.final_list
#print axioms FR09.Census.final_list
#check FR09.Census.extended_interval
#print axioms FR09.Census.extended_interval
#check FR09.Census.extended_vectors
#print axioms FR09.Census.extended_vectors
#check FR09.Census.catalogue_vectors
#print axioms FR09.Census.catalogue_vectors
#check FR09.Census.residual_count
#print axioms FR09.Census.residual_count
#check FR09.Census.extended_iff
#print axioms FR09.Census.extended_iff
#check FR09.Cross.etf291
#print axioms FR09.Cross.etf291
#check FR09.Cross.etf299
#print axioms FR09.Cross.etf299
#check FR09.Cross.etf305
#print axioms FR09.Cross.etf305
#check FR09.Cross.etf323
#print axioms FR09.Cross.etf323
#check FR09.Cross.etf325
#print axioms FR09.Cross.etf325
#check FR09.Cross.etf341
#print axioms FR09.Cross.etf341
#check FR09.Cross.etf363
#print axioms FR09.Cross.etf363
#check FR09.Cross.etf371
#print axioms FR09.Cross.etf371
#check FR09.Cross.etf425
#print axioms FR09.Cross.etf425
#check FR09.Cross.etf437
#print axioms FR09.Cross.etf437
#check FR09.Cross.etf445
#print axioms FR09.Cross.etf445
#check FR09.Cross.etf451
#print axioms FR09.Cross.etf451
#check FR09.Cross.etf473
#print axioms FR09.Cross.etf473
#check FR09.Cross.etf485
#print axioms FR09.Cross.etf485
#check FR09.Cross.etf493
#print axioms FR09.Cross.etf493
#check FR09.Cross.etf519
#print axioms FR09.Cross.etf519
#check FR09.Cross.etf539
#print axioms FR09.Cross.etf539
#check FR09.Cross.etf545
#print axioms FR09.Cross.etf545
#check FR09.Cross.etf551
#print axioms FR09.Cross.etf551
#check FR09.Cross.etf579
#print axioms FR09.Cross.etf579
#check FR09.Cross.etf583
#print axioms FR09.Cross.etf583
#check FR09.Cross.etf589
#print axioms FR09.Cross.etf589
#check FR09.Cross.etf605
#print axioms FR09.Cross.etf605
#check FR09.Cross.etf667
#print axioms FR09.Cross.etf667
#check FR09.Cross.etf679
#print axioms FR09.Cross.etf679
#check FR09.Cross.etf699
#print axioms FR09.Cross.etf699
#check FR09.Cross.etf707
#print axioms FR09.Cross.etf707
#check FR09.Cross.etf713
#print axioms FR09.Cross.etf713
#check FR09.Cross.etf723
#print axioms FR09.Cross.etf723
#check FR09.Cross.etf731
#print axioms FR09.Cross.etf731
#check FR09.Cross.etf737
#print axioms FR09.Cross.etf737
#check FR09.Cross.etf763
#print axioms FR09.Cross.etf763
#check FR09.Cross.etf771
#print axioms FR09.Cross.etf771
#check FR09.Cross.etf779
#print axioms FR09.Cross.etf779
#check FR09.Cross.etf781
#print axioms FR09.Cross.etf781
#check FR09.Cross.etf785
#print axioms FR09.Cross.etf785
#check FR09.Cross.etf791
#print axioms FR09.Cross.etf791
#check FR09.Cross.etf803
#print axioms FR09.Cross.etf803
#check FR09.Cross.etf843
#print axioms FR09.Cross.etf843
#check FR09.Cross.etf845
#print axioms FR09.Cross.etf845
#check FR09.Cross.etf851
#print axioms FR09.Cross.etf851
#check FR09.Cross.etf865
#print axioms FR09.Cross.etf865
#check FR09.Cross.etf869
#print axioms FR09.Cross.etf869
#check FR09.Cross.etf899
#print axioms FR09.Cross.etf899
#check FR09.Cross.etf905
#print axioms FR09.Cross.etf905
#check FR09.Cross.etf913
#print axioms FR09.Cross.etf913
#check FR09.Cross.etf943
#print axioms FR09.Cross.etf943
#check FR09.Cross.etf965
#print axioms FR09.Cross.etf965
#check FR09.Cross.etf979
#print axioms FR09.Cross.etf979
#check FR09.Cross.etf985
#print axioms FR09.Cross.etf985
#check FR09.Cross.etf989
#print axioms FR09.Cross.etf989
#check FR09.Cross.etf1003
#print axioms FR09.Cross.etf1003
#check FR09.Cross.etf1011
#print axioms FR09.Cross.etf1011
#check FR09.Cross.etf1025
#print axioms FR09.Cross.etf1025
#check FR09.Cross.etf1043
#print axioms FR09.Cross.etf1043
#check FR09.Cross.etf1059
#print axioms FR09.Cross.etf1059
#check FR09.Cross.etf1067
#print axioms FR09.Cross.etf1067
#check FR09.Cross.etf1073
#print axioms FR09.Cross.etf1073
#check FR09.Cross.etf1083
#print axioms FR09.Cross.etf1083
#check FR09.Cross.etf1133
#print axioms FR09.Cross.etf1133
#check FR09.Cross.etf1139
#print axioms FR09.Cross.etf1139
#check FR09.Cross.etf1145
#print axioms FR09.Cross.etf1145
#check FR09.Cross.etf1159
#print axioms FR09.Cross.etf1159
#check FR09.Cross.etf1161
#print axioms FR09.Cross.etf1161
#check FR09.Cross.etf1165
#print axioms FR09.Cross.etf1165
#check FR09.Cross.etf1177
#print axioms FR09.Cross.etf1177
#check FR09.Cross.etf1203
#print axioms FR09.Cross.etf1203
#check FR09.Cross.etf1205
#print axioms FR09.Cross.etf1205
#check FR09.Cross.etf1207
#print axioms FR09.Cross.etf1207
#check FR09.Cross.etf1211
#print axioms FR09.Cross.etf1211
#check FR09.Cross.etf1227
#print axioms FR09.Cross.etf1227
#check FR09.Cross.etf1243
#print axioms FR09.Cross.etf1243
#check FR09.Cross.etf1267
#print axioms FR09.Cross.etf1267
#check FR09.Cross.etf1271
#print axioms FR09.Cross.etf1271
#check FR09.Cross.etf1285
#print axioms FR09.Cross.etf1285
#check FR09.Cross.etf1299
#print axioms FR09.Cross.etf1299
#check FR09.Cross.etf1333
#print axioms FR09.Cross.etf1333
#check FR09.Cross.etf1351
#print axioms FR09.Cross.etf1351
#check FR09.Cross.etf1363
#print axioms FR09.Cross.etf1363
#check FR09.Cross.etf1379
#print axioms FR09.Cross.etf1379
#check FR09.Cross.etf1385
#print axioms FR09.Cross.etf1385
#check FR09.Cross.etf1387
#print axioms FR09.Cross.etf1387
#check FR09.Cross.etf1397
#print axioms FR09.Cross.etf1397
#check FR09.Cross.etf1403
#print axioms FR09.Cross.etf1403
#check FR09.Cross.etf1411
#print axioms FR09.Cross.etf1411
#check FR09.Cross.etf1441
#print axioms FR09.Cross.etf1441
#check FR09.Cross.etf1445
#print axioms FR09.Cross.etf1445
#check FR09.Cross.etf1457
#print axioms FR09.Cross.etf1457
#check FR09.Cross.etf1465
#print axioms FR09.Cross.etf1465
#check FR09.Cross.etf1507
#print axioms FR09.Cross.etf1507
#check FR09.Cross.etf1517
#print axioms FR09.Cross.etf1517
#check FR09.Cross.etf1527
#print axioms FR09.Cross.etf1527
#check FR09.Cross.etf1529
#print axioms FR09.Cross.etf1529
#check FR09.Cross.etf1537
#print axioms FR09.Cross.etf1537
#check FR09.Cross.etf1541
#print axioms FR09.Cross.etf1541
#check FR09.Cross.etf1565
#print axioms FR09.Cross.etf1565
#check FR09.Cross.etf1587
#print axioms FR09.Cross.etf1587
#check FR09.Cross.etf1603
#print axioms FR09.Cross.etf1603
#check FR09.Cross.etf1633
#print axioms FR09.Cross.etf1633
#check FR09.Cross.etf1639
#print axioms FR09.Cross.etf1639
#check FR09.Cross.etf1643
#print axioms FR09.Cross.etf1643
#check FR09.Cross.etf1661
#print axioms FR09.Cross.etf1661
#check FR09.Cross.etf1671
#print axioms FR09.Cross.etf1671
#check FR09.Cross.etf1685
#print axioms FR09.Cross.etf1685
#check FR09.Cross.etf1691
#print axioms FR09.Cross.etf1691
#check FR09.Cross.etf1711
#print axioms FR09.Cross.etf1711
#check FR09.Cross.etf1739
#print axioms FR09.Cross.etf1739
#check FR09.Cross.etf1745
#print axioms FR09.Cross.etf1745
#check FR09.Cross.etf1751
#print axioms FR09.Cross.etf1751
#check FR09.Cross.etf1763
#print axioms FR09.Cross.etf1763
#check FR09.Cross.etf1793
#print axioms FR09.Cross.etf1793
#check FR09.Cross.etf1799
#print axioms FR09.Cross.etf1799
#check FR09.Cross.etf1803
#print axioms FR09.Cross.etf1803
#check FR09.Cross.etf1817
#print axioms FR09.Cross.etf1817
#check FR09.Cross.etf1829
#print axioms FR09.Cross.etf1829
#check FR09.Cross.etf1843
#print axioms FR09.Cross.etf1843
#check FR09.Cross.etf1865
#print axioms FR09.Cross.etf1865
#check FR09.Cross.etf1883
#print axioms FR09.Cross.etf1883
#check FR09.Cross.etf1891
#print axioms FR09.Cross.etf1891
#check FR09.Cross.etf1903
#print axioms FR09.Cross.etf1903
#check FR09.Cross.etf1909
#print axioms FR09.Cross.etf1909
#check FR09.Cross.etf1923
#print axioms FR09.Cross.etf1923
#check FR09.Cross.etf1961
#print axioms FR09.Cross.etf1961
#check FR09.Cross.etf1969
#print axioms FR09.Cross.etf1969
#check FR09.Cross.etf1985
#print axioms FR09.Cross.etf1985
#check FR09.Cross.etf1991
#print axioms FR09.Cross.etf1991
#check FR09.Cross.etf2005
#print axioms FR09.Cross.etf2005
#check FR09.Cross.etf2019
#print axioms FR09.Cross.etf2019
#check FR09.Cross.etf2021
#print axioms FR09.Cross.etf2021
#check FR09.Cross.etf2023
#print axioms FR09.Cross.etf2023
#check FR09.Cross.etf2031
#print axioms FR09.Cross.etf2031
#check FR09.Cross.etf2045
#print axioms FR09.Cross.etf2045
#check FR09.Cross.etf2051
#print axioms FR09.Cross.etf2051
#check FR09.Cross.etf2059
#print axioms FR09.Cross.etf2059
#check FR09.Cross.etf2071
#print axioms FR09.Cross.etf2071
#check FR09.Cross.etf2105
#print axioms FR09.Cross.etf2105
#check FR09.Cross.etf2107
#print axioms FR09.Cross.etf2107
#check FR09.Cross.etf2123
#print axioms FR09.Cross.etf2123
#check FR09.Cross.etf2147
#print axioms FR09.Cross.etf2147
#check FR09.Cross.etf2159
#print axioms FR09.Cross.etf2159
#check FR09.Cross.etf2165
#print axioms FR09.Cross.etf2165
#check FR09.Cross.etf2167
#print axioms FR09.Cross.etf2167
#check FR09.Cross.etf2189
#print axioms FR09.Cross.etf2189
#check FR09.Cross.etf2219
#print axioms FR09.Cross.etf2219
#check FR09.Cross.etf2227
#print axioms FR09.Cross.etf2227
#check FR09.Cross.etf2231
#print axioms FR09.Cross.etf2231
#check FR09.Cross.etf2263
#print axioms FR09.Cross.etf2263
#check FR09.Cross.etf2279
#print axioms FR09.Cross.etf2279
#check FR09.Cross.etf2283
#print axioms FR09.Cross.etf2283
#check FR09.Cross.etf2285
#print axioms FR09.Cross.etf2285
#check FR09.Cross.etf2291
#print axioms FR09.Cross.etf2291
#check FR09.Cross.etf2305
#print axioms FR09.Cross.etf2305
#check FR09.Cross.etf2307
#print axioms FR09.Cross.etf2307
#check FR09.Cross.etf2321
#print axioms FR09.Cross.etf2321
#check FR09.Cross.etf2323
#print axioms FR09.Cross.etf2323
#check FR09.Cross.etf2359
#print axioms FR09.Cross.etf2359
#check FR09.Cross.etf2363
#print axioms FR09.Cross.etf2363
#check FR09.Cross.etf2369
#print axioms FR09.Cross.etf2369
#check FR09.Cross.etf2391
#print axioms FR09.Cross.etf2391
#check FR09.Cross.etf2403
#print axioms FR09.Cross.etf2403
#check FR09.Cross.etf2419
#print axioms FR09.Cross.etf2419
#check FR09.Cross.etf2427
#print axioms FR09.Cross.etf2427
#check FR09.Cross.etf2443
#print axioms FR09.Cross.etf2443
#check FR09.Cross.etf2453
#print axioms FR09.Cross.etf2453
#check FR09.Cross.etf2461
#print axioms FR09.Cross.etf2461
#check FR09.Cross.etf2471
#print axioms FR09.Cross.etf2471
#check FR09.Cross.etf2491
#print axioms FR09.Cross.etf2491
#check FR09.Cross.etf2501
#print axioms FR09.Cross.etf2501
#check FR09.Cross.etf2507
#print axioms FR09.Cross.etf2507
#check FR09.Cross.etf2523
#print axioms FR09.Cross.etf2523
#check FR09.Cross.etf2537
#print axioms FR09.Cross.etf2537
#check FR09.Cross.etf2545
#print axioms FR09.Cross.etf2545
#check FR09.Cross.etf2563
#print axioms FR09.Cross.etf2563
#check FR09.Cross.etf2571
#print axioms FR09.Cross.etf2571
#check FR09.Cross.etf2597
#print axioms FR09.Cross.etf2597
#check FR09.Cross.etf2603
#print axioms FR09.Cross.etf2603
#check FR09.Cross.etf2611
#print axioms FR09.Cross.etf2611
#check FR09.Cross.etf2627
#print axioms FR09.Cross.etf2627
#check FR09.Cross.etf2629
#print axioms FR09.Cross.etf2629
#check FR09.Cross.etf2643
#print axioms FR09.Cross.etf2643
#check FR09.Cross.etf2645
#print axioms FR09.Cross.etf2645
#check FR09.Cross.etf2651
#print axioms FR09.Cross.etf2651
#check FR09.Cross.etf2701
#print axioms FR09.Cross.etf2701
#check FR09.Cross.etf2705
#print axioms FR09.Cross.etf2705
#check FR09.Cross.etf2723
#print axioms FR09.Cross.etf2723
#check FR09.Cross.etf2747
#print axioms FR09.Cross.etf2747
#check FR09.Cross.etf2759
#print axioms FR09.Cross.etf2759
#check FR09.Cross.etf2771
#print axioms FR09.Cross.etf2771
#check FR09.Cross.etf2773
#print axioms FR09.Cross.etf2773
#check FR09.Cross.etf2807
#print axioms FR09.Cross.etf2807
#check FR09.Cross.etf2811
#print axioms FR09.Cross.etf2811
#check FR09.Cross.etf2823
#print axioms FR09.Cross.etf2823
#check FR09.Cross.etf2831
#print axioms FR09.Cross.etf2831
#check FR09.Cross.etf2839
#print axioms FR09.Cross.etf2839
#check FR09.Cross.etf2863
#print axioms FR09.Cross.etf2863
#check FR09.Cross.etf2867
#print axioms FR09.Cross.etf2867
#check FR09.Cross.etf2881
#print axioms FR09.Cross.etf2881
#check FR09.Cross.etf2883
#print axioms FR09.Cross.etf2883
#check FR09.Cross.etf2885
#print axioms FR09.Cross.etf2885
#check FR09.Cross.etf2891
#print axioms FR09.Cross.etf2891
#check FR09.Cross.etf2893
#print axioms FR09.Cross.etf2893
#check FR09.Cross.etf2921
#print axioms FR09.Cross.etf2921
#check FR09.Cross.etf2947
#print axioms FR09.Cross.etf2947
#check FR09.Cross.etf2965
#print axioms FR09.Cross.etf2965
#check FR09.Cross.etf2981
#print axioms FR09.Cross.etf2981
#check FR09.Cross.etf2983
#print axioms FR09.Cross.etf2983
#check FR09.Cross.etf2987
#print axioms FR09.Cross.etf2987
#check FR09.Cross.etf2989
#print axioms FR09.Cross.etf2989
#check FR09.Cross.etf2993
#print axioms FR09.Cross.etf2993
#check FR09.Cross.etf3005
#print axioms FR09.Cross.etf3005
#check FR09.Cross.etf3013
#print axioms FR09.Cross.etf3013
#check FR09.Cross.etf3031
#print axioms FR09.Cross.etf3031
#check FR09.Cross.etf3043
#print axioms FR09.Cross.etf3043
#check FR09.Cross.etf3053
#print axioms FR09.Cross.etf3053
#check FR09.Cross.etf3065
#print axioms FR09.Cross.etf3065
#check FR09.Cross.etf3085
#print axioms FR09.Cross.etf3085
#check FR09.Cross.etf3091
#print axioms FR09.Cross.etf3091
#check FR09.Cross.etf3103
#print axioms FR09.Cross.etf3103
#check FR09.Cross.etf3113
#print axioms FR09.Cross.etf3113
#check FR09.Cross.etf3127
#print axioms FR09.Cross.etf3127
#check FR09.Cross.etf3131
#print axioms FR09.Cross.etf3131
#check FR09.Cross.etf3147
#print axioms FR09.Cross.etf3147
#check FR09.Cross.etf3149
#print axioms FR09.Cross.etf3149
#check FR09.Cross.etf3179
#print axioms FR09.Cross.etf3179
#check FR09.Cross.etf3183
#print axioms FR09.Cross.etf3183
#check FR09.Cross.etf3197
#print axioms FR09.Cross.etf3197
#check FR09.Cross.etf3205
#print axioms FR09.Cross.etf3205
#check FR09.Cross.etf3207
#print axioms FR09.Cross.etf3207
#check FR09.Cross.etf3223
#print axioms FR09.Cross.etf3223
#check FR09.Cross.etf3227
#print axioms FR09.Cross.etf3227
#check FR09.Cross.etf3233
#print axioms FR09.Cross.etf3233
#check FR09.Cross.etf3267
#print axioms FR09.Cross.etf3267
#check FR09.Cross.etf3279
#print axioms FR09.Cross.etf3279
#check FR09.Cross.etf3283
#print axioms FR09.Cross.etf3283
#check FR09.Cross.etf3287
#print axioms FR09.Cross.etf3287
#check FR09.Cross.etf3305
#print axioms FR09.Cross.etf3305
#check FR09.Cross.etf3365
#print axioms FR09.Cross.etf3365
#check FR09.Cross.etf3377
#print axioms FR09.Cross.etf3377
#check FR09.Cross.etf3383
#print axioms FR09.Cross.etf3383
#check FR09.Cross.etf3385
#print axioms FR09.Cross.etf3385
#check FR09.Cross.etf3387
#print axioms FR09.Cross.etf3387
#check FR09.Cross.etf3427
#print axioms FR09.Cross.etf3427
#check FR09.Cross.etf3431
#print axioms FR09.Cross.etf3431
#check FR09.Cross.etf3443
#print axioms FR09.Cross.etf3443
#check FR09.Cross.etf3473
#print axioms FR09.Cross.etf3473
#check FR09.Cross.etf3479
#print axioms FR09.Cross.etf3479
#check FR09.Cross.etf3483
#print axioms FR09.Cross.etf3483
#check FR09.Cross.etf3487
#print axioms FR09.Cross.etf3487
#check FR09.Cross.etf3503
#print axioms FR09.Cross.etf3503
#check FR09.Cross.etf3505
#print axioms FR09.Cross.etf3505
#check FR09.Cross.etf3543
#print axioms FR09.Cross.etf3543
#check FR09.Cross.etf3545
#print axioms FR09.Cross.etf3545
#check FR09.Cross.etf3563
#print axioms FR09.Cross.etf3563
#check FR09.Cross.etf3569
#print axioms FR09.Cross.etf3569
#check FR09.Cross.etf3579
#print axioms FR09.Cross.etf3579
#check FR09.Cross.etf3587
#print axioms FR09.Cross.etf3587
#check FR09.Cross.etf3599
#print axioms FR09.Cross.etf3599
#check FR09.Cross.etf3603
#print axioms FR09.Cross.etf3603
#check FR09.Cross.etf3611
#print axioms FR09.Cross.etf3611
#check FR09.Cross.etf3639
#print axioms FR09.Cross.etf3639
#check FR09.Cross.etf3641
#print axioms FR09.Cross.etf3641
#check FR09.Cross.etf3651
#print axioms FR09.Cross.etf3651
#check FR09.Cross.etf3665
#print axioms FR09.Cross.etf3665
#check FR09.Cross.etf3683
#print axioms FR09.Cross.etf3683
#check FR09.Cross.etf3687
#print axioms FR09.Cross.etf3687
#check FR09.Cross.etf3699
#print axioms FR09.Cross.etf3699
#check FR09.Cross.etf3703
#print axioms FR09.Cross.etf3703
#check FR09.Cross.etf3707
#print axioms FR09.Cross.etf3707
#check FR09.Cross.etf3713
#print axioms FR09.Cross.etf3713
#check FR09.Cross.etf3747
#print axioms FR09.Cross.etf3747
#check FR09.Cross.etf3749
#print axioms FR09.Cross.etf3749
#check FR09.Cross.etf3751
#print axioms FR09.Cross.etf3751
#check FR09.Cross.etf3763
#print axioms FR09.Cross.etf3763
#check FR09.Cross.etf3773
#print axioms FR09.Cross.etf3773
#check FR09.Cross.etf3785
#print axioms FR09.Cross.etf3785
#check FR09.Cross.etf3799
#print axioms FR09.Cross.etf3799
#check FR09.Cross.etf3805
#print axioms FR09.Cross.etf3805
#check FR09.Cross.etf3817
#print axioms FR09.Cross.etf3817
#check FR09.Cross.etf3827
#print axioms FR09.Cross.etf3827
#check FR09.Cross.etf3831
#print axioms FR09.Cross.etf3831
#check FR09.Cross.etf3845
#print axioms FR09.Cross.etf3845
#check FR09.Cross.etf3865
#print axioms FR09.Cross.etf3865
#check FR09.Cross.etf3867
#print axioms FR09.Cross.etf3867
#check FR09.Cross.etf3869
#print axioms FR09.Cross.etf3869
#check FR09.Cross.etf3883
#print axioms FR09.Cross.etf3883
#check FR09.Cross.etf3891
#print axioms FR09.Cross.etf3891
#check FR09.Cross.etf3899
#print axioms FR09.Cross.etf3899
#check FR09.Cross.etf3901
#print axioms FR09.Cross.etf3901
#check FR09.Cross.etf3949
#print axioms FR09.Cross.etf3949
#check FR09.Cross.etf3953
#print axioms FR09.Cross.etf3953
#check FR09.Cross.etf3963
#print axioms FR09.Cross.etf3963
#check FR09.Cross.etf3971
#print axioms FR09.Cross.etf3971
#check FR09.Cross.etf3979
#print axioms FR09.Cross.etf3979
#check FR09.Cross.etf3983
#print axioms FR09.Cross.etf3983
#check FR09.Cross.etf3985
#print axioms FR09.Cross.etf3985
#check FR09.Cross.etf4037
#print axioms FR09.Cross.etf4037
#check FR09.Cross.etf4039
#print axioms FR09.Cross.etf4039
#check FR09.Cross.etf4063
#print axioms FR09.Cross.etf4063
#check FR09.Cross.etf4067
#print axioms FR09.Cross.etf4067
#check FR09.Cross.etf4083
#print axioms FR09.Cross.etf4083
#check FR09.Cross.etf4087
#print axioms FR09.Cross.etf4087
#check FR09.Cross.etf4103
#print axioms FR09.Cross.etf4103
#check FR09.Cross.etf4131
#print axioms FR09.Cross.etf4131
#check FR09.Cross.etf4143
#print axioms FR09.Cross.etf4143
#check FR09.Cross.etf4145
#print axioms FR09.Cross.etf4145
#check FR09.Cross.etf4151
#print axioms FR09.Cross.etf4151
#check FR09.Cross.etf4163
#print axioms FR09.Cross.etf4163
#check FR09.Cross.etf4171
#print axioms FR09.Cross.etf4171
#check FR09.Cross.etf4183
#print axioms FR09.Cross.etf4183
#check FR09.Cross.etf4187
#print axioms FR09.Cross.etf4187
#check FR09.Cross.etf4205
#print axioms FR09.Cross.etf4205
#check FR09.Cross.etf4227
#print axioms FR09.Cross.etf4227
#check FR09.Cross.etf4239
#print axioms FR09.Cross.etf4239
#check FR09.Cross.etf4247
#print axioms FR09.Cross.etf4247
#check FR09.Cross.etf4265
#print axioms FR09.Cross.etf4265
#check FR09.Cross.etf4267
#print axioms FR09.Cross.etf4267
#check FR09.Cross.etf4279
#print axioms FR09.Cross.etf4279
#check FR09.Cross.etf4285
#print axioms FR09.Cross.etf4285
#check FR09.Cross.etf4307
#print axioms FR09.Cross.etf4307
#check FR09.Cross.etf4319
#print axioms FR09.Cross.etf4319
#check FR09.Cross.etf4331
#print axioms FR09.Cross.etf4331
#check FR09.Cross.etf4343
#print axioms FR09.Cross.etf4343
#check FR09.Cross.etf4379
#print axioms FR09.Cross.etf4379
#check FR09.Cross.etf4385
#print axioms FR09.Cross.etf4385
#check FR09.Cross.etf4399
#print axioms FR09.Cross.etf4399
#check FR09.Cross.etf4405
#print axioms FR09.Cross.etf4405
#check FR09.Cross.etf4427
#print axioms FR09.Cross.etf4427
#check FR09.Cross.etf4439
#print axioms FR09.Cross.etf4439
#check FR09.Cross.etf4443
#print axioms FR09.Cross.etf4443
#check FR09.Cross.etf4453
#print axioms FR09.Cross.etf4453
#check FR09.Cross.etf4499
#print axioms FR09.Cross.etf4499
#check FR09.Cross.etf4531
#print axioms FR09.Cross.etf4531
#check FR09.Cross.etf4559
#print axioms FR09.Cross.etf4559
#check FR09.Cross.etf4571
#print axioms FR09.Cross.etf4571
#check FR09.Cross.etf4619
#print axioms FR09.Cross.etf4619
#check FR09.Cross.etf4627
#print axioms FR09.Cross.etf4627
#check FR09.Cross.etf4631
#print axioms FR09.Cross.etf4631
#check FR09.Cross.etf4645
#print axioms FR09.Cross.etf4645
#check FR09.Cross.etf4659
#print axioms FR09.Cross.etf4659
#check FR09.Cross.etf4685
#print axioms FR09.Cross.etf4685
#check FR09.Cross.etf4727
#print axioms FR09.Cross.etf4727
#check FR09.Cross.etf4739
#print axioms FR09.Cross.etf4739
#check FR09.Cross.etf4747
#print axioms FR09.Cross.etf4747
#check FR09.Cross.etf4753
#print axioms FR09.Cross.etf4753
#check FR09.Cross.etf4763
#print axioms FR09.Cross.etf4763
#check FR09.Cross.etf4765
#print axioms FR09.Cross.etf4765
#check FR09.Cross.etf4779
#print axioms FR09.Cross.etf4779
#check FR09.Cross.etf4791
#print axioms FR09.Cross.etf4791
#check FR09.Cross.etf4803
#print axioms FR09.Cross.etf4803
#check FR09.Cross.etf4811
#print axioms FR09.Cross.etf4811
#check FR09.Cross.etf4819
#print axioms FR09.Cross.etf4819
#check FR09.Cross.etf4827
#print axioms FR09.Cross.etf4827
#check FR09.Cross.etf4843
#print axioms FR09.Cross.etf4843
#check FR09.Cross.etf4859
#print axioms FR09.Cross.etf4859
#check FR09.Cross.etf4883
#print axioms FR09.Cross.etf4883
#check FR09.Cross.etf4907
#print axioms FR09.Cross.etf4907
#check FR09.Cross.etf4911
#print axioms FR09.Cross.etf4911
#check FR09.Cross.etf4939
#print axioms FR09.Cross.etf4939
#check FR09.Cross.etf4963
#print axioms FR09.Cross.etf4963
#check FR09.Cross.etf4985
#print axioms FR09.Cross.etf4985
#check FR09.Cross.etf5027
#print axioms FR09.Cross.etf5027
#check FR09.Cross.etf5045
#print axioms FR09.Cross.etf5045
#check FR09.Cross.etf5065
#print axioms FR09.Cross.etf5065
#check FR09.Cross.etf5105
#print axioms FR09.Cross.etf5105
#check FR09.Cross.etf5111
#print axioms FR09.Cross.etf5111
#check FR09.Cross.etf5123
#print axioms FR09.Cross.etf5123
#check FR09.Cross.etf5131
#print axioms FR09.Cross.etf5131
#check FR09.Cross.etf5141
#print axioms FR09.Cross.etf5141
#check FR09.Cross.etf5163
#print axioms FR09.Cross.etf5163
#check FR09.Cross.etf5165
#print axioms FR09.Cross.etf5165
#check FR09.Cross.etf5191
#print axioms FR09.Cross.etf5191
#check FR09.Cross.etf5199
#print axioms FR09.Cross.etf5199
#check FR09.Cross.etf5203
#print axioms FR09.Cross.etf5203
#check FR09.Cross.etf5211
#print axioms FR09.Cross.etf5211
#check FR09.Cross.etf5223
#print axioms FR09.Cross.etf5223
#check FR09.Cross.etf5245
#print axioms FR09.Cross.etf5245
#check FR09.Cross.etf5259
#print axioms FR09.Cross.etf5259
#check FR09.Cross.etf5263
#print axioms FR09.Cross.etf5263
#check FR09.Cross.etf5267
#print axioms FR09.Cross.etf5267
#check FR09.Cross.etf5331
#print axioms FR09.Cross.etf5331
#check FR09.Cross.etf5339
#print axioms FR09.Cross.etf5339
#check FR09.Cross.etf5345
#print axioms FR09.Cross.etf5345
#check FR09.Cross.etf5353
#print axioms FR09.Cross.etf5353
#check FR09.Cross.etf5359
#print axioms FR09.Cross.etf5359
#check FR09.Cross.etf5363
#print axioms FR09.Cross.etf5363
#check FR09.Cross.etf5383
#print axioms FR09.Cross.etf5383
#check FR09.Cross.etf5403
#print axioms FR09.Cross.etf5403
#check FR09.Cross.etf5411
#print axioms FR09.Cross.etf5411
#check FR09.Cross.etf5429
#print axioms FR09.Cross.etf5429
#check FR09.Cross.etf5459
#print axioms FR09.Cross.etf5459
#check FR09.Cross.etf5465
#print axioms FR09.Cross.etf5465
#check FR09.Cross.etf5485
#print axioms FR09.Cross.etf5485
#check FR09.Cross.etf5491
#print axioms FR09.Cross.etf5491
#check FR09.Cross.etf5539
#print axioms FR09.Cross.etf5539
#check FR09.Cross.etf5543
#print axioms FR09.Cross.etf5543
#check FR09.Cross.etf5545
#print axioms FR09.Cross.etf5545
#check FR09.Cross.etf5579
#print axioms FR09.Cross.etf5579
#check FR09.Cross.etf5585
#print axioms FR09.Cross.etf5585
#check FR09.Cross.etf5611
#print axioms FR09.Cross.etf5611
#check FR09.Cross.etf5619
#print axioms FR09.Cross.etf5619
#check FR09.Cross.etf5645
#print axioms FR09.Cross.etf5645
#check FR09.Cross.etf5663
#print axioms FR09.Cross.etf5663
#check FR09.Cross.etf5667
#print axioms FR09.Cross.etf5667
#check FR09.Cross.etf5671
#print axioms FR09.Cross.etf5671
#check FR09.Cross.etf5723
#print axioms FR09.Cross.etf5723
#check FR09.Cross.etf5731
#print axioms FR09.Cross.etf5731
#check FR09.Cross.etf5739
#print axioms FR09.Cross.etf5739
#check FR09.Cross.etf5747
#print axioms FR09.Cross.etf5747
#check FR09.Cross.etf5765
#print axioms FR09.Cross.etf5765
#check FR09.Cross.etf5767
#print axioms FR09.Cross.etf5767
#check FR09.Cross.etf5771
#print axioms FR09.Cross.etf5771
#check FR09.Cross.etf5803
#print axioms FR09.Cross.etf5803
#check FR09.Cross.etf5819
#print axioms FR09.Cross.etf5819
#check FR09.Cross.etf5847
#print axioms FR09.Cross.etf5847
#check FR09.Cross.etf5891
#print axioms FR09.Cross.etf5891
#check FR09.Cross.etf5905
#print axioms FR09.Cross.etf5905
#check FR09.Cross.etf5947
#print axioms FR09.Cross.etf5947
#check FR09.Cross.etf5959
#print axioms FR09.Cross.etf5959
#check FR09.Cross.etf5963
#print axioms FR09.Cross.etf5963
#check FR09.Cross.etf5965
#print axioms FR09.Cross.etf5965
#check FR09.Cross.etf5979
#print axioms FR09.Cross.etf5979
#check FR09.Cross.etf5983
#print axioms FR09.Cross.etf5983
#check FR09.Cross.etf6005
#print axioms FR09.Cross.etf6005
#check FR09.Cross.etf6059
#print axioms FR09.Cross.etf6059
#check FR09.Cross.etf6065
#print axioms FR09.Cross.etf6065
#check FR09.Cross.etf6085
#print axioms FR09.Cross.etf6085
#check FR09.Cross.etf6087
#print axioms FR09.Cross.etf6087
#check FR09.Cross.etf6107
#print axioms FR09.Cross.etf6107
#check FR09.Cross.etf6119
#print axioms FR09.Cross.etf6119
#check FR09.Cross.etf6161
#print axioms FR09.Cross.etf6161
#check FR09.Cross.etf6185
#print axioms FR09.Cross.etf6185
#check FR09.Cross.etf6243
#print axioms FR09.Cross.etf6243
#check FR09.Cross.etf6245
#print axioms FR09.Cross.etf6245
#check FR09.Cross.etf6267
#print axioms FR09.Cross.etf6267
#check FR09.Cross.etf6283
#print axioms FR09.Cross.etf6283
#check FR09.Cross.etf6291
#print axioms FR09.Cross.etf6291
#check FR09.Cross.etf6339
#print axioms FR09.Cross.etf6339
#check FR09.Cross.etf6347
#print axioms FR09.Cross.etf6347
#check FR09.Cross.etf6371
#print axioms FR09.Cross.etf6371
#check FR09.Cross.etf6387
#print axioms FR09.Cross.etf6387
#check FR09.Cross.etf6403
#print axioms FR09.Cross.etf6403
#check FR09.Cross.etf6423
#print axioms FR09.Cross.etf6423
#check FR09.Cross.etf6439
#print axioms FR09.Cross.etf6439
#check FR09.Cross.etf6463
#print axioms FR09.Cross.etf6463
#check FR09.Cross.etf6467
#print axioms FR09.Cross.etf6467
#check FR09.Cross.etf6483
#print axioms FR09.Cross.etf6483
#check FR09.Cross.etf6485
#print axioms FR09.Cross.etf6485
#check FR09.Cross.etf6499
#print axioms FR09.Cross.etf6499
#check FR09.Cross.etf6507
#print axioms FR09.Cross.etf6507
#check FR09.Cross.etf6523
#print axioms FR09.Cross.etf6523
#check FR09.Cross.etf6559
#print axioms FR09.Cross.etf6559
#check FR09.Cross.etf6583
#print axioms FR09.Cross.etf6583
#check FR09.Cross.etf6587
#print axioms FR09.Cross.etf6587
#check FR09.Cross.etf6605
#print axioms FR09.Cross.etf6605
#check FR09.Cross.etf6611
#print axioms FR09.Cross.etf6611
#check FR09.Cross.etf6627
#print axioms FR09.Cross.etf6627
#check FR09.Cross.etf6631
#print axioms FR09.Cross.etf6631
#check FR09.Cross.etf6667
#print axioms FR09.Cross.etf6667
#check FR09.Cross.etf6707
#print axioms FR09.Cross.etf6707
#check FR09.Cross.etf6723
#print axioms FR09.Cross.etf6723
#check FR09.Cross.etf6727
#print axioms FR09.Cross.etf6727
#check FR09.Cross.etf6731
#print axioms FR09.Cross.etf6731
#check FR09.Cross.etf6751
#print axioms FR09.Cross.etf6751
#check FR09.Cross.etf6767
#print axioms FR09.Cross.etf6767
#check FR09.Cross.etf6787
#print axioms FR09.Cross.etf6787
#check FR09.Cross.etf6805
#print axioms FR09.Cross.etf6805
#check FR09.Cross.etf6819
#print axioms FR09.Cross.etf6819
#check FR09.Cross.etf6839
#print axioms FR09.Cross.etf6839
#check FR09.Cross.etf6843
#print axioms FR09.Cross.etf6843
#check FR09.Cross.etf6845
#print axioms FR09.Cross.etf6845
#check FR09.Cross.etf6887
#print axioms FR09.Cross.etf6887
#check FR09.Cross.etf6893
#print axioms FR09.Cross.etf6893
#check FR09.Cross.etf6905
#print axioms FR09.Cross.etf6905
#check FR09.Cross.etf6931
#print axioms FR09.Cross.etf6931
#check FR09.Cross.etf6943
#print axioms FR09.Cross.etf6943
#check FR09.Cross.etf6979
#print axioms FR09.Cross.etf6979
#check FR09.Cross.etf7003
#print axioms FR09.Cross.etf7003
#check FR09.Cross.etf7031
#print axioms FR09.Cross.etf7031
#check FR09.Cross.etf7045
#print axioms FR09.Cross.etf7045
#check FR09.Cross.etf7051
#print axioms FR09.Cross.etf7051
#check FR09.Cross.etf7063
#print axioms FR09.Cross.etf7063
#check FR09.Cross.etf7081
#print axioms FR09.Cross.etf7081
#check FR09.Cross.etf7091
#print axioms FR09.Cross.etf7091
#check FR09.Cross.etf7131
#print axioms FR09.Cross.etf7131
#check FR09.Cross.etf7139
#print axioms FR09.Cross.etf7139
#check FR09.Cross.etf7145
#print axioms FR09.Cross.etf7145
#check FR09.Cross.etf7165
#print axioms FR09.Cross.etf7165
#check FR09.Cross.etf7179
#print axioms FR09.Cross.etf7179
#check FR09.Cross.etf7183
#print axioms FR09.Cross.etf7183
#check FR09.Cross.etf7199
#print axioms FR09.Cross.etf7199
#check FR09.Cross.etf7209
#print axioms FR09.Cross.etf7209
#check FR09.Cross.etf7223
#print axioms FR09.Cross.etf7223
#check FR09.Cross.etf7251
#print axioms FR09.Cross.etf7251
#check FR09.Cross.etf7265
#print axioms FR09.Cross.etf7265
#check FR09.Cross.etf7271
#print axioms FR09.Cross.etf7271
#check FR09.Cross.etf7291
#print axioms FR09.Cross.etf7291
#check FR09.Cross.etf7303
#print axioms FR09.Cross.etf7303
#check FR09.Cross.etf7323
#print axioms FR09.Cross.etf7323
#check FR09.Cross.etf7367
#print axioms FR09.Cross.etf7367
#check FR09.Cross.etf7373
#print axioms FR09.Cross.etf7373
#check FR09.Cross.etf7379
#print axioms FR09.Cross.etf7379
#check FR09.Cross.etf7381
#print axioms FR09.Cross.etf7381
#check FR09.Cross.etf7387
#print axioms FR09.Cross.etf7387
#check FR09.Cross.etf7403
#print axioms FR09.Cross.etf7403
#check FR09.Cross.etf7405
#print axioms FR09.Cross.etf7405
#check FR09.Cross.etf7419
#print axioms FR09.Cross.etf7419
#check FR09.Cross.etf7427
#print axioms FR09.Cross.etf7427
#check FR09.Cross.etf7431
#print axioms FR09.Cross.etf7431
#check FR09.Cross.etf7445
#print axioms FR09.Cross.etf7445
#check FR09.Cross.etf7447
#print axioms FR09.Cross.etf7447
#check FR09.Cross.etf7483
#print axioms FR09.Cross.etf7483
#check FR09.Cross.etf7543
#print axioms FR09.Cross.etf7543
#check FR09.Cross.etf7563
#print axioms FR09.Cross.etf7563
#check FR09.Cross.etf7571
#print axioms FR09.Cross.etf7571
#check FR09.Cross.etf7619
#print axioms FR09.Cross.etf7619
#check FR09.Cross.etf7627
#print axioms FR09.Cross.etf7627
#check FR09.Cross.etf7651
#print axioms FR09.Cross.etf7651
#check FR09.Cross.etf7663
#print axioms FR09.Cross.etf7663
#check FR09.Cross.etf7671
#print axioms FR09.Cross.etf7671
#check FR09.Cross.etf7711
#print axioms FR09.Cross.etf7711
#check FR09.Cross.etf7739
#print axioms FR09.Cross.etf7739
#check FR09.Cross.etf7745
#print axioms FR09.Cross.etf7745
#check FR09.Cross.etf7751
#print axioms FR09.Cross.etf7751
#check FR09.Cross.etf7763
#print axioms FR09.Cross.etf7763
#check FR09.Cross.etf7765
#print axioms FR09.Cross.etf7765
#check FR09.Cross.etf7779
#print axioms FR09.Cross.etf7779
#check FR09.Cross.etf7783
#print axioms FR09.Cross.etf7783
#check FR09.Cross.etf7799
#print axioms FR09.Cross.etf7799
#check FR09.Cross.etf7803
#print axioms FR09.Cross.etf7803
#check FR09.Cross.etf7811
#print axioms FR09.Cross.etf7811
#check FR09.Cross.etf7819
#print axioms FR09.Cross.etf7819
#check FR09.Cross.etf7827
#print axioms FR09.Cross.etf7827
#check FR09.Cross.etf7851
#print axioms FR09.Cross.etf7851
#check FR09.Cross.etf7857
#print axioms FR09.Cross.etf7857
#check FR09.Cross.etf7859
#print axioms FR09.Cross.etf7859
#check FR09.Cross.etf7903
#print axioms FR09.Cross.etf7903
#check FR09.Cross.etf7943
#print axioms FR09.Cross.etf7943
#check FR09.Cross.etf7967
#print axioms FR09.Cross.etf7967
#check FR09.Cross.etf7971
#print axioms FR09.Cross.etf7971
#check FR09.Cross.etf7979
#print axioms FR09.Cross.etf7979
#check FR09.Cross.etf7985
#print axioms FR09.Cross.etf7985
#check FR09.Cross.etf8003
#print axioms FR09.Cross.etf8003
#check FR09.Cross.etf8005
#print axioms FR09.Cross.etf8005
#check FR09.Cross.etf8019
#print axioms FR09.Cross.etf8019
#check FR09.Cross.etf8023
#print axioms FR09.Cross.etf8023
#check FR09.Cross.etf8027
#print axioms FR09.Cross.etf8027
#check FR09.Cross.etf8045
#print axioms FR09.Cross.etf8045
#check FR09.Cross.etf8051
#print axioms FR09.Cross.etf8051
#check FR09.Cross.etf8067
#print axioms FR09.Cross.etf8067
#check FR09.Cross.etf8079
#print axioms FR09.Cross.etf8079
#check FR09.Cross.etf8083
#print axioms FR09.Cross.etf8083
#check FR09.Cross.etf8105
#print axioms FR09.Cross.etf8105
#check FR09.Cross.etf8107
#print axioms FR09.Cross.etf8107
#check FR09.Cross.etf8119
#print axioms FR09.Cross.etf8119
#check FR09.Cross.etf8139
#print axioms FR09.Cross.etf8139
#check FR09.Cross.etf8187
#print axioms FR09.Cross.etf8187
#check FR09.RealPair.transpose_mix
#print axioms FR09.RealPair.transpose_mix
#check FR09.RealPair.identities
#print axioms FR09.RealPair.identities
#check FR09.RealPair.phases
#print axioms FR09.RealPair.phases
#check FR09.RealPair.of_phases
#print axioms FR09.RealPair.of_phases
#check FR09.RealPair.iff_transpose
#print axioms FR09.RealPair.iff_transpose
#check FR09.PhasePair.equal_block
#print axioms FR09.PhasePair.equal_block
#check FR09.RealPair.frame
#print axioms FR09.RealPair.frame
#check FR09.RealPair.of_signal
#print axioms FR09.RealPair.of_signal
#check FR09.RealPair.sufficient
#print axioms FR09.RealPair.sufficient

open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FR09).isPrefixOf mod then
      modules := modules + 1
      logInfo m!"Module {mod}, {data.constNames.size} declarations"
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  logInfo m!"Checked {declarations} declarations in {modules} project modules."
