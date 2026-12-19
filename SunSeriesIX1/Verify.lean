/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SunSeriesIX1

/-!
# Kernel Axiom Audit (`SunSeriesIX1.Verify`)

Runs `#print axioms` on all 138 explicitly listed public theorems and lemmas
across `SunSeriesIX1.Prelims` and `SunSeriesIX1.Proof` (excluding definitions and `Sanity.lean`).
-/

-- SunSeriesIX1/Prelims.lean (42 theorem/lemma axiom queries)
#print axioms Arxiv2009_04379.sanity_T_zero
#print axioms Arxiv2009_04379.sanity_term_zero
#print axioms Arxiv2009_04379.coeff_X_sq_add_C_pow
#print axioms Arxiv2009_04379.T_eq_sum
#print axioms Arxiv2009_04379.T_one
#print axioms Arxiv2009_04379.T_two
#print axioms Arxiv2009_04379.natPoly_coeff_le_eval_one
#print axioms Arxiv2009_04379.T_natCast
#print axioms Arxiv2009_04379.T_nonneg
#print axioms Arxiv2009_04379.T_le_pow
#print axioms Arxiv2009_04379.T14_nonneg
#print axioms Arxiv2009_04379.T14_le
#print axioms Arxiv2009_04379.T17_nonneg
#print axioms Arxiv2009_04379.T17_le
#print axioms Arxiv2009_04379.centralBinom_le_four_pow_real
#print axioms Arxiv2009_04379.term_nonneg
#print axioms Arxiv2009_04379.term_le
#print axioms Arxiv2009_04379.summable_dominant
#print axioms Arxiv2009_04379.summable_term
#print axioms Arxiv2009_04379.sun_series_IX1_iff_tsum
#print axioms Arxiv2009_04379.T_17_16_eq_sum_sq
#print axioms Arxiv2009_04379.ix_delta_positive
#print axioms Arxiv2009_04379.ix_delta_deriv
#print axioms Arxiv2009_04379.ix_delta_cube
#print axioms Arxiv2009_04379.ix_half_turn
#print axioms Arxiv2009_04379.ix_affine_cosine
#print axioms Arxiv2009_04379.ix_cosine_pair
#print axioms Arxiv2009_04379.tq_mul_coeff
#print axioms Arxiv2009_04379.tq_pow_succ_coeff
#print axioms Arxiv2009_04379.tq_derivative
#print axioms Arxiv2009_04379.tq_pow_derivative
#print axioms Arxiv2009_04379.tq_pow_euler
#print axioms Arxiv2009_04379.T_eq_tq
#print axioms Arxiv2009_04379.T_three_term
#print axioms Arxiv2009_04379.ixM_one_sub
#print axioms Arxiv2009_04379.ixM_mul_compl
#print axioms Arxiv2009_04379.ixM_mul_compl_value
#print axioms Arxiv2009_04379.ixM_lt_half
#print axioms Arxiv2009_04379.ixK_integrand_pos
#print axioms Arxiv2009_04379.ixK_integrand_continuous
#print axioms Arxiv2009_04379.ixK_pos
#print axioms Arxiv2009_04379.ixK_zero

-- SunSeriesIX1/Proof.lean (96 theorem/lemma axiom queries)
#print axioms Arxiv2009_04379.ix_even_cos
#print axioms Arxiv2009_04379.ix_odd_cos
#print axioms Arxiv2009_04379.ix_pure_moment
#print axioms Arxiv2009_04379.ix_cos_moment
#print axioms Arxiv2009_04379.ix_square_moment
#print axioms Arxiv2009_04379.ix_separate
#print axioms Arxiv2009_04379.ixB_step
#print axioms Arxiv2009_04379.ixB_square
#print axioms Arxiv2009_04379.ixB_prefix
#print axioms Arxiv2009_04379.ix_cauchy
#print axioms Arxiv2009_04379.ix_binomial
#print axioms Arxiv2009_04379.ix_arg_bound
#print axioms Arxiv2009_04379.ix_integrate_once
#print axioms Arxiv2009_04379.ix_integrate
#print axioms Arxiv2009_04379.ix_series_period
#print axioms Arxiv2009_04379.ix_modulus
#print axioms Arxiv2009_04379.ixS_lt
#print axioms Arxiv2009_04379.ix_transport
#print axioms Arxiv2009_04379.ixM_explicit
#print axioms Arxiv2009_04379.ix_maps
#print axioms Arxiv2009_04379.ixVp
#print axioms Arxiv2009_04379.ixVd
#print axioms Arxiv2009_04379.ix_half_angle
#print axioms Arxiv2009_04379.ix_angle_lift
#print axioms Arxiv2009_04379.ix_correction
#print axioms Arxiv2009_04379.ix_pull_of_map
#print axioms Arxiv2009_04379.ix_cubic
#print axioms Arxiv2009_04379.ix_quintic
#print axioms Arxiv2009_04379.ix_sqrt15
#print axioms Arxiv2009_04379.ix_complement_K
#print axioms Arxiv2009_04379.ix_complement_E
#print axioms Arxiv2009_04379.ix_bailey_parameters
#print axioms Arxiv2009_04379.ix_compact_diff
#print axioms Arxiv2009_04379.ix_int_diff
#print axioms Arxiv2009_04379.ix_int_cont
#print axioms Arxiv2009_04379.ix_smooth
#print axioms Arxiv2009_04379.ix_pos
#print axioms Arxiv2009_04379.ix_A_smooth
#print axioms Arxiv2009_04379.ix_A_der
#print axioms Arxiv2009_04379.ix_dK
#print axioms Arxiv2009_04379.ix_dG
#print axioms Arxiv2009_04379.ix_K_smooth
#print axioms Arxiv2009_04379.ix_J_cont
#print axioms Arxiv2009_04379.ix_G_smooth
#print axioms Arxiv2009_04379.ix_K_ode
#print axioms Arxiv2009_04379.ix_rad_sq
#print axioms Arxiv2009_04379.ix_lat_lt
#print axioms Arxiv2009_04379.ix_rad_smooth
#print axioms Arxiv2009_04379.ix_rad_der
#print axioms Arxiv2009_04379.ix_sphere
#print axioms Arxiv2009_04379.ix_longitude_zero
#print axioms Arxiv2009_04379.ix_flux_der
#print axioms Arxiv2009_04379.ix_mean_ode
#print axioms Arxiv2009_04379.ix_const
#print axioms Arxiv2009_04379.ix_ratio
#print axioms Arxiv2009_04379.ix_addition
#print axioms Arxiv2009_04379.ix_K_diff
#print axioms Arxiv2009_04379.ix_K_flow
#print axioms Arxiv2009_04379.ix_line_diff
#print axioms Arxiv2009_04379.ix_cm_value
#print axioms Arxiv2009_04379.ix_start
#print axioms Arxiv2009_04379.ix_tangent
#print axioms Arxiv2009_04379.ix_curve_diff
#print axioms Arxiv2009_04379.ix_det
#print axioms Arxiv2009_04379.ix_N_pos
#print axioms Arxiv2009_04379.ix_Z_pos
#print axioms Arxiv2009_04379.ix_phase
#print axioms Arxiv2009_04379.ix_change_angle
#print axioms Arxiv2009_04379.ix_landen
#print axioms Arxiv2009_04379.ix_matrix
#print axioms Arxiv2009_04379.ix_ellipse
#print axioms Arxiv2009_04379.ix_circle
#print axioms Arxiv2009_04379.ix_swap
#print axioms Arxiv2009_04379.ix_rotate
#print axioms Arxiv2009_04379.ix_product
#print axioms Arxiv2009_04379.ix_interior
#print axioms Arxiv2009_04379.ix_along
#print axioms Arxiv2009_04379.ix_at_zero
#print axioms Arxiv2009_04379.ix_slope_eq
#print axioms Arxiv2009_04379.ix_square_integral
#print axioms Arxiv2009_04379.ix_local
#print axioms Arxiv2009_04379.ix_direction
#print axioms Arxiv2009_04379.ix_differential
#print axioms Arxiv2009_04379.ix_even_deriv
#print axioms Arxiv2009_04379.ix_numerator
#print axioms Arxiv2009_04379.ix_response
#print axioms Arxiv2009_04379.ixA_pos
#print axioms Arxiv2009_04379.ix_sine
#print axioms Arxiv2009_04379.ix_flux_pair
#print axioms Arxiv2009_04379.ix_flux_integrable
#print axioms Arxiv2009_04379.ix_flux_deriv
#print axioms Arxiv2009_04379.ix_flux_zero
#print axioms Arxiv2009_04379.ix_legendre
#print axioms Arxiv2009_04379.ix_mixed_value
#print axioms Arxiv2009_04379.ix_period_value
#print axioms Arxiv2009_04379.sun_series_IX1
