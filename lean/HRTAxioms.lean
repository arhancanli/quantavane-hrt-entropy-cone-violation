import HRTNetwork
import HRTStatic
import HRTMechanism
import HRTConstant
import HRTFourier
import HRTValue
import HRTGeodesic
import HRTCoefficient
import HRTGreen
import HRTMain
import HRTExample

/-! Prints the main statements and the axioms they use. Not a build target. -/

open HRT

#check @Network.sum_S_le_of_contraction
#check @QE_nonneg
#check @Q7_nonneg
#check @not_minCut_of_QE_neg
#check @not_mem_cone_of_QE_neg
#check @QE_neg_iff
#check @violation_of_expansion
#check @K_pos
#check @K_mono
#check @K_zero
#check @c4_kernel_bound
#check @kernelJ_eq
#check @c4_eq_c4J
#check @c4_lower_of_contDiff
#check @violation_of_expansion_c4

#print axioms Network.isLeast_S
#print axioms Network.sum_S_le_of_contraction
#print axioms Network.sum_S_le_of_hamming
#print axioms hamming_contraction_of_flips
#print axioms tableQE_contraction
#print axioms table7_contraction
#print axioms altered_table_rejected
#print axioms QE_nonneg
#print axioms Q7_nonneg
#print axioms not_minCut_of_QE_neg
#print axioms QE_nonneg_of_mem_closure
#print axioms not_mem_cone_of_QE_neg
#print axioms QE_eq
#print axioms Q7_eq
#print axioms Q7_neg_of_QE_neg
#print axioms q_table
#print axioms oneEdge_S
#print axioms QE_eq_neg_polar
#print axioms QE_neg_iff
#print axioms not_minCut_of_superadditive
#print axioms QE_neg_of_approx
#print axioms subadditive_iff_eq_zero
#print axioms shearForm_add
#print axioms shearForm_superadditive
#print axioms violation_of_expansion
#print axioms constant_bounds
#print axioms c4_factor
#print axioms K0_value_bounds
#print axioms F_eq
#print axioms G_eq
#print axioms K_pos
#print axioms K_mono
#print axioms K_zero_le
#print axioms bessel_half
#print axioms K_zero
#print axioms K_lower_bound
#print axioms c4_kernel_bound
#print axioms integral_Psi
#print axioms crossing
#print axioms kernelJ_eq
#print axioms kernelJ_lower
#print axioms dom_bound
#print axioms Interlaced.fubini
#print axioms br_pos
#print axioms c4J_lower
#print axioms div_identity
#print axioms green_point
#print axioms I2_eq
#print axioms U_dz
#print axioms U_dy
#print axioms dotU_eq
#print axioms c4_eq_c4J
#print axioms c4_lower
#print axioms c4_lower_of_contDiff
#print axioms violation_of_expansion_c4
#print axioms c4_hats_pos
