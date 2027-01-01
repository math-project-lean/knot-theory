import KnotHolonomy.ContractRevision20261029.ActualSpatialQuadraticCurvature
import KnotHolonomy.ContractRevision20261029.ActualWeakKernelTimeForcing
import KnotHolonomy.ContractRevision20261029.ActualElectricKernelIntegrability

/-! The literal SAME [a,a] term has an original spatial L2 norm integrable
in original time, using the proved SAME a-squared envelope and original
Regular bands.  Pairing against any fixed original L2 vector needs no
extra regularity of that vector. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualSpatialQuadraticTimeForcing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualWeakEndProductEnergy ActualWeakEndBandTime
open ActualWeakKernelBandForcing ActualWeakKernelTimeForcing ActualSpatialQuadraticCurvature
open ProductL2SliceNorm ProductL2SliceConvergence ActualElectricKernelIntegrability

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

include hphi in
/-- Genuine L1 in the ORIGINAL time of the ORIGINAL native spatial L2
norm of literal [a,a].  The auxiliary Regular profile is unchanged. -/
theorem actualNativeSpatialQuadratic_L1_time_L2_space
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (fun t => (eLpNorm (fun x => actualNativeSpatialQuadratic S hS u.val z0 side (x,t)) 2
      (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))).toReal)
      nativeEndTailTimeMeasure := by
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let eta := nativeEndTailTimeMeasure
  let Q := actualNativeSpatialQuadratic S hS u.val z0 side
  let G := actualWeakKernelEnvelope S hS u ∘ nativeProductEndPoint S.completion side
  have hQ : MemLp Q 2 (mu.prod eta) := actualNativeSpatialQuadratic_memLp_two S hS hAbelian u z0 side
  have hG : MemLp G 2 (mu.prod eta) :=
    actualWeakEnd_memLp S hS z0 side _ _ (actualWeakKernelEnvelope_memLp_two S hS u)
  have hm : AEStronglyMeasurable (fun t => (eLpNorm (fun x => Q (x,t)) 2 mu).toReal) eta :=
    (productSliceL2Norm_aestronglyMeasurable mu eta hQ.aestronglyMeasurable).congr
      (productSliceL2Norm_eq_lpNorm_ae mu eta hQ)
  apply ((actualWeakEnd_kernel_L1_time_L2_space S hS hphi u z0 side).const_mul 128).mono' hm
  filter_upwards [product_memLp_two_slices mu eta hQ,product_memLp_two_slices mu eta hG,
    actualWeakEndKernelSliceNorm_eq_actual_L2_ae S hS u z0 side,nativeEndTailTime_gt_one]
    with t hQt hGt hEq ht
  have hb (x : Complement (ASDGeometry.endKnot (K := K) side)) :
      ‖Q (x,t)‖ ≤ 128*‖G (x,t)‖ := by
    have h := actualNativeSpatialQuadratic_norm_le S hS u.val z0 side (x,t) ht
    change ‖Q (x,t)‖ ≤ 128*G (x,t) at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  let C : NNReal := 128
  have hineq : ∀ᵐ x ∂mu, ‖Q (x,t)‖₊ ≤ C*‖G (x,t)‖₊ :=
    Filter.Eventually.of_forall (fun x => by exact_mod_cast hb x)
  have he := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hQt.aestronglyMeasurable hineq 2
  have he' : eLpNorm (fun x => Q (x,t)) 2 mu ≤
      (C : ℝ≥0∞)*eLpNorm (fun x => G (x,t)) 2 mu := by
    simpa only [ENNReal.smul_def,smul_eq_mul] using he
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hGt.eLpNorm_ne_top) he'
  have hC : (C : ℝ) = 128 := by norm_num [C]
  simp only [ENNReal.toReal_mul,ENNReal.coe_toReal,hC] at hr
  rw [hEq]
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,C,G,mu,Function.comp_def,
    Real.norm_of_nonneg ENNReal.toReal_nonneg] using hr

include hphi in
/-- The same quadratic term pairs integrably in time with EVERY fixed
original spatial L2 vector, with no boundedness or smoothness assumption. -/
theorem actualSpatialQuadratic_fixed_pairing_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    Integrable (fun t => ∫ x, inner ℝ (actualNativeSpatialQuadratic S hS u.val z0 side (x,t)) (xi x)
      ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure :=
  fixedPairing_integrable_of_L1L2 _ _
    (actualNativeSpatialQuadratic_memLp_two S hS hAbelian u z0 side) xi
    (actualNativeSpatialQuadratic_L1_time_L2_space S hS hphi hAbelian u z0 side)

#print axioms actualNativeSpatialQuadratic_L1_time_L2_space
#print axioms actualSpatialQuadratic_fixed_pairing_integrable
end KnotHolonomy.ContractRevision20261029.ActualSpatialQuadraticTimeForcing
end
