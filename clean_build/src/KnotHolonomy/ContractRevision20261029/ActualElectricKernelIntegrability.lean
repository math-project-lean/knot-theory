import KnotHolonomy.ContractRevision20261029.ActualElectricKernelTimeEquation

/-! The actual kernel coefficient is L2 in original time, while its
actual Bianchi forcing coefficient is L1 in original time. These are
consequences of the already proved SAME field bounds; no decay rate or
vanishing nonlinear kernel projection is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory Manifold
open scoped Topology InnerProductSpace ENNReal ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261029.ActualElectricKernelIntegrability
open ProductL2SliceNorm ProductL2SliceConvergence L2WeakPairingLimit

section FixedPairing
variable {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (mu : Measure X) (tm : Measure T) [SFinite mu] [SFinite tm]

private theorem fixedPairing_aestronglyMeasurable
    {f : X × T → V} (hf : MemLp f 2 (mu.prod tm)) (xi : Lp V 2 mu) :
    AEStronglyMeasurable (fun t => ∫ x, inner ℝ (f (x,t)) (xi x) ∂mu) tm := by
  have hm : AEStronglyMeasurable (fun p : X × T => inner ℝ (f p) (xi p.1)) (mu.prod tm) :=
    hf.aestronglyMeasurable.inner (Lp.memLp xi).aestronglyMeasurable.comp_fst
  exact hm.prod_swap.integral_prod_right'

private theorem fixedPairing_bound_ae
    {f : X × T → V} (hf : MemLp f 2 (mu.prod tm)) (xi : Lp V 2 mu) :
    ∀ᵐ t ∂tm, ‖∫ x, inner ℝ (f (x,t)) (xi x) ∂mu‖ ≤
      (eLpNorm (fun x => f (x,t)) 2 mu).toReal * ‖xi‖ := by
  filter_upwards [product_memLp_two_slices mu tm hf] with t ht
  have hi := norm_inner_le_norm (𝕜 := ℝ) (ht.toLp (fun x => f (x,t))) xi
  have he : inner ℝ (ht.toLp (fun x => f (x,t))) xi =
      ∫ x, inner ℝ (f (x,t)) (xi x) ∂mu := by
    simpa only [Lp.toLp_coeFn] using toLp_inner_eq mu ht (Lp.memLp xi)
  simpa only [he,Lp.norm_toLp] using hi

theorem fixedPairing_memLp_two
    {f : X × T → V} (hf : MemLp f 2 (mu.prod tm)) (xi : Lp V 2 mu) :
    MemLp (fun t => ∫ x, inner ℝ (f (x,t)) (xi x) ∂mu) 2 tm := by
  apply ((productSliceL2Norm_memLp_two mu tm hf).mul_const ‖xi‖).mono'
    (fixedPairing_aestronglyMeasurable mu tm hf xi)
  filter_upwards [fixedPairing_bound_ae mu tm hf xi,
    productSliceL2Norm_eq_lpNorm_ae mu tm hf] with t ht he
  simpa only [he] using ht

theorem fixedPairing_integrable_of_L1L2
    {f : X × T → V} (hf : MemLp f 2 (mu.prod tm)) (xi : Lp V 2 mu)
    (hL1 : Integrable (fun t => (eLpNorm (fun x => f (x,t)) 2 mu).toReal) tm) :
    Integrable (fun t => ∫ x, inner ℝ (f (x,t)) (xi x) ∂mu) tm :=
  (hL1.mul_const ‖xi‖).mono' (fixedPairing_aestronglyMeasurable mu tm hf xi)
    (fixedPairing_bound_ae mu tm hf xi)
end FixedPairing

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualElectricNativeMaximal ActualElectricNativeTimeEquation
open ActualElectricNativeForcedEvolution ActualElectricNativeForcingIntegrability
open ActualElectricKernelTimeEquation

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

theorem actualElectricKernelCoefficient_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    MemLp (actualElectricKernelCoefficient S hS u z0 side xi) 2 nativeEndTailTimeMeasure := by
  exact fixedPairing_memLp_two
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure
    (actualNativeElectricTime_fields_memLp S hS hAbelian u z0 side).1 xi

include hphi in
theorem actualElectricKernelForcingCoefficient_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    Integrable (actualElectricKernelForcingCoefficient S hS u z0 side xi)
      nativeEndTailTimeMeasure := by
  exact fixedPairing_integrable_of_L1L2
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure
    (actualNativeElectricBianchiForcing_memLp_two S hS hAbelian u z0 side) xi
    (actualNativeElectricBianchiForcing_L1_time_L2_space S hS hphi hAbelian u z0 side)

#print axioms fixedPairing_memLp_two
#print axioms fixedPairing_integrable_of_L1L2
#print axioms actualElectricKernelCoefficient_memLp_two
#print axioms actualElectricKernelForcingCoefficient_integrable
end KnotHolonomy.ContractRevision20261029.ActualElectricKernelIntegrability
end
