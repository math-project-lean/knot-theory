import KnotHolonomy.ContractRevision20261029.NativeL2SpatialTimeTests
import KnotHolonomy.ContractRevision20261029.ActualElectricNativeForcingIntegrability

/-! The true kernel coefficients of the SAME actual electric field obey
their forced scalar time equation. The kernel belongs to the original
closed minimal Hessian. No self-adjoint domain identification is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualElectricKernelTimeEquation
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualElectricNativeMaximal ActualElectricNativeTimeEquation
open ActualElectricNativeForcedEvolution ActualElectricNativeKernelPairing
open NativeL2SpatialTimeTests L2WeakPairingLimit

private theorem nativeField_toH_inner (K : Representative) (nu : ℝ) (z0 : Circle)
    (F : NativeField K) (hF : NativeMemL2 K nu z0 F) (xi : H K nu) :
    inner ℝ (toH K nu z0 F hF) xi =
      ∫ x, inner ℝ (fieldCoordinates K nu z0 F x) (xi x) ∂patchedConeMeasure K nu := by
  have hp := toLp_inner_eq (patchedConeMeasure K nu) hF (Lp.memLp xi)
  simpa only [toH,Lp.toLp_coeFn] using hp

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualElectricKernelCoefficient
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (t : Completion.PositiveTime) : ℝ :=
  ∫ x, inner ℝ (fieldCoordinates (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
    (actualWeakNativeElectricField S hS u side t) x) (xi x)
    ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)

def actualElectricKernelForcingCoefficient
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (t : Completion.PositiveTime) : ℝ :=
  ∫ x, inner ℝ (actualNativeElectricBianchiForcing S hS u z0 side (x,t)) (xi x)
    ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)

set_option maxHeartbeats 250000 in
/-- Every original closed-kernel coefficient satisfies e' = q in the
true time-distribution sense on the original t>1 measure. The nonzero
actual nonlinear kernel forcing is retained. -/
theorem actualElectricKernelCoefficient_weak_time_equation
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (hTail : tsupport h ⊆ Ioi (1 : ℝ)) :
    Integrable (fun t => deriv h t.val * actualElectricKernelCoefficient S hS u z0 side xi t)
      nativeEndTailTimeMeasure ∧
    Integrable (fun t => h t.val * actualElectricKernelForcingCoefficient S hS u z0 side xi t)
      nativeEndTailTimeMeasure ∧
    -(∫ t, deriv h t.val * actualElectricKernelCoefficient S hS u z0 side xi t
        ∂nativeEndTailTimeMeasure) =
      ∫ t, h t.val * actualElectricKernelForcingCoefficient S hS u z0 side xi t
        ∂nativeEndTailTimeMeasure := by
  let Kn := ASDGeometry.endKnot (K := K) side
  let mu := patchedConeMeasure Kn (nu : ℝ)
  let tm := nativeEndTailTimeMeasure
  let U := fun p : NativeEndProduct K side => fieldCoordinates Kn (nu : ℝ) z0
    (actualWeakNativeElectricField S hS u side p.2) p.1
  let V := fun p : NativeEndProduct K side => fieldCoordinates Kn (nu : ℝ) z0
    (actualWeakNativeElectricHessianField S hS hAbelian u z0 side p.2) p.1
  let Q := actualNativeElectricBianchiForcing S hS u z0 side
  have hf := actualNativeElectricTime_fields_memLp S hS hAbelian u z0 side
  have hQ := actualNativeElectricBianchiForcing_memLp_two S hS hAbelian u z0 side
  have hw := nativeWeakEquation_spatialL2_test Kn (Nat.cast_pos.mpr hS.metric.1)
    U V Q (if side then (1 : ℝ) else -1) hf.1 hf.2.1 hQ
    (fun g hg hc ht => (actualWeakElectric_full_native_forced_evolution
      S hS hAbelian u z0 side g hg hc ht).2.2.2) xi h hh hhc hTail
  dsimp only at hw
  have hvzero : ∀ᵐ t ∂tm, (∫ x, inner ℝ (V (x,t)) (xi x) ∂mu) = 0 := by
    filter_upwards [actualWeakElectricHessian_kernel_pairing_ae S hS hAbelian u z0 side]
      with t ht
    obtain ⟨hout,horth⟩ := ht
    have hp := nativeField_toH_inner Kn (nu : ℝ) z0
      (actualWeakNativeElectricHessianField S hS hAbelian u z0 side t) hout xi
    have ho := horth xi hxi
    have hz := hp.symm.trans ho
    simpa only [V,mu,Kn] using hz
  have hVzero : (∫ p, inner ℝ (V p) (h p.2.val • xi p.1) ∂mu.prod tm) = 0 := by
    rw [integral_prod_symm _ hw.2.1]
    simp only [real_inner_smul_right,integral_const_mul]
    apply integral_eq_zero_of_ae
    filter_upwards [hvzero] with t ht
    rw [ht,mul_zero]
    rfl
  have hUtime := hw.1.integral_prod_right
  have hQtime := hw.2.2.1.integral_prod_right
  refine ⟨?_,?_,?_⟩
  · simpa only [real_inner_smul_right,integral_const_mul,actualElectricKernelCoefficient]
      using hUtime
  · simpa only [real_inner_smul_right,integral_const_mul,actualElectricKernelForcingCoefficient]
      using hQtime
  · have he := hw.2.2.2
    rw [hVzero,mul_zero,add_zero,integral_prod_symm _ hw.1,
      integral_prod_symm _ hw.2.2.1] at he
    simpa only [real_inner_smul_right,integral_const_mul,
      actualElectricKernelCoefficient,actualElectricKernelForcingCoefficient] using he

#print axioms actualElectricKernelCoefficient_weak_time_equation
end KnotHolonomy.ContractRevision20261029.ActualElectricKernelTimeEquation
end
