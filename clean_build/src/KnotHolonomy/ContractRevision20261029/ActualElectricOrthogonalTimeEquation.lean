import KnotHolonomy.ContractRevision20261029.ActualElectricOrthogonalEvolution

/-! Original true-time distribution equation for the SAME electric field
and its component orthogonal to the SAME original closed Hessian kernel.
The full original Bianchi source is projected, not set to zero. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualElectricOrthogonalTimeEquation
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualElectricNativeMaximal ActualElectricNativeTimeEquation
open ActualElectricNativeForcedEvolution ActualElectricNativeKernelPairing
open ActualElectricKernelProjection ActualElectricOrthogonalEvolution
open ProductL2SliceConvergence ProductL2SliceHilbert NativeL2SpatialTimeTests
open NativeClosedHessianKernelProjection

private theorem weightedSlice_pairing_ae
    {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]
    {f : X × T → V} (hf : MemLp f 2 (mu.prod eta)) (xi : Lp V 2 mu) (w : T → ℝ) :
    (fun t => w t*inner ℝ (productL2Slice mu f t) xi) =ᵐ[eta]
      fun t => w t*(∫ x, inner ℝ (f (x,t)) (xi x) ∂mu) := by
  filter_upwards [productL2Slice_inner_ae mu eta hf xi] with t ht
  exact congrArg (fun r => w t*r) ht

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

attribute [local irreducible] actualWeakNativeElectricField actualWeakNativeElectricHessianField
  actualNativeElectricBianchiForcing nativeClosedHessianKernelProjection

/-- The proved literal product-space equation is exactly a weak-time
equation of the SAME original spatial Hilbert classes, for every fixed
original H vector and every original smooth compact true-time test. -/
theorem actualNativeElectricHilbert_weak_time_equation
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (hTail : tsupport h ⊆ Ioi (1 : ℝ)) :
    Integrable (fun t => deriv h t.val*inner ℝ (actualNativeElectricSliceHilbert S hS u z0 side t) xi)
      nativeEndTailTimeMeasure ∧
    Integrable (fun t => h t.val*inner ℝ (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) xi)
      nativeEndTailTimeMeasure ∧
    Integrable (fun t => h t.val*inner ℝ (actualNativeElectricForcingSliceHilbert S hS u z0 side t) xi)
      nativeEndTailTimeMeasure ∧
      -(∫ t, deriv h t.val*inner ℝ (actualNativeElectricSliceHilbert S hS u z0 side t) xi
          ∂nativeEndTailTimeMeasure) +
        (if side then (1 : ℝ) else -1)*(∫ t, h t.val*inner ℝ
          (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) xi ∂nativeEndTailTimeMeasure) =
        ∫ t, h t.val*inner ℝ (actualNativeElectricForcingSliceHilbert S hS u z0 side t) xi
          ∂nativeEndTailTimeMeasure := by
  let Kn := ASDGeometry.endKnot (K := K) side
  let mu := patchedConeMeasure Kn (nu : ℝ)
  let eta := nativeEndTailTimeMeasure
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
  have hUt : Integrable (fun t => deriv h t.val*(∫ x, inner ℝ (U (x,t)) (xi x) ∂mu)) eta := by
    simpa only [real_inner_smul_right,integral_const_mul] using hw.1.integral_prod_right
  have hVt : Integrable (fun t => h t.val*(∫ x, inner ℝ (V (x,t)) (xi x) ∂mu)) eta := by
    simpa only [real_inner_smul_right,integral_const_mul] using hw.2.1.integral_prod_right
  have hQt : Integrable (fun t => h t.val*(∫ x, inner ℝ (Q (x,t)) (xi x) ∂mu)) eta := by
    simpa only [real_inner_smul_right,integral_const_mul] using hw.2.2.1.integral_prod_right
  have heU := weightedSlice_pairing_ae mu eta hf.1 xi (fun t => deriv h t.val)
  have heV := weightedSlice_pairing_ae mu eta hf.2.1 xi (fun t => h t.val)
  have heQ := weightedSlice_pairing_ae mu eta hQ xi (fun t => h t.val)
  have he := hw.2.2.2
  rw [integral_prod_symm _ hw.1,integral_prod_symm _ hw.2.1,
    integral_prod_symm _ hw.2.2.1] at he
  simp only [real_inner_smul_right,integral_const_mul] at he
  unfold actualNativeElectricSliceHilbert actualNativeElectricOutputSliceHilbert
    actualNativeElectricForcingSliceHilbert
  refine ⟨hUt.congr (Filter.EventuallyEq.symm heU),hVt.congr (Filter.EventuallyEq.symm heV),
    hQt.congr (Filter.EventuallyEq.symm heQ),?_⟩
  rw [integral_congr_ae heU,integral_congr_ae heV,integral_congr_ae heQ]
  exact he

private theorem actualOrthogonal_inner
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (x y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) :
    inner ℝ (x-nativeClosedHessianKernelProjection (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2 x) y =
      inner ℝ x (y-nativeClosedHessianKernelProjection (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2 y) := by
  exact nativeKernelComplement_inner (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2 x y

/-- The actual nonkernel field satisfies the original T-adjoint weak-time
equation with the orthogonal part of the SAME full Bianchi source. The
actual maximal output is unchanged, and no nonkernel decay is asserted. -/
theorem actualNativeElectricOrthogonal_weak_time_equation
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (hTail : tsupport h ⊆ Ioi (1 : ℝ)) :
    Integrable (fun t => deriv h t.val*inner ℝ (actualNativeElectricOrthogonalComponent S hS u z0 side t) xi)
      nativeEndTailTimeMeasure ∧
    Integrable (fun t => h t.val*inner ℝ (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) xi)
      nativeEndTailTimeMeasure ∧
    Integrable (fun t => h t.val*inner ℝ (actualNativeElectricOrthogonalForcing S hS u z0 side t) xi)
      nativeEndTailTimeMeasure ∧
      -(∫ t, deriv h t.val*inner ℝ (actualNativeElectricOrthogonalComponent S hS u z0 side t) xi
          ∂nativeEndTailTimeMeasure) +
        (if side then (1 : ℝ) else -1)*(∫ t, h t.val*inner ℝ
          (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) xi ∂nativeEndTailTimeMeasure) =
        ∫ t, h t.val*inner ℝ (actualNativeElectricOrthogonalForcing S hS u z0 side t) xi
          ∂nativeEndTailTimeMeasure := by
  let Kn := ASDGeometry.endKnot (K := K) side
  let P := nativeClosedHessianKernelProjection Kn (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1)
    z0 (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
  let zeta := xi-P xi
  have hw := actualNativeElectricHilbert_weak_time_equation S hS hAbelian u z0 side zeta h hh hhc hTail
  have heU : (fun t => deriv h t.val*inner ℝ (actualNativeElectricSliceHilbert S hS u z0 side t) zeta)
      =ᵐ[nativeEndTailTimeMeasure]
      fun t => deriv h t.val*inner ℝ (actualNativeElectricOrthogonalComponent S hS u z0 side t) xi := by
    filter_upwards with t
    exact congrArg (fun r => deriv h t.val*r)
      (actualOrthogonal_inner S hS u z0 side (actualNativeElectricSliceHilbert S hS u z0 side t) xi).symm
  have heQ : (fun t => h t.val*inner ℝ (actualNativeElectricForcingSliceHilbert S hS u z0 side t) zeta)
      =ᵐ[nativeEndTailTimeMeasure]
      fun t => h t.val*inner ℝ (actualNativeElectricOrthogonalForcing S hS u z0 side t) xi := by
    filter_upwards with t
    exact congrArg (fun r => h t.val*r)
      (actualOrthogonal_inner S hS u z0 side (actualNativeElectricForcingSliceHilbert S hS u z0 side t) xi).symm
  have heV : (fun t => h t.val*inner ℝ (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) zeta)
      =ᵐ[nativeEndTailTimeMeasure]
      fun t => h t.val*inner ℝ (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) xi := by
    filter_upwards [actualNativeElectricSlice_maximal_ae S hS hAbelian u z0 side] with t ht
    have ho := nativeClosedHessian_maximal_output_orthogonal_kernel Kn (Nat.cast_pos.mpr hS.metric.1)
      z0 (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
      _ _ (P xi) ht (nativeClosedHessianKernelProjection_mem Kn (Nat.cast_pos.mpr hS.metric.1)
        z0 (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 xi)
    change h t.val*inner ℝ (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) (xi-P xi) = _
    rw [inner_sub_right,ho,sub_zero]
  refine ⟨hw.1.congr heU,hw.2.1.congr heV,hw.2.2.1.congr heQ,?_⟩
  have he := hw.2.2.2
  rw [integral_congr_ae heU,integral_congr_ae heV,integral_congr_ae heQ] at he
  exact he

#print axioms actualNativeElectricHilbert_weak_time_equation
#print axioms actualNativeElectricOrthogonal_weak_time_equation
end KnotHolonomy.ContractRevision20261029.ActualElectricOrthogonalTimeEquation
end
