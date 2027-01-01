import KnotHolonomy.ContractRevision20261029.ActualElectricOrthogonalTimeEquation

/-! Actual original-H-valued L2 bounds and the true weak time derivative
of the SAME nonkernel electric field. The derivative is the SAME full
projected Bianchi source minus the original signed maximal output. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualElectricHilbertTimeL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualElectricNativeMaximal ActualElectricNativeTimeEquation ActualElectricNativeForcedEvolution
open ActualElectricKernelProjection ActualElectricOrthogonalEvolution ActualElectricOrthogonalTimeEquation
open ProductL2SliceNorm ProductL2SliceHilbert NativeClosedHessianKernelProjection NativeConeHilbertSeparable

private theorem sliceClass_memLp_two
    {X T V : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]
    [TopologicalSpace.SeparableSpace (Lp V 2 mu)]
    {f : X × T → V} (hf : MemLp f 2 (mu.prod eta)) :
    MemLp (productL2Slice mu f) 2 eta := by
  apply (productSliceL2Norm_memLp_two mu eta hf).mono'
    (productL2Slice_aestronglyMeasurable mu eta hf)
  filter_upwards [productL2Slice_norm_ae mu eta hf,productSliceL2Norm_eq_lpNorm_ae mu eta hf]
    with t ht he
  exact (ht.trans he.symm).le

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

attribute [local irreducible] actualWeakNativeElectricField actualWeakNativeElectricHessianField
  actualNativeElectricBianchiForcing nativeClosedHessianKernelProjection

/-- SAME original electric value, full maximal output and full Bianchi
forcing are all genuine original-H-valued L2 functions of original time. -/
theorem actualNativeElectricHilbert_fields_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualNativeElectricSliceHilbert S hS u z0 side) 2 nativeEndTailTimeMeasure ∧
    MemLp (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side) 2 nativeEndTailTimeMeasure ∧
    MemLp (actualNativeElectricForcingSliceHilbert S hS u z0 side) 2 nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  let mu := patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  have hf := actualNativeElectricTime_fields_memLp S hS hAbelian u z0 side
  have hQ := actualNativeElectricBianchiForcing_memLp_two S hS hAbelian u z0 side
  have hU := sliceClass_memLp_two mu nativeEndTailTimeMeasure hf.1
  have hV := sliceClass_memLp_two mu nativeEndTailTimeMeasure hf.2.1
  have hF := sliceClass_memLp_two mu nativeEndTailTimeMeasure hQ
  unfold actualNativeElectricSliceHilbert actualNativeElectricOutputSliceHilbert
    actualNativeElectricForcingSliceHilbert
  exact ⟨hU,hV,hF⟩

/-- Both actual orthogonal fields retain the original time L2 bounds. -/
theorem actualNativeElectricOrthogonal_fields_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualNativeElectricOrthogonalComponent S hS u z0 side) 2 nativeEndTailTimeMeasure ∧
    MemLp (actualNativeElectricOrthogonalForcing S hS u z0 side) 2 nativeEndTailTimeMeasure := by
  let P := nativeClosedHessianKernelProjection (ASDGeometry.endKnot (K := K) side)
    (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  have hf := actualNativeElectricHilbert_fields_memLp_two S hS hAbelian u z0 side
  have hU := hf.1.sub (P.comp_memLp' hf.1)
  have hQ := hf.2.2.sub (P.comp_memLp' hf.2.2)
  unfold actualNativeElectricOrthogonalComponent actualNativeElectricKernelProjection
    actualNativeElectricOrthogonalForcing
  exact ⟨hU,hQ⟩

/-- The actual weak derivative is chosen explicitly before every time
test and every fixed original H test vector. -/
def actualNativeElectricOrthogonalTimeDerivative
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  actualNativeElectricOrthogonalForcing S hS u z0 side t-
    (if side then (1 : ℝ) else -1) • actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t

/-- The SAME actual weak derivative is original-H-valued L2 in time. -/
theorem actualNativeElectricOrthogonalTimeDerivative_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    MemLp (actualNativeElectricOrthogonalTimeDerivative S hS hAbelian u z0 side) 2
      nativeEndTailTimeMeasure := by
  have hQ := (actualNativeElectricOrthogonal_fields_memLp_two S hS hAbelian u z0 side).2
  have hV := (actualNativeElectricHilbert_fields_memLp_two S hS hAbelian u z0 side).2.1
  have hm := hQ.sub (hV.const_smul (if side then (1 : ℝ) else -1))
  unfold actualNativeElectricOrthogonalTimeDerivative
  exact hm

/-- Genuine weak-time derivative equation against every original fixed H
vector and the unchanged true smooth compact time-test class on t>1. -/
theorem actualNativeElectricOrthogonalTimeDerivative_weak
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h)
    (hTail : tsupport h ⊆ Ioi (1 : ℝ)) :
    Integrable (fun t => deriv h t.val*inner ℝ (actualNativeElectricOrthogonalComponent S hS u z0 side t) xi)
      nativeEndTailTimeMeasure ∧
    Integrable (fun t => h t.val*inner ℝ
      (actualNativeElectricOrthogonalTimeDerivative S hS hAbelian u z0 side t) xi) nativeEndTailTimeMeasure ∧
      -(∫ t, deriv h t.val*inner ℝ (actualNativeElectricOrthogonalComponent S hS u z0 side t) xi
          ∂nativeEndTailTimeMeasure) =
        ∫ t, h t.val*inner ℝ (actualNativeElectricOrthogonalTimeDerivative S hS hAbelian u z0 side t) xi
          ∂nativeEndTailTimeMeasure := by
  have hw := actualNativeElectricOrthogonal_weak_time_equation S hS hAbelian u z0 side xi h hh hhc hTail
  let sigma : ℝ := if side then 1 else -1
  have he : (fun t => h t.val*inner ℝ
      (actualNativeElectricOrthogonalTimeDerivative S hS hAbelian u z0 side t) xi) =
      fun t => h t.val*inner ℝ (actualNativeElectricOrthogonalForcing S hS u z0 side t) xi-
        sigma*(h t.val*inner ℝ (actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) xi) := by
    funext t
    unfold actualNativeElectricOrthogonalTimeDerivative
    rw [inner_sub_left,real_inner_smul_left]
    ring
  have hd : Integrable (fun t => h t.val*inner ℝ
      (actualNativeElectricOrthogonalTimeDerivative S hS hAbelian u z0 side t) xi) nativeEndTailTimeMeasure := by
    rw [he]
    exact hw.2.2.1.sub (hw.2.1.const_mul sigma)
  refine ⟨hw.1,hd,?_⟩
  rw [he]
  have hint := integral_sub hw.2.2.1 (hw.2.1.const_mul sigma)
  simp only [Pi.sub_apply,integral_const_mul] at hint
  rw [hint]
  linarith [hw.2.2.2]

#print axioms actualNativeElectricHilbert_fields_memLp_two
#print axioms actualNativeElectricOrthogonal_fields_memLp_two
#print axioms actualNativeElectricOrthogonalTimeDerivative_memLp_two
#print axioms actualNativeElectricOrthogonalTimeDerivative_weak
end KnotHolonomy.ContractRevision20261029.ActualElectricHilbertTimeL2
end
