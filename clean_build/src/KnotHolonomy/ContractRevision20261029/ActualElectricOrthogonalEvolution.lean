import KnotHolonomy.ContractRevision20261029.ActualElectricKernelProjection

/-! The SAME actual electric field with its original closed-kernel
projection removed. Its source is the SAME full Bianchi forcing with
the same projection removed. Original symmetry alone preserves the
T-adjoint graph; no minimal/maximal domain equality or gap is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff InnerProductSpace LinearPMap Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualElectricOrthogonalEvolution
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
open ActualElectricNativeForcedEvolution ActualElectricNativeForcingIntegrability
open ActualElectricNativeKernelPairing ActualElectricKernelProjection
open ProductL2SliceConvergence ProductL2SliceHilbert L2WeakPairingLimit
open NativeClosedHessianKernelProjection NativeConeHilbertSeparable

section OriginalProjection
variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ Analysis.SU2AngularConnection.su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Analysis.SU2AngularConnection.Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

theorem nativeKernelComplement_inner (x y : H K nu) :
    inner ℝ (x-nativeClosedHessianKernelProjection K hnu z0 A hA hreg x) y =
      inner ℝ x (y-nativeClosedHessianKernelProjection K hnu z0 A hA hreg y) := by
  rw [inner_sub_left,inner_sub_right]
  congr 1
  exact Submodule.inner_starProjection_left_eq_right
    (nativeClosedHessianKernelSubspace K hnu z0 A hA hreg).toSubmodule x y

private theorem nativeKernelComplement_kernel_pairing_zero
    (x xi : H K nu) (hxi : (xi,0) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg).graph) :
    inner ℝ (x-nativeClosedHessianKernelProjection K hnu z0 A hA hreg x) xi = 0 := by
  exact Submodule.starProjection_inner_eq_zero
    (K := (nativeClosedHessianKernelSubspace K hnu z0 A hA hreg).toSubmodule) x xi
    ((nativeClosedHessian_mem_kernel_iff K hnu z0 A hA hreg xi).mpr hxi)

private theorem nativeKernelComplement_mem_adjoint_graph
    (x y : H K nu) (hxy : (x,y) ∈ (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph) :
    (x-nativeClosedHessianKernelProjection K hnu z0 A hA hreg x,y) ∈
      (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph := by
  have hle := LinearPMap.IsFormalAdjoint.le_adjoint
    (nativeClosedConeHessian_dense_domain K hnu z0 A hA hreg)
    (nativeClosedConeHessian_symmetric K hnu z0 A hA hreg)
  have hp := (LinearPMap.le_graph_of_le hle)
    (nativeClosedHessianKernelProjection_mem K hnu z0 A hA hreg x)
  have hs := (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph.sub_mem hxy hp
  change (x-nativeClosedHessianKernelProjection K hnu z0 A hA hreg x,y-0) ∈
    (nativeClosedConeHessian K hnu z0 A hA hreg)†.graph at hs
  simpa only [sub_zero] using hs
end OriginalProjection

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- SAME actual full native scalar-plus-curl output, in original H. -/
def actualNativeElectricOutputSliceHilbert
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (fun p : NativeEndProduct K side => fieldCoordinates
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeElectricHessianField S hS hAbelian u z0 side p.2) p.1) t

/-- SAME actual full Bianchi forcing, including its original scalar row. -/
def actualNativeElectricForcingSliceHilbert
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  productL2Slice (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualNativeElectricBianchiForcing S hS u z0 side) t

/-- Actual orthogonal electric component in the original spatial H. -/
def actualNativeElectricOrthogonalComponent
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  actualNativeElectricSliceHilbert S hS u z0 side t-
    actualNativeElectricKernelProjection S hS u z0 side t

/-- Orthogonal part of the SAME actual full nonlinear Bianchi source. -/
def actualNativeElectricOrthogonalForcing
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime) :
    H (ASDGeometry.endKnot (K := K) side) (nu : ℝ) :=
  actualNativeElectricForcingSliceHilbert S hS u z0 side t-
    nativeClosedHessianKernelProjection (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2
      (actualNativeElectricForcingSliceHilbert S hS u z0 side t)

attribute [local irreducible] actualWeakNativeElectricField actualWeakNativeElectricHessianField
  actualNativeElectricBianchiForcing nativeClosedHessianKernelProjection

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 300000 in
/-- The chosen actual L2 slice classes retain the original T-adjoint
graph on one original AE-time set. -/
theorem actualNativeElectricSlice_maximal_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      (actualNativeElectricSliceHilbert S hS u z0 side t,
        actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2)†.graph := by
  filter_upwards [actualWeakElectric_native_maximal_ae S hS hAbelian u z0 side] with t ht
  obtain ⟨ht,hu,hv,hg⟩ := ht
  have heU := productL2Slice_eq
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (f := fun p : NativeEndProduct K side => fieldCoordinates
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeElectricField S hS u side p.2) p.1) (t := t) hu
  have heV := productL2Slice_eq
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (f := fun p : NativeEndProduct K side => fieldCoordinates
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0
      (actualWeakNativeElectricHessianField S hS hAbelian u z0 side p.2) p.1) (t := t) hv
  unfold actualNativeElectricSliceHilbert actualNativeElectricOutputSliceHilbert
  rw [heU,heV]
  exact hg

/-- Removing the true original kernel projection preserves the actual
maximal output. This uses only the original closed operator's symmetry. -/
theorem actualNativeElectricOrthogonalComponent_maximal_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      (actualNativeElectricOrthogonalComponent S hS u z0 side t,
        actualNativeElectricOutputSliceHilbert S hS hAbelian u z0 side t) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side) (nu := (nu : ℝ))
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2)†.graph := by
  filter_upwards [actualNativeElectricSlice_maximal_ae S hS hAbelian u z0 side] with t ht
  exact nativeKernelComplement_mem_adjoint_graph (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2 _ _ ht

/-- Exact original-kernel orthogonality, valid at every time for these
L2-class representatives. -/
theorem actualNativeElectricOrthogonalComponent_kernel_pairing_zero
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (t : Completion.PositiveTime)
    (xi : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (hxi : (xi,0) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph) :
    inner ℝ (actualNativeElectricOrthogonalComponent S hS u z0 side t) xi = 0 :=
  nativeKernelComplement_kernel_pairing_zero (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2 _ xi hxi

variable {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

include hphi in
/-- The SAME full Bianchi source is Bochner L1 in original time. -/
theorem actualNativeElectricForcingSliceHilbert_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (actualNativeElectricForcingSliceHilbert S hS u z0 side)
      nativeEndTailTimeMeasure := by
  letI := nativeConeHilbert_separable (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1)
  have hm := productL2Slice_integrable
    (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) nativeEndTailTimeMeasure
    (actualNativeElectricBianchiForcing_memLp_two S hS hAbelian u z0 side)
    (actualNativeElectricBianchiForcing_L1_time_L2_space S hS hphi hAbelian u z0 side)
  unfold actualNativeElectricForcingSliceHilbert
  exact hm

include hphi in
/-- The projected actual forcing remains Bochner L1; its value is not
assumed zero and its scalar component is retained. -/
theorem actualNativeElectricOrthogonalForcing_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) :
    Integrable (actualNativeElectricOrthogonalForcing S hS u z0 side)
      nativeEndTailTimeMeasure := by
  let P := nativeClosedHessianKernelProjection (ASDGeometry.endKnot (K := K) side)
    (nu := (nu : ℝ)) (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  have hQ := actualNativeElectricForcingSliceHilbert_integrable S hS hphi hAbelian u z0 side
  have hm := hQ.sub (P.integrable_comp hQ)
  unfold actualNativeElectricOrthogonalForcing
  exact hm

#print axioms actualNativeElectricSlice_maximal_ae
#print axioms actualNativeElectricOrthogonalComponent_maximal_ae
#print axioms actualNativeElectricOrthogonalComponent_kernel_pairing_zero
#print axioms actualNativeElectricForcingSliceHilbert_integrable
#print axioms actualNativeElectricOrthogonalForcing_integrable
end KnotHolonomy.ContractRevision20261029.ActualElectricOrthogonalEvolution
end
