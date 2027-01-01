import KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelBalance

set_option maxHeartbeats 8000000

/-!
The first actual period-facing direction from the remaining one-form
kernel: its literal reconstructed native covector annihilates every
original compact covariant curl, with the original physical cone pairing
and measure. This is distributional covariant closedness. It follows from
the SAME closed kernel and its internally proved self-adjoint domain.
No pointwise representative, curve integral, period injectivity, Seifert
identification, or one-form nullity conclusion is assumed or asserted.
SOURCE_ONLY until matching native and recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryOneFormWeakClosed
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open GaugeGeometry ManifoldConnections SphereIntegration SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261029
open NativeFlatHessianCoreEnergy NativeClosedHessianKernelProjection
open KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint
open KnotHolonomy.ContractRevision20261031.ActualBoundaryKernelBalance

/-- The pairing is computed from the same original L2 representative through
the actual inverse coframe. Scalar-zero is used only almost everywhere. -/
private theorem scalarZero_native_core_pairing_integral
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (eta : FixedCone.H K nu)
    (hzero : ∀ᵐ p ∂patchedConeMeasure K nu, eta p 0 = 0)
    (u : nativeCompactSmoothCore K nu z0) :
    let f := fun p => coloredCometric K nu z0 p
      (fiberReconstruct K nu z0 p (eta p)).2
      ((nativeConeExtendedHessian K hnu.ne' z0 A hA hreg u.val).2 p)
    Integrable f (patchedConeMeasure K nu) ∧
      inner ℝ eta (nativeCompactCoreHessianMap K hnu z0 A hA hreg u) =
        ∫ p, f p ∂patchedConeMeasure K nu := by
  dsimp only
  let y := nativeCompactCoreHessianMap K hnu z0 A hA hreg u
  let b := nativeConeExtendedHessian K hnu.ne' z0 A hA hreg u.val
  have hae : (fun p => inner ℝ (eta p) (y p)) =ᵐ[patchedConeMeasure K nu]
      (fun p => coloredCometric K nu z0 p (fiberReconstruct K nu z0 p (eta p)).2
        (b.2 p)) := by
    filter_upwards [(nativeCompactCoreHessianCoordinateMap_memLp K hnu z0 A hA hreg u).coeFn_toLp,
      hzero] with p hy hz
    change y p = nativeCompactCoreHessianCoordinateMap K hnu z0 A hA hreg u p at hy
    rw [hy]
    calc
      inner ℝ (eta p) (nativeCompactCoreHessianCoordinateMap K hnu z0 A hA hreg u p) =
          inner ℝ (fiberCoordinates K nu z0 p (fiberReconstruct K nu z0 p (eta p)))
            (fiberCoordinates K nu z0 p (smoothNativeField K b p)) := by
        rw [fiberCoordinates_reconstruct K hnu.ne' z0 p (eta p)]
        rfl
      _ = extendedInner K nu z0 p
          (fiberReconstruct K nu z0 p (eta p)) (smoothNativeField K b p) :=
        fiberCoordinates_inner K hnu.ne' z0 p _ _
      _ = coloredCometric K nu z0 p (fiberReconstruct K nu z0 p (eta p)).2 (b.2 p) := by
        change inner ℝ (eta p 0) (b.1 p) + _ = _
        rw [hz, inner_zero_left, zero_add]
        rfl
  refine ⟨(L2.integrable_inner eta y).congr hae, ?_⟩
  exact (L2.inner_def eta y).trans (integral_congr_ae hae)

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool)

/-- Literal native covector of the same scalar-zero closed kernel class.
Only a.e. identities or physical integrals of it are used here. -/
def actualBoundaryOneFormValue
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) :
    NativeOneForm (ASDGeometry.endKnot (K := K) side) p :=
  (fiberReconstruct (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p (eta.val.val p)).2

/-- The original compact test is projected to its admitted one-form part.
The actual zero scalar coordinate removes its divergence output, leaving
precisely the original covariant curl pairing. Its vanishing is supplied
by the actual operator, not by a closedness condition added to Input. -/
theorem actualBoundaryOneFormKernel_weak_closed
    (eta : actualBoundaryOneFormKernel S hS z0 side)
    (u : nativeCompactSmoothCore (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0) :
    let cov := hilbertNativeAdjointConnection (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3)
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2
    let f := fun p => coloredCometric (ASDGeometry.endKnot (K := K) side) (nu : ℝ) z0 p
      (actualBoundaryOneFormValue S hS z0 side eta p)
      (nativeSmoothHodgeD1 (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_ne_zero.mpr hS.metric.1.ne') z0 cov hcov u.val.2 p)
    Integrable f (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) ∧
      (∫ p, f p ∂patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) = 0 := by
  let L := ASDGeometry.endKnot (K := K) side
  let hnu : (0 : ℝ) < (nu : ℝ) := Nat.cast_pos.mpr hS.metric.1
  let A := (S.boundary side).val
  let hA := (S.boundary side).property.1
  let hreg := (S.boundary side).property.2
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let v := nativeCompactOneFormCore L (nu : ℝ) z0 u
  have hzero : ∀ᵐ p ∂patchedConeMeasure L (nu : ℝ), eta.val.val p 0 = 0 :=
    (mem_actualBoundaryOneFormKernel_iff S hS z0 side eta.val).mp eta.property
  have hk : (eta.val.val, 0) ∈ (nativeClosedConeHessian L hnu z0 A hA hreg).graph :=
    (nativeClosedHessian_mem_kernel_iff L hnu z0 A hA hreg _).mp eta.val.property
  have hstar : (eta.val.val, 0) ∈ (nativeClosedConeHessian L hnu z0 A hA hreg)†.graph := by
    rw [LinearPMap.isSelfAdjoint_def.mp
      (actualNativeClosedConeHessian_selfAdjoint S hS z0 side)]
    exact hk
  have htest := (nativeClosedConeHessian_adjoint_graph_iff_core L hnu z0 A hA hreg _ _).mp
    hstar v
  have hpair := scalarZero_native_core_pairing_integral L hnu z0 A hA hreg eta.val.val hzero v
  have houtput : nativeConeExtendedHessian L hnu.ne' z0 A hA hreg v.val =
      (coneSmoothCoordinateDivergence L hnu.ne' z0 cov hcov u.val.2,
        nativeSmoothHodgeD1 L hnu.ne' z0 cov hcov u.val.2) := by
    rw [show v.val = (0, u.val.2) from nativeCompactOneFormCore_val L (nu : ℝ) z0 u]
    change coneSmoothExtendedHessian L hnu.ne' z0 cov hcov (0, u.val.2) = _
    rw [coneSmoothExtendedHessian_apply]
    simp only [map_zero, neg_zero, zero_add]
  dsimp only at hpair ⊢
  rw [houtput] at hpair
  refine ⟨hpair.1, hpair.2.symm.trans ?_⟩
  simpa only [inner_zero_left] using htest

#print axioms scalarZero_native_core_pairing_integral
#print axioms actualBoundaryOneFormValue
#print axioms actualBoundaryOneFormKernel_weak_closed
end KnotHolonomy.ContractRevision20261031.ActualBoundaryOneFormWeakClosed
end
