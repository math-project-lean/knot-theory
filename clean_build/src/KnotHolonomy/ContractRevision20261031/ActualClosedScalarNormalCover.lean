import KnotHolonomy.ContractRevision20261031.ActualClosedScalarWeakParallel

/-!
Reuse of the existing actual full-cover regularity for the scalar projection
of the same original closed boundary kernel. Maximal-graph membership is
proved from original flatness and self-adjointness; it is not a new input.
The resulting tensor remains the literal signed boundary suspension.
SOURCE ONLY until matching native/recursive-axiom verification.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold LinearPMap

namespace KnotHolonomy.ContractRevision20261031.ActualClosedScalarNormalCover
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open KnotHolonomy.ContractRevision20261029
open NativeFlatHessianCoreEnergy NativeFlatClosedKernelSplit NativeClosedHessianKernelProjection
open ActualSupportedEndSuspension ActualMaximalNormalFullCoverH1
open KnotHolonomy.ContractRevision20261030.ActualBoundaryNativeSelfAdjoint

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

theorem actual_closedKernel_scalar_maximalGraph
    (hAb : AbelianBoundary S) (side : Bool) (z0 : Circle)
    (eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (heta : eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) z0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker) :
    (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) eta, 0) ∈
      (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
        (Nat.cast_pos.mpr hS.metric.1) z0 (S.boundary side).val
        (S.boundary side).property.1 (S.boundary side).property.2)†.graph := by
  have hflat : ∀ p, complementCurvature (ASDGeometry.endKnot (K := K) side)
      (S.boundary side).val p = 0 := by
    intro p
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact (hAb side).1 p v w
  have hk := (nativeClosedHessian_mem_kernel_iff _ _ _ _ _ _ _).mp heta
  have hp := nativeFlat_closedKernel_scalar_projection
    (ASDGeometry.endKnot (K := K) side) (Nat.cast_pos.mpr hS.metric.1) z0
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 hflat eta hk
  rw [LinearPMap.isSelfAdjoint_def.mp (actualNativeClosedConeHessian_selfAdjoint S hS z0 side)]
  exact hp

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- The neighborhood is supplied by original geometry before eta and the
cutoff. This is full-cover H1, including the actual normal axis. -/
theorem actual_closedKernel_scalar_fullCover_H1
    (hAb : AbelianBoundary S) (side : Bool) (circle0 : Circle)
    (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface d) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ Q : Set (Model 4), IsOpen Q ∧ z0 ∈ Q ∧ Q ⊆ U ∧
      ∀ (eta : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)),
        eta ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
          (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2).ker →
        ∀ chi chiTime : ℝ → ℝ,
          (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
          tsupport chi ⊆ Ioi (1 : ℝ) →
          ∀ L : (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ,
            nativeLocalFourierSobolev Q (fun z => L
              (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S
                (if side then 1 else -1) circle0 side anchor
                (nativeScalarHilbertProjection (ASDGeometry.endKnot (K := K) side) (nu : ℝ) eta)
                chi) z)) 1 := by
  obtain ⟨Q, hQ, hzQ, hQU, hgain⟩ := actualMaximalNormalFullCover_tensor_readouts_H1
    S hS circle0 side anchor s z0 U hU hUcover hz0
  refine ⟨Q, hQ, hzQ, hQU, ?_⟩
  intro eta heta chi chiTime hchi hchiTime hc hsub L
  exact hgain _ 0 chi chiTime hchi hchiTime hc
    (actual_closedKernel_scalar_maximalGraph S hS hAb side circle0 eta heta) hsub L

#print axioms actual_closedKernel_scalar_maximalGraph
#print axioms actual_closedKernel_scalar_fullCover_H1
end KnotHolonomy.ContractRevision20261031.ActualClosedScalarNormalCover
end
