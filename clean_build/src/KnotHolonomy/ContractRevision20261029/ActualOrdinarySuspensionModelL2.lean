import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCovariantModel

/-! Compact ordinary model L2 of the SAME original signed suspension
and its whole source encoding. Only original boundary Hilbert L2 and the
genuine compact temporal cutoff enter; no spatial regularity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinarySuspensionModelL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualRoughEndNormalL2 ActualNormalFullSourcePairing
open ActualOrdinaryCovariantModel

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

include hS in
theorem actualSignedBoundarySuspension_ordinary_model_memLp
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (c : ℝ) (hc : c*c=1)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    MemLp (actualOrdinaryModelTensor S q (actualSignedBoundarySuspension S c circle0 side anchor u chi))
      2 (volume.restrict P) := by
  obtain ⟨hm,hLp⟩ := actualSignedBoundaryInput_measurable_memLp S hS c hc side u chi hchi hcchi
  apply actualOrdinaryModelTensor_compact_memLp S q
    (actualSignedBoundarySuspension S c circle0 side anchor u chi) P hP hPQ
  intro index out
  exact actualRoughEnd_chartCoefficient_locallyL2 S hS circle0 side anchor _ hm hLp
    q index out P hP hPQ

include hS in
theorem actualPhysicalFullSource_ordinary_model_memLp
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi) (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q) :
    MemLp (actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime))
      2 (volume.restrict P) := by
  have hc : (if side then (1 : ℝ) else -1)*(if side then 1 else -1)=1 := by cases side <;> norm_num
  obtain ⟨hm,hLp⟩ := actualSignedFullSourceInput_measurable_memLp S hS _ hc side u w chi chiTime hchi hchiTime hcchi
  apply actualOrdinaryModelTensor_compact_memLp S q
    (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime) P hP hPQ
  intro index out
  exact actualRoughEnd_chartCoefficient_locallyL2 S hS circle0 side anchor _ hm hLp
    q index out P hP hPQ

#print axioms actualSignedBoundarySuspension_ordinary_model_memLp
#print axioms actualPhysicalFullSource_ordinary_model_memLp
end KnotHolonomy.ContractRevision20261029.ActualOrdinarySuspensionModelL2
end
