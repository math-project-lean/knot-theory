import KnotHolonomy.ContractRevision20261029.ActualPhysicalTargetTransposeContraction
import KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeOriginalFiber

/-! The actual maximal pairing, for the explicitly constructed smooth
target-dual test, has the intrinsic scalar/two-form adjoint expression.
The rough field is the same signed suspension; it is never differentiated. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicTranspose
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualPhysicalTargetTestConstruction ActualPhysicalParallelTargetJet
open ActualPhysicalTargetTransposeContraction ActualPhysicalTransposeJetMatrix
open ActualPhysicalMaximalWeakPairing ActualPhysicalTransposeOriginalFiber ActualSupportedEndSuspension

section Finite
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem actualFiniteMatrixPairing (A : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (alpha : Fin 4 → W) (J : Fin 4 → Fin 4 → W) :
    (∑ r : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4, A r i d * inner ℝ (alpha i) (J d r)) =
      ∑ i : Fin 4, inner ℝ (alpha i) (∑ r : Fin 4, ∑ d : Fin 4, A r i d • J d r) := by
  simp only [inner_sum,real_inner_smul_right]
  calc
    _ = ∑ r : Fin 4, ∑ i : Fin 4, ∑ d : Fin 4, A r i d * inner ℝ (alpha i) (J d r) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm
end Finite

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualPhysicalTransposePairing_targetDual
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (Z : ASDConfiguration.VectorField (G := S.completion))
    (hZ : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) _)))
    (heZ : Z =ᶠ[𝓝 (nativeProductEndPoint S.completion side p)]
      actualParallelEndFrame S.completion nu z0 side anchor 0)
    (f : Section S.bundle) (hf : SmoothSection S.bundle S.adjoint f)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap))
    (hself : ∀ x, ASDGeometry.hodgeAt S.completion S.metricData.metric x (F x) = F x)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side)
    (hfC : ∀ q ∉ C, f q = 0) (hFC : ∀ q ∉ C, F q = 0)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let a := actualTargetDualTestOneForm S.bundle S.metricData.metric Z f F
    let ha := actualTargetDualTestOneForm_smooth S.bundle S.adjoint S.metricData.metric Z hZ f hf F hF
    let hsupp := actualTargetDualTestOneForm_support S.bundle S.metricData.metric Z f F C hfC hFC
    let q := nativeProductEndPoint S.completion side p
    let e := actualParallelEndFrame S.completion nu z0 side anchor
    let alpha := actualSignedBoundarySuspension S (if side then 1 else -1) z0 side anchor u chi
    actualPhysicalTransposePairing S hS z0 side anchor a ha C hC hCend hsupp u chi q =
      -(∑ i : Fin 4, inner ℝ (alpha q (fun _ : Fin 1 => e i q))
        (S.nativeAdjoint.val f q (e i q) + (2 : ℝ) • ∑ d : Fin 4,
          nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
            (fun x => (F x).toContinuousMultilinearMap) hF q ![e d q,e d q,e i q])) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  rw [actualPhysicalTransposePairing_originalFiber S hS z0 side anchor _ _ C hC hCend _ u chi
    _ ⟨p,ht,rfl⟩,actualFiniteMatrixPairing]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPhysicalTargetTest_jet_contraction S hS z0 side anchor p ht Z hZ heZ f hf F hF hself i]

#print axioms actualFiniteMatrixPairing
#print axioms actualPhysicalTransposePairing_targetDual
end KnotHolonomy.ContractRevision20261029.ActualPhysicalIntrinsicTranspose
end
