import KnotHolonomy.ContractRevision20261029.ActualSelfDualNativeFirstJet
import KnotHolonomy.ContractRevision20261029.ActualParallelTimeSelfDualAlgebra

/-! The original physical transpose, contracted with the actual scalar /
selfdual test, is the intrinsic scalar derivative plus twice the SAME
covariant two-form divergence. Every algebraic row premise is supplied
from the original alternating map and the existing Hodge-jet theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualPhysicalTargetTransposeContraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndSmoothOneForm NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualPhysicalTargetTestConstruction ActualPhysicalParallelTargetJet
open ActualSelfDualNativeFirstJet ActualParallelTimeSelfDualAlgebra ActualPhysicalTransposeJetMatrix

section Alternation
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

theorem actualTwoForm_diagonal (F : V [⋀^Fin 2]→L[ℝ] W) (v : V) :
    F ![v,v] = 0 := F.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)

theorem actualTwoForm_skew (F : V [⋀^Fin 2]→L[ℝ] W) (v w : V) :
    F ![w,v] = -F ![v,w] := by
  have he : (![v,w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w,v] := by
    funext i
    fin_cases i <;> simp
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap,he] using
    F.toAlternatingMap.map_swap (v := ![v,w]) (i := 0) (j := 1) (by decide)
end Alternation

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualPhysicalTargetTest_jet_contraction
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
    (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let q := nativeProductEndPoint S.completion side p
    let e := actualParallelEndFrame S.completion nu z0 side anchor
    (∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
      actualFirstJetTensor AdjointModel S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
        (actualTargetDualTestOneForm S.bundle S.metricData.metric Z f F) q ![e d q,e r q]) =
      S.nativeAdjoint.val f q (e i q) + (2 : ℝ) • ∑ d : Fin 4,
        nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
          (fun x => (F x).toContinuousMultilinearMap) hF q ![e d q,e d q,e i q] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let q := nativeProductEndPoint S.completion side p
  let e := actualParallelEndFrame S.completion nu z0 side anchor
  let DF := fun d j k => nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val
    (fun x => (F x).toContinuousMultilinearMap) hF q ![e d q,e j q,e k q]
  let SF := fun d => actualTwoFormNativeSlice S.bundle S.adjoint S.metricData.metric
    S.reference S.nativeAdjoint ASDDomains.coefficientBasis F hF 1 q (fun _ => e d q)
  have he (d j k : Fin 4) : SF d ![e j q,e k q] = DF d j k :=
    actualTwoFormNativeSlice_first_apply S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint F hF q (e d q) (e j q) (e k q)
  have hd (d j : Fin 4) : DF d j j = 0 := by
    rw [← he]
    exact actualTwoForm_diagonal (SF d) (e j q)
  have hs (d j k : Fin 4) : DF d k j = -DF d j k := by
    rw [← he,← he]
    exact actualTwoForm_skew (SF d) (e j q) (e k q)
  have hselfD (d : Fin 4) : ASDGeometry.hodgeAt S.completion S.metricData.metric q (SF d) = SF d :=
    actualSelfDual_nativeJetSlice S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
      F hF hself 1 q (fun _ => e d q)
  have hrows (d : Fin 4) := actualPhysicalSelfDualFrame_highRows S hS z0 side anchor p ht (SF d) (hselfD d)
  have h23 (d : Fin 4) : DF d 2 3 = (if side then (1 : ℝ) else -1) • DF d 0 1 := by
    rw [← he,← he]
    exact (hrows d).1
  have h31 (d : Fin 4) : DF d 3 1 = (if side then (1 : ℝ) else -1) • DF d 0 2 := by
    rw [← he,← he]
    exact (hrows d).2.1
  have h12 (d : Fin 4) : DF d 1 2 = (if side then (1 : ℝ) else -1) • DF d 0 3 := by
    rw [← he,← he]
    exact (hrows d).2.2
  simp_rw [actualPhysicalTargetTest_firstJet S hS z0 side anchor p ht Z hZ heZ f hf F hF]
  exact actualParallelTimeSelfDual_jet_contraction_of_rows (if side then 1 else -1)
    (fun d => S.nativeAdjoint.val f q (e d q)) DF hd hs h23 h31 h12 i

#print axioms actualTwoForm_diagonal
#print axioms actualTwoForm_skew
#print axioms actualPhysicalTargetTest_jet_contraction
end KnotHolonomy.ContractRevision20261029.ActualPhysicalTargetTransposeContraction
end
