import KnotHolonomy.ContractRevision20261021.ActualHodgeNativeSlices
import KnotHolonomy.ContractRevision20261029.ActualPhysicalParallelTargetJet
import KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeJetMatrix

/-! Reuse the proved all-order physical Hodge identity on the SAME first
covariant jet. A smooth selfdual test has selfdual alternating derivative
slices. Actual product-frame row identities follow from the original
Hodge matrix and orientation; no derivative regularity of the unknown
is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualSelfDualNativeFirstJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFirstJetCurvature NativeWeakCurvatureConstruction
open NativeProductEndSmoothOneForm NativeProductEndTangentBasis NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualHodgeNativeSlices
open KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
open KnotHolonomy.ContractRevision20261021.ActualTwoFormNativeSlice
open KnotHolonomy.ContractRevision20261021.ActualNativeJetSlotAlgebra
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualSeamOrientationMatching

universe u
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
  (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

/-- No new Hodge commutation proof: specialize the existing same-jet theorem. -/
theorem actualSelfDual_nativeJetSlice
    (F : ASDClosedGraph.TwoForm E)
    (hF : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap))
    (hself : ∀ x, ASDGeometry.hodgeAt G g x (F x) = F x)
    (j : ℕ) (q : ASDGeometry.Complement G) (leading : Fin j → TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ASDGeometry.hodgeAt G g q
      (actualTwoFormNativeSlice E J g Aref Dref ASDDomains.coefficientBasis F hF j q leading) =
        actualTwoFormNativeSlice E J g Aref Dref ASDDomains.coefficientBasis F hF j q leading := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have he : (fun x => ASDGeometry.hodgeAt G g x (F x)) = F := funext hself
  have hh := actualHodge_nativeJetSlice_eq E J ASDDomains.coefficientBasis g Aref Dref F hF j q leading
  simpa only [he] using hh.symm

theorem actualTwoFormNativeSlice_first_apply
    (F : ASDClosedGraph.TwoForm E)
    (hF : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel (fun x => (F x).toContinuousMultilinearMap))
    (q : ASDGeometry.Complement G) (X Y Z : TangentSpace (𝓡 4) q) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    actualTwoFormNativeSlice E J g Aref Dref ASDDomains.coefficientBasis F hF 1 q
      (fun _ => X) ![Y,Z] =
        nativeCovariantTensor AdjointModel g Dref.val
          (fun x => (F x).toContinuousMultilinearMap) hF q ![X,Y,Z] := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  rw [actualTwoFormNativeSlice_apply]
  rfl

section Frame
variable {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

include hS in
theorem actualPhysicalSelfDualFrame_highRows
    (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (F : TangentSpace (𝓡 4) (nativeProductEndPoint S.completion side p) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (nativeProductEndPoint S.completion side p))
    (hself : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (nativeProductEndPoint S.completion side p) F = F) :
    let e := fun i => actualParallelEndFrame S.completion nu z0 side anchor i
      (nativeProductEndPoint S.completion side p)
    F ![e 2,e 3] = (if side then (1 : ℝ) else -1) • F ![e 0,e 1] ∧
    F ![e 3,e 1] = (if side then (1 : ℝ) else -1) • F ![e 0,e 2] ∧
    F ![e 1,e 2] = (if side then (1 : ℝ) else -1) • F ![e 0,e 3] := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  have hH := actualHodgeAt_productEndFrame S.completion nu z0 side (p.1.val,p.2) hp
    S.metricData hS.metric ht F
  have hsign := actualProductEndOrientationSign_value disk S.completion nu hS.metric.1 z0 side
    (p.1.val,p.2) hp
  erw [hself] at hH
  rw [hsign] at hH
  have h3 := congrFun hH (3 : Fin 6)
  have h4 := congrFun hH (4 : Fin 6)
  have h5 := congrFun hH (5 : Fin 6)
  norm_num [actualTwoFormFrameCoefficient,ASDGeometry.complementaryPair,
    ASDGeometry.pairFirst,ASDGeometry.pairSecond] at h3 h4 h5
  dsimp only
  simp only [actualParallelEndFrame_atPoint]
  erw [h3,h4,h5]
  simp only [ite_smul,one_smul,neg_one_smul]
  exact ⟨rfl,rfl,rfl⟩
end Frame

#print axioms actualSelfDual_nativeJetSlice
#print axioms actualTwoFormNativeSlice_first_apply
#print axioms actualPhysicalSelfDualFrame_highRows
end KnotHolonomy.ContractRevision20261029.ActualSelfDualNativeFirstJet
end
