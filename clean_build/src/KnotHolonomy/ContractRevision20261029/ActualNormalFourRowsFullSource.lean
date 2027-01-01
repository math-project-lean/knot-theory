import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTensorInverse
import KnotHolonomy.ContractRevision20261029.ActualNormalRowSourcePairing
import KnotHolonomy.ContractRevision20261029.ActualNormalFrozenWeakTensor

/-! The original four normal source rows identify the FULL physical
trace and selfdual antisymmetric derivative of the SAME normal tensor.
Only pointwise algebra is used; the normal tensor need not be a classical
derivative.  No orthogonality of the fixed frozen frame is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalFourRowsFullSource
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverTangentBasis
open NativeWeakCurvatureConstruction NativeMetricCoordinates NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open ActualFrozenTwoTensorTrace ActualNormalPhysicalFourRowDictionary ActualNormalPhysicalSelfDualRows
open ActualNormalPhysicalTensorInverse ActualNormalFrozenWeakTensor ActualNormalCoulombCoefficients
open ActualSelfDualTarget ActualNormalDualRowTests ActualNormalRowSourcePairing
open ActualSupportedEndSuspension ActualSupportedEndSource

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

/-- A pointwise auxiliary extension used only to call the already proved
physical dictionary at one point. It asserts no global regularity. -/
private def pointTensorField {p : ℕ} (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) : CovariantTensor S.bundle p := by
  classical
  exact Function.update 0 (coverPoint nu (S.atlas.charts s).chart z) (actualNormalPointTensor S hS s z D)

private theorem pointTensorField_at {p : ℕ} (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    pointTensorField S hS s z D (coverPoint nu (S.atlas.charts s).chart z) =
      actualNormalPointTensor S hS s z D := by
  classical
  exact Function.update_self _ _ _

private theorem pointTensorField_pullback {p : ℕ} (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    nativeNormalTensorPullback S s (pointTensorField S hS s z D) z.val = D := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [nativeNormalTensorPullback_offAxis,pointTensorField_at]
  exact actualNormalPointTensor_apply S hS s z D v

def actualNormalPointSelfDual (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :
    TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z) :=
  let A := antisymmetricDerivative _ (actualNormalPointTensor S hS s z D)
  (1/2 : ℝ) • (A+ASDGeometry.hodgeAt S.completion S.metricData.metric _ A)

theorem actualNormalPointSelfDual_isSelfDual (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric _ (actualNormalPointSelfDual S hS s z D) =
      actualNormalPointSelfDual S hS s z D := by
  unfold actualNormalPointSelfDual
  rw [nativeHodgeAt_smul,nativeHodgeAt_add,actualHodgeAt_twice,add_comm]

theorem actualNormalTensorFrozenArray_frame (s : Completion.Surface disk) (z0 : Model 4)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) (i j : Fin 4) :
    actualNormalTensorFrozenArray S s z0 D i j = D ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j] :=
  (twoTensor_fixed_coordinates D (EuclideanSpace.basisFun (Fin 4) ℝ)
    (nativeNormalFrozenFrameMatrix S s z0) i j).symm

theorem actualNormalPoint_fourRows (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) :
    normalFourJetReadout S s z0 z.val (actualNormalTensorFrozenArray S s z0 D) =
      Fin.cases ((S.atlas.charts s).fiberIsometry z
        (∑ i : Fin 4, actualNormalPointTensor S hS s z D
          ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
            metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i]))
        (fun r => (S.atlas.charts s).fiberIsometry z ((2 : ℝ) •
          actualNormalPointSelfDual S hS s z D
            ![normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairFirst (fourRowLowIndex r)),
              normalFrozenPhysicalFrame S s z0 z (ASDGeometry.pairSecond (fourRowLowIndex r))])) := by
  have hh := actualPhysicalFourRows_normal_frozen S hS s z0 hz0 (pointTensorField S hS s z D) z
  have hf : normalFrozenTensorArray S s z0 (pointTensorField S hS s z D) z.val =
      actualNormalTensorFrozenArray S s z0 D := by
    funext i j
    rw [normalFrozenTensorArray,pointTensorField_pullback,actualNormalTensorFrozenArray_frame]
  simpa only [hf,pointTensorField_at,ASDClosedGraph.selfDualPart,actualNormalPointSelfDual] using hh

theorem actualNormal_full_source_of_rows (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (b : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (B : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (hB : ASDGeometry.hodgeAt S.completion S.metricData.metric _ B = B)
    (hrows : ∀ r, actualNormalSourceFourRows S s z0 z b B r = actualCoulombTargetSign r •
      normalFourJetReadout S s z0 z.val (actualNormalTensorFrozenArray S s z0 D) r) :
    (∑ i : Fin 4, actualNormalPointTensor S hS s z D
      ![metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i,
        metricFrame S.metricData.metric (coverPoint nu (S.atlas.charts s).chart z) i]) = b ∧
      actualNormalPointSelfDual S hS s z D = B := by
  have hr (r : Fin 4) := hrows r
  simp only [actualNormalPoint_fourRows S hS s z0 hz0 z D] at hr
  refine ⟨?_,?_⟩
  · have hh := hr 0
    simp only [actualNormalSourceFourRows,Fin.cases_zero,actualCoulombTargetSign,ite_true,neg_one_smul] at hh
    exact ((S.atlas.charts s).fiberIsometry z).injective (neg_inj.mp hh).symm
  · apply actualNormalSelfDual_eq_of_three_rows S hS s z0 hz0 z _ B
      (actualNormalPointSelfDual_isSelfDual S hS s z D) hB
    intro r
    have hh := hr r.succ
    simp only [actualNormalSourceFourRows,Fin.cases_succ,actualCoulombTargetSign,
      Fin.succ_ne_zero,ite_false,one_smul] at hh
    have hv := congrArg (fun t : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z) => (1/2 : ℝ) • t)
      (((S.atlas.charts s).fiberIsometry z).injective hh)
    norm_num only [smul_smul,show (1/2 : ℝ)*2=1 by norm_num,one_smul] at hv
    fin_cases r <;>
      simpa [fourRowLowIndex,ASDGeometry.pairFirst,ASDGeometry.pairSecond] using hv.symm

include hS in
theorem actualSignedEndTwoSource_selfDualAt_all
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (q : ASDGeometry.Complement S.completion) :
    ∃ B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] Fiber S.bundle q,
      B.toContinuousMultilinearMap = actualSignedEndTwoSource S (if side then 1 else -1)
        circle0 side anchor u w chi chiTime q ∧ ASDGeometry.hodgeAt S.completion S.metricData.metric q B=B := by
  classical
  by_cases hq : q ∈ actualPhysicalTailSet S side
  · exact actualSignedEndTwoSource_selfDualAt S hS circle0 side anchor u w chi chiTime q hq
  · refine ⟨0,?_,nativeHodgeAt_zero _ _ _⟩
    simp only [actualSignedEndTwoSource,actualEndTailZeroExtension,if_neg hq]
    rfl

#print axioms actualNormalPoint_fourRows
#print axioms actualNormal_full_source_of_rows
#print axioms actualSignedEndTwoSource_selfDualAt_all
end KnotHolonomy.ContractRevision20261029.ActualNormalFourRowsFullSource
end
