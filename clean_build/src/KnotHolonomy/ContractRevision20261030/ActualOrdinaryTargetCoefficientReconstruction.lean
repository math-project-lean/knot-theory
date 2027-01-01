import KnotHolonomy.ContractRevision20261030.ActualOrdinaryAdjointScalarData
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryRowTestReadback

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The required inverse direction from actual density-dual values to the
SAME original scalar and rank-two H0 coefficients. The original six-pair
expansion reconstructs all sixteen ordered entries. The genuine target
supplies alternation/self-duality, and the original chart density stays
positive only on its actual chart target. No replacement norm is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryTargetCoefficientReconstruction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeAdjointChartIsometry
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261021.ActualHodgeSmoothTensor
open KnotHolonomy.ContractRevision20261029
open ActualCanonicalChartLinear ActualOrdinaryChartCoefficients ActualOrdinaryIntrinsicPairing
open ActualOrdinaryRowTestModels ActualOrdinaryRowTestReadback ActualOrdinaryDualRowTests
open ActualNormalRowTestModels ActualSelfDualMetricDualPairing ActualOrdinaryRankTwoGreen
open ActualOrdinaryRankTwoIntegration
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder ActualGenuineTargetSelfDualL2
open ActualCanonicalH0PhysicalReadout ActualOrdinaryTargetDualRows ActualOrdinaryDualScalarL2
open ActualOrdinaryAdjointPairingReadout ActualOrdinaryAdjointScalarData

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

def actualOrdinaryRawDualRowCoefficient
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (k : Fin 6) (z : Model 4) : ℝ :=
  Fin.cases 0 (fun i =>
    let alpha := actualOrdinaryMetricDualFrozen S q z0 (ASDGeometry.pairFirst (fourRowLowIndex i)) z
    let beta := actualOrdinaryMetricDualFrozen S q z0 (ASDGeometry.pairSecond (fourRowLowIndex i)) z
    let a := EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k)
    let b := EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)
    alpha a * beta b-alpha b * beta a) r

def actualOrdinaryDualReconstructionCoefficient
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (r : Fin 4) (k : Fin 6) (z : Model 4) : ℝ :=
  (1/2 : ℝ) * (actualOrdinaryRawDualRowCoefficient S q z0 r k z +
    ∑ l : Fin 6, nativeChartHodgeCoefficient S.completion S.metricData.metric q z k l *
      actualOrdinaryRawDualRowCoefficient S q z0 r l z)

def actualOrdinaryOrderedDualCoefficient
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (i j r : Fin 4) (z : Model 4) : ℝ :=
  ∑ k : Fin 6, pairEntryWeight i j k * actualOrdinaryDualReconstructionCoefficient S q z0 r k z

def actualOrdinaryTargetRecoveryCoefficient
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (index : Fin 2 → Fin 4) (r : Fin 4) (z : Model 4) : ℝ :=
  actualOrdinaryOrderedDualCoefficient S q z0 (index 0) (index 1) r z *
    (ordinaryVolumeDensity S.metricData.metric q z)⁻¹

theorem actualOrdinaryRawDualRowCoefficient_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (r : Fin 4) (k : Fin 6) :
    ContDiffOn ℝ ∞ (actualOrdinaryRawDualRowCoefficient S q z0 r k)
      (extChartAt (𝓡 4) q).target := by
  refine Fin.cases contDiffOn_const (fun i => ?_) r
  exact (((actualOrdinaryMetricDualFrozen_contDiffOn S q z0 _).clm_apply contDiffOn_const).mul
    ((actualOrdinaryMetricDualFrozen_contDiffOn S q z0 _).clm_apply contDiffOn_const)).sub
      (((actualOrdinaryMetricDualFrozen_contDiffOn S q z0 _).clm_apply contDiffOn_const).mul
        ((actualOrdinaryMetricDualFrozen_contDiffOn S q z0 _).clm_apply contDiffOn_const))

theorem actualOrdinaryDualReconstructionCoefficient_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (r : Fin 4) (k : Fin 6) :
    ContDiffOn ℝ ∞ (actualOrdinaryDualReconstructionCoefficient S q z0 r k)
      (extChartAt (𝓡 4) q).target := by
  apply contDiffOn_const.mul
  apply (actualOrdinaryRawDualRowCoefficient_contDiffOn S q z0 r k).add
  apply ContDiffOn.sum
  intro l _
  exact (nativeChartHodgeCoefficient_contDiffOn S.completion S.metricData.metric q k l).mul
    (actualOrdinaryRawDualRowCoefficient_contDiffOn S q z0 r l)

theorem actualOrdinaryTargetRecoveryCoefficient_contDiffOn
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (index : Fin 2 → Fin 4) (r : Fin 4) :
    ContDiffOn ℝ ∞ (actualOrdinaryTargetRecoveryCoefficient S q z0 index r)
      (extChartAt (𝓡 4) q).target := by
  apply ContDiffOn.mul
  · apply ContDiffOn.sum
    intro k _
    exact contDiffOn_const.mul (actualOrdinaryDualReconstructionCoefficient_contDiffOn S q z0 r k)
  · exact (ordinaryVolumeDensity_contDiffOn S.metricData.metric q).inv
      (fun z hz => (Real.sqrt_pos.mpr (actualChartMetric_det_pos S.metricData.metric q z hz)).ne')

theorem actualOrdinaryDualRow_chart_coefficient
    (q : ASDGeometry.Complement S.completion) (z0 z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (r : Fin 4) (xi : AdjointModel) (k : Fin 6) :
    chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
      (actualOrdinaryRowTwoTest S q z0 z hz r xi
        ![chartFrame q z (ASDGeometry.pairFirst k),chartFrame q z (ASDGeometry.pairSecond k)]) =
      actualOrdinaryDualReconstructionCoefficient S q z0 r k z • xi := by
  let x := (extChartAt (𝓡 4) q).symm z
  let I := chartIsometry S.bundle S.adjoint q x hz.2
  let A := actualOrdinaryRowRawTwoTest S q z0 z hz r xi
  have hraw (l : Fin 6) : I (actualTwoFormFrameCoefficient A (chartFrame q z) l) =
      actualOrdinaryRawDualRowCoefficient S q z0 r l z • xi := by
    have hh := actualOrdinaryRowRawTwoTest_basis S q z0 z hz r (fun _ => xi)
      ![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l]
    have ht : (fun j : Fin 2 => chartFrame q z
        (![ASDGeometry.pairFirst l,ASDGeometry.pairSecond l] j)) =
        ![chartFrame q z (ASDGeometry.pairFirst l),chartFrame q z (ASDGeometry.pairSecond l)] := by
      funext j; fin_cases j <;> rfl
    rw [ht] at hh
    refine hh.trans ?_
    refine Fin.cases ?_ (fun i => ?_) r
    · simp only [actualOrdinaryRowRawTwoModel,actualOrdinaryRawDualRowCoefficient,
        Fin.cases_zero,ContinuousMultilinearMap.zero_apply,zero_smul]
    · simp only [actualOrdinaryRowRawTwoModel,actualOrdinaryRawDualRowCoefficient,
        Fin.cases_succ,ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
        ContinuousAlternatingMap.smulRight_apply,realCovectorWedge_apply]
      congr 1
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
  have hhalf : actualOrdinaryRowTwoTest S q z0 z hz r xi =
      (1/2 : ℝ) • (A+ASDGeometry.hodgeAt S.completion S.metricData.metric x A) := by
    dsimp only [A]
    refine Fin.cases ?_ (fun i => rfl) r
    simp only [actualOrdinaryRowTwoTest,actualOrdinaryRowRawTwoTest,Fin.cases_zero,
      nativeHodgeAt_zero,zero_add,smul_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    change (0 : Fiber S.bundle x) = (1/2 : ℝ) • (0 : Fiber S.bundle x)
    exact (smul_zero (1/2 : ℝ)).symm
  have hH := nativeHodgeAt_chartCoefficients S.completion S.metricData.metric q z hz.1 A k
  rw [hhalf]
  change I ((1/2 : ℝ) • (actualTwoFormFrameCoefficient A (chartFrame q z) k +
    actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt S.completion S.metricData.metric x A)
      (chartFrame q z) k)) = _
  rw [hH,map_smul,map_add,map_sum,hraw]
  simp only [map_smul,hraw,smul_smul,←Finset.sum_smul,←add_smul,
    actualOrdinaryDualReconstructionCoefficient]

theorem actualOrdinarySelfDual_ordered_coefficient_reconstruct
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (p0 : Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (F : TangentSpace (𝓡 4) ((extChartAt (𝓡 4) q).symm z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle ((extChartAt (𝓡 4) q).symm z))
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      ((extChartAt (𝓡 4) q).symm z) F = F) (i j : Fin 4) :
    chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
      (F ![chartFrame q z i,chartFrame q z j]) =
      ∑ r : Fin 4, actualOrdinaryOrderedDualCoefficient S q z0 i j r z •
        actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F r := by
  let I := chartIsometry S.bundle S.adjoint q ((extChartAt (𝓡 4) q).symm z) hz.2
  let v := actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz p0 F
  have hsix (k : Fin 6) : I (actualTwoFormFrameCoefficient F (chartFrame q z) k) =
      ∑ r : Fin 4, actualOrdinaryDualReconstructionCoefficient S q z0 r k z • v r := by
    have hsum := actualOrdinaryTargetDualCoordinates_two S q z0 hz0 z hz p0 F hF
    have he := congrArg (fun A => I
      (A ![chartFrame q z (ASDGeometry.pairFirst k),chartFrame q z (ASDGeometry.pairSecond k)])) hsum
    rw [ContinuousAlternatingMap.sum_apply,map_sum] at he
    calc
      _ = ∑ r : Fin 4, I (actualOrdinaryRowTwoTest S q z0 z hz r (v r)
          ![chartFrame q z (ASDGeometry.pairFirst k),chartFrame q z (ASDGeometry.pairSecond k)]) := he.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        exact actualOrdinaryDualRow_chart_coefficient S q z0 z hz r (v r) k
  change I (F ![chartFrame q z i,chartFrame q z j]) =
    ∑ r : Fin 4, actualOrdinaryOrderedDualCoefficient S q z0 i j r z • v r
  rw [actualTwoForm_pairExpansion F (chartFrame q z) i j,map_sum]
  simp only [map_smul,hsix,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [←Finset.sum_smul]
  rfl

include hS in
theorem actualOrdinaryTargetScalar_coefficient_reconstruct
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (y : actualAuxiliaryTarget S)
    (index : Fin 0 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) q).target) :
    actualCanonicalChartScalar S hS q 0 0 0 index out (actualLowerTargetScalarH0 S y) z =
      -(ordinaryVolumeDensity S.metricData.metric q z)⁻¹ *
        actualReferenceOrdinaryAdjointValue S hS q z0 y out 0 z := by
  have he : index = Fin.elim0 := Subsingleton.elim _ _
  rw [he]
  simp only [actualReferenceOrdinaryAdjointValue,actualH0OrdinaryDualScalar,
    ActualH0OrdinaryReadouts.actualH0OrdinarySourceRows,
    ActualOrdinaryMaximalL2.actualOrdinaryScalarSourceRows,Fin.cases_zero,
    actualCanonicalChartScalar]
  have hd : ordinaryVolumeDensity S.metricData.metric q z ≠ 0 :=
    (Real.sqrt_pos.mpr (actualChartMetric_det_pos S.metricData.metric q z hz)).ne'
  field_simp [hd] <;> ring

include hS in
theorem actualOrdinaryTargetTwo_coefficient_reconstruct_ae
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (y : actualAuxiliaryTarget S) (index : Fin 2 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q →
        actualCanonicalChartScalar S hS q 2 0 0 index out (actualLowerTargetTwoH0 S y) z =
          ∑ r : Fin 4, actualOrdinaryTargetRecoveryCoefficient S q z0 index r z *
            actualReferenceOrdinaryAdjointValue S hS q z0 y out r z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let v0 := actualLowerTargetScalarH0 S y
  let v2 := actualLowerTargetTwoH0 S y
  let A : CovariantTensor S.bundle 0 := actualCanonicalTensor S hS 0 0 0 v0
  obtain ⟨F,hF,hFcoef⟩ := actualAuxiliaryTarget_exists_selfDual_representative S y
  have hFphys : KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 0 (fun _ => 1) v2
      (fun x => (F x).toContinuousMultilinearMap) := by
    filter_upwards [hFcoef] with x hx
    change nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun x => (F x).toContinuousMultilinearMap) x = (1 : ℝ) • v2.val 0 x
    rw [(actualLowerTargetH0_zeroJets S y).2,one_smul]
    exact hx
  have hc := actualCanonicalH0_chart_eq_physical_ae S hS 2 v2
    (fun x => (F x).toContinuousMultilinearMap) hFphys q index out
  have hr := actualH0OrdinaryDualScalar_physical_ae S hS q z0 hz0 v0 v2 A F
    (actualCanonicalH0_physical S hS 0 v0) hFphys
  filter_upwards [hc,hr] with z hzc hzr
  intro hz
  let x := (extChartAt (𝓡 4) q).symm z
  have htup : (fun j : Fin 2 => chartFrame q z (index j)) =
      ![chartFrame q z (index 0),chartFrame q z (index 1)] := by
    funext j; fin_cases j <;> rfl
  rw [hzc hz,←ordinaryTensorCoefficient_repr S q
    (fun x => (F x).toContinuousMultilinearMap) index out z hz,
    ordinaryTensorCoefficient_isometry S q _ index z hz,htup]
  change ASDDomains.coefficientBasis.repr
    (chartIsometry S.bundle S.adjoint q x hz.2
      ((F x) ![chartFrame q z (index 0),chartFrame q z (index 1)])) out = _
  have hrec := congrArg (fun w : AdjointModel => ASDDomains.coefficientBasis.repr w out)
    (actualOrdinarySelfDual_ordered_coefficient_reconstruct S q z0 hz0 z hz
      (A x Fin.elim0) (F x) (hF x) (index 0) (index 1))
  refine hrec.trans ?_
  rw [map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul,Finsupp.smul_apply]
  change actualOrdinaryOrderedDualCoefficient S q z0 (index 0) (index 1) r z *
    ASDDomains.coefficientBasis.repr
      (actualOrdinaryTargetDualCoordinates S q z0 hz0 z hz (A x Fin.elim0) (F x) r) out =
    actualOrdinaryOrderedDualCoefficient S q z0 (index 0) (index 1) r z *
      (ordinaryVolumeDensity S.metricData.metric q z)⁻¹ *
      (ordinaryVolumeDensity S.metricData.metric q z *
        actualH0OrdinaryDualScalar S hS q z0 v0 v2 r out z)
  rw [hzr hz r out]
  have hd : ordinaryVolumeDensity S.metricData.metric q z ≠ 0 :=
    (Real.sqrt_pos.mpr (actualChartMetric_det_pos S.metricData.metric q z hz.1)).ne'
  field_simp [hd] <;> ring

#print axioms actualOrdinaryRawDualRowCoefficient_contDiffOn
#print axioms actualOrdinaryDualReconstructionCoefficient_contDiffOn
#print axioms actualOrdinaryTargetRecoveryCoefficient_contDiffOn
#print axioms actualOrdinaryDualRow_chart_coefficient
#print axioms actualOrdinarySelfDual_ordered_coefficient_reconstruct
#print axioms actualOrdinaryTargetScalar_coefficient_reconstruct
#print axioms actualOrdinaryTargetTwo_coefficient_reconstruct_ae
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryTargetCoefficientReconstruction
end
