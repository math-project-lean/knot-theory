import KnotHolonomy.ContractRevision20261030.ActualNormalAdjointPairingReadout
import KnotHolonomy.ContractRevision20261029.ActualNormalRowTestReadback

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the inverse readout needed for compact restriction. The original
six alternating coefficients are finite smooth combinations of the
same four target dual values. The reconstruction uses the actual full
normal Hodge matrix and actual metric-dual row tests. It does not
replace the genuine target by arbitrary unconstrained two-tensors.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualNormalDualReconstruction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeNormalCoverHodge
open NativeNormalCoverMetricRegularity NativeNormalCoverMetricGram NativeReferenceCoverEnergy
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverLp
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualNormalPhysicalFourRowDictionary ActualNormalDualRowTests
open ActualNormalRowTestModels ActualNormalRowTestReadback ActualSelfDualMetricDualPairing
open ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder ActualGenuineTargetSelfDualL2
open ActualNormalTargetDualRows ActualNormalDualRowsL2 ActualNormalAdjointPairingReadout
open ActualCanonicalH0CoverPhysical

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The literal metric-dual wedge coefficient before half-Hodge. -/
def actualNormalRawDualRowCoefficient
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4) (k : Fin 6)
    (z : Model 4) : ℝ :=
  Fin.cases 0 (fun i =>
    let g := actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z
    let v := normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst (fourRowLowIndex i))
    let w := normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond (fourRowLowIndex i))
    let a := EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k)
    let b := EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k)
    g v a * g w b-g v b * g w a) r

/-- Exactly the original half-Hodge projection of the raw row. -/
def actualNormalDualReconstructionCoefficient
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4) (k : Fin 6)
    (z : Model 4) : ℝ :=
  (1/2 : ℝ) * (actualNormalRawDualRowCoefficient S s z0 r k z +
    ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z k l *
      actualNormalRawDualRowCoefficient S s z0 r l z)

include hS in
theorem actualNormalRawDualRowCoefficient_contDiff
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4) (k : Fin 6) :
    ContDiff ℝ ∞ (actualNormalRawDualRowCoefficient S s z0 r k) := by
  have hg := actualCoverMetricTensor_contDiff nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) (hS.metric.2.1.2.1 s)
  refine Fin.cases contDiff_const (fun i => ?_) r
  exact (((hg.clm_apply contDiff_const).clm_apply contDiff_const).mul
    ((hg.clm_apply contDiff_const).clm_apply contDiff_const)).sub
      (((hg.clm_apply contDiff_const).clm_apply contDiff_const).mul
        ((hg.clm_apply contDiff_const).clm_apply contDiff_const))

include hS in
theorem actualNormalDualReconstructionCoefficient_contDiffOn
    (s : Completion.Surface disk) (z0 : Model 4) (r : Fin 4) (k : Fin 6) :
    ContDiffOn ℝ ∞ (actualNormalDualReconstructionCoefficient S s z0 r k)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) := by
  apply contDiffOn_const.mul
  apply (actualNormalRawDualRowCoefficient_contDiff S hS s z0 r k).contDiffOn.add
  apply ContDiffOn.sum
  intro l _
  exact (actualNormalCoverHodgeCoefficient_contDiffOn S hS s k l).mul
    (actualNormalRawDualRowCoefficient_contDiff S hS s z0 r l).contDiffOn

include hS in
theorem actualNormalDualRow_cover_coefficient
    (s : Completion.Surface disk) (z0 : Model 4)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (r : Fin 4) (xi : AdjointModel) (k : Fin 6) :
    (S.atlas.charts s).fiberIsometry z
      (actualNormalRowTwoTest S s z0 z r xi
        ![coverTangent nu (S.atlas.charts s).chart z
            (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k)),
          coverTangent nu (S.atlas.charts s).chart z
            (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k))]) =
      actualNormalDualReconstructionCoefficient S s z0 r k z.val • xi := by
  let q := coverPoint nu (S.atlas.charts s).chart z
  let I := (S.atlas.charts s).fiberIsometry z
  let A := actualNormalRowRawTwoTest S s z0 z r xi
  let b := fun i => coverTangent nu (S.atlas.charts s).chart z
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hraw (l : Fin 6) : I (actualTwoFormFrameCoefficient A b l) =
      actualNormalRawDualRowCoefficient S s z0 r l z.val • xi := by
    have hh := actualNormalRowRawTwoTest_pullback S hS s z0 z r (fun _ => xi)
      ![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst l),
        EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond l)]
    have htuple : (fun i : Fin 2 => coverTangent nu (S.atlas.charts s).chart z
        (![EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst l),
          EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond l)] i)) =
        ![b (ASDGeometry.pairFirst l),b (ASDGeometry.pairSecond l)] := by
      funext i; fin_cases i <;> rfl
    rw [htuple] at hh
    refine hh.trans ?_
    refine Fin.cases ?_ (fun i => ?_) r
    · simp only [actualNormalRowRawTwoModel,actualNormalRawDualRowCoefficient,
        Fin.cases_zero,ContinuousMultilinearMap.zero_apply,zero_smul]
    · simp only [actualNormalRowRawTwoModel,actualNormalRawDualRowCoefficient,
        Fin.cases_succ,ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
        ContinuousAlternatingMap.smulRight_apply,realCovectorWedge_apply]
      congr 1
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
  have hhalf : actualNormalRowTwoTest S s z0 z r xi =
      (1/2 : ℝ) • (A+ASDGeometry.hodgeAt S.completion S.metricData.metric q A) := by
    dsimp only [A]
    refine Fin.cases ?_ (fun i => rfl) r
    simp only [actualNormalRowTwoTest,actualNormalRowRawTwoTest,Fin.cases_zero,
      nativeHodgeAt_zero,zero_add,smul_zero]
    apply ContinuousAlternatingMap.ext
    intro v
    change (0 : Fiber S.bundle q) = (1/2 : ℝ) • (0 : Fiber S.bundle q)
    exact (smul_zero (1/2 : ℝ)).symm
  have hH := actualHodgeAt_coverCoefficients S hS s z A k
  change actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt S.completion S.metricData.metric q A) b k =
    ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z.val k l •
      actualTwoFormFrameCoefficient A b l at hH
  rw [hhalf]
  change I ((1/2 : ℝ) • (actualTwoFormFrameCoefficient A b k +
    actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt S.completion S.metricData.metric q A) b k)) = _
  rw [hH,map_smul,map_add,map_sum,hraw]
  simp only [map_smul,hraw,smul_smul,←Finset.sum_smul,←add_smul,
    actualNormalDualReconstructionCoefficient]

include hS in
/-- Reconstruction is pointwise for the SAME actual self-dual form. -/
theorem actualNormalSelfDual_cover_coefficient_reconstruct
    (s : Completion.Surface disk) (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (p0 : Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (F : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) [⋀^Fin 2]→L[ℝ]
      Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z))
    (hF : ASDGeometry.hodgeAt S.completion S.metricData.metric
      (coverPoint nu (S.atlas.charts s).chart z) F = F) (k : Fin 6) :
    (S.atlas.charts s).fiberIsometry z
      (F ![coverTangent nu (S.atlas.charts s).chart z
            (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairFirst k)),
          coverTangent nu (S.atlas.charts s).chart z
            (EuclideanSpace.basisFun (Fin 4) ℝ (ASDGeometry.pairSecond k))]) =
      ∑ r : Fin 4, actualNormalDualReconstructionCoefficient S s z0 r k z.val •
        actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F r := by
  let v := actualNormalTargetDualCoordinates S hS s z0 hz0 z p0 F
  let b := fun i => coverTangent nu (S.atlas.charts s).chart z
    (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hsum := actualNormalTargetDualCoordinates_two S hS s z0 hz0 z p0 F hF
  have he := congrArg (fun A => (S.atlas.charts s).fiberIsometry z
    (A ![b (ASDGeometry.pairFirst k),b (ASDGeometry.pairSecond k)])) hsum
  rw [ContinuousAlternatingMap.sum_apply,map_sum] at he
  calc
    _ = ∑ r : Fin 4, (S.atlas.charts s).fiberIsometry z
        (actualNormalRowTwoTest S s z0 z r (v r)
          ![b (ASDGeometry.pairFirst k),b (ASDGeometry.pairSecond k)]) := he.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      exact actualNormalDualRow_cover_coefficient S hS s z0 z r _ k

include hS in
/-- A finite coefficient bound chosen from the actual compact geometry,
before the target values, suffices for the needed reverse readout. -/
theorem actualNormalDualReconstruction_compact_bound
    (s : Completion.Surface disk) (z0 : Model 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPc : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ P, ∀ k : Fin 6, ∀ v : Fin 4 → AdjointModel,
      ‖∑ r : Fin 4, actualNormalDualReconstructionCoefficient S s z0 r k z • v r‖ ≤
        B * ∑ r : Fin 4, ‖v r‖ := by
  choose M hM using (fun r : Fin 4 => fun k : Fin 6 => hP.exists_bound_of_continuousOn
    ((actualNormalDualReconstructionCoefficient_contDiffOn S hS s z0 r k).continuousOn.mono hPc))
  let B := 1 + ∑ r : Fin 4, ∑ k : Fin 6, |M r k|
  have hB : 0 < B := by dsimp only [B]; positivity
  have hbound (z : Model 4) (hz : z ∈ P) (r : Fin 4) (k : Fin 6) :
      ‖actualNormalDualReconstructionCoefficient S s z0 r k z‖ ≤ B := by
    have h1 : |M r k| ≤ ∑ k : Fin 6, |M r k| :=
      Finset.single_le_sum (f := fun j : Fin 6 => |M r j|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : (∑ k : Fin 6, |M r k|) ≤ ∑ r : Fin 4, ∑ k : Fin 6, |M r k| :=
      Finset.single_le_sum (f := fun i : Fin 4 => ∑ j : Fin 6, |M i j|)
        (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
        (Finset.mem_univ r)
    exact (hM r k z hz).trans ((le_abs_self _).trans
      ((h1.trans h2).trans (by dsimp only [B]; linarith)))
  refine ⟨B,hB,?_⟩
  intro z hz k v
  calc
    _ ≤ ∑ r : Fin 4, ‖actualNormalDualReconstructionCoefficient S s z0 r k z • v r‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r : Fin 4, B * ‖v r‖ := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hbound z hz r k) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

#print axioms actualNormalRawDualRowCoefficient_contDiff
#print axioms actualNormalDualReconstructionCoefficient_contDiffOn
#print axioms actualNormalDualRow_cover_coefficient
#print axioms actualNormalSelfDual_cover_coefficient_reconstruct
#print axioms actualNormalDualReconstruction_compact_bound
end KnotHolonomy.ContractRevision20261030.ActualNormalDualReconstruction
end
