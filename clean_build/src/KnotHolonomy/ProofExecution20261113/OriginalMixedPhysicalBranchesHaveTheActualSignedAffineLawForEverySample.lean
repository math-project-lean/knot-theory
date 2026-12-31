import KnotHolonomy.ProofExecution20261113.OriginalOffAxisFramesReadTheActualOrdinaryTensorAndReferenceOnOneBranch
import KnotHolonomy.ProofExecution20261113.OriginalTwoCenteredChartsHaveTheSameActualAffineShiftForTheWholeSequence
import KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.ProofExecution20261113.AdjointTensorRealization
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open ASDSectors (SU2Model)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 26000000
set_option maxRecDepth 20000
open OriginalRegularToOrdinaryChangesDifferentiateTheActualReferenceAndItsAffineLaw
open OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
set_option maxHeartbeats 34000000
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalTwoCenteredChartsHaveTheSameActualAffineShiftForTheWholeSequence
open OriginalOffAxisFramesReadTheActualOrdinaryTensorAndReferenceOnOneBranch
set_option maxHeartbeats 39000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMixedPhysicalBranchesHaveTheActualSignedAffineLawForEverySample

universe u

open private read_at_physical_value rows_with_one_reference from
  KnotHolonomy.ProofExecution20261113.OriginalTwoCenteredChartsHaveTheSameActualAffineShiftForTheWholeSequence

theorem one_regular_cover_branch_transports_the_actual_connections_of_the_entire_sequence_to_the_ordinary_frame :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let e := S4StereographicMetric.basis
    let b := ASDDomains.coefficientBasis
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let U := fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet)
    let row := fun (a : P) (r : Fin 4 → Model 4 → V) (A : ASDAdjoint.CovariantTensor E 1)
      (i : Fin 4) (z : Model 4) =>
        r i z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b A a ![i] l z • b l
    let ref := fun (a : P) (r : Fin 4 → Model 4 → V) =>
      (∀ i, ContDiffOn ℝ ∞ (r i) (U a)) ∧
      ∀ z ∈ U a, ∀ i (k l : Fin ASDDomains.coefficientDimension),
        b.repr (bracket (r i z) (b l)) k =
          CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i k l z
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (a : P)
      (c : Model 4) (d : ℝ) (x : ℕ → S.Configuration)
      (A : ℕ → Fin 4 → Model 4 → V) (A' : ℕ → ASDAdjoint.CovariantTensor E 1)
      (r' : Fin 4 → Model 4 → V) (W B : Set (Model 4)),
      let C := S.atlas.charts s
      let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let p := ASDAdjoint.coverPoint ν C.chart
      let Ω := Metric.ball c d
      let phys := fun n H => ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) H
      ASDGeometry.normalProjection c = 0 → 0 < d →
      Metric.closedBall c d ⊆ ASDGeometry.uniformizingSource G ν C.chart →
      (∀ n, ∃ (H : ASDAdjoint.CovariantTensor E 1)
        (Y : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V) (Z : (V →L[ℝ] V) →L[ℝ] V),
        phys n H ∧ ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint Y ∧
        Function.LeftInverse Z bracket ∧
        (∀ i z, z ∈ Ω → bracket (Z (Y z (e i))) = Y z (e i)) ∧
        A n = fun i z => Z (Y z (e i)) + originalActualOffAxisCoverTensor E J C 1 H z ![e i]) →
      (∀ n, phys n (A' n)) →
      ∀ z₀ : ↥D, IsOpen W → W ⊆ Ω → IsOpen B → B ⊆ U a → z₀.val ∈ W →
      p z₀ ∈ (χ a).source → χ a (p z₀) ∈ B → ref a r' →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4))
        (τ : Model 4 → V ≃ₗᵢ[ℝ] V) (R : Fin 4 → Model 4 → V),
        let L := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
        let P₀ := fun (i j : Fin 4) z => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
        z₀.val ∈ F.source ∧ F.source ⊆ D ∩ W ∧ F.target ⊆ B ∧
        ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
        ContDiffOn ℝ ∞ L F.source ∧ (∀ i, ContDiffOn ℝ ∞ (R i) F.source) ∧
        (∀ z : ↥D, z.val ∈ F.source →
          (χ a).symm (F z.val) = p z ∧ F z.val = χ a (p z) ∧
          ∀ v, C.fiberIsometry z v = τ z.val ((T a).continuousLinearMapAt ℝ (p z) v)) ∧
        (∀ z ∈ F.source, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
          ∀ v : V, matrixRead (τ z v) = M * matrixRead v * star M) ∧
        (∀ z ∈ F.source, ∀ i v, (fderiv ℝ L z (e i)) v = bracket (τ z v) (R i z)) ∧
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict F.source,
          ∀ n i, A n i z = τ z (∑ j, P₀ i j z • row a r' (A' n) j (F z)) + R i z := by
  classical
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro e b χ T U row ref hG s a c d x A A' r' W B C D p Ω phys
  intro hc hd hclosed hrows hphys z₀ hW hΩ hB hBU hzW hzχ hzB href
  obtain ⟨H, Y, Z, hH, hY, hrec, hA⟩ :=
    rows_with_one_reference S hG s c d x A hc hd hclosed hrows
  obtain ⟨F, τ, R, hzF, hsource, htarget, hF, hinv, hL, hR, hframe,
      hmatrix, hderiv, haffine⟩ :=
    the_original_cover_reading_and_ordinary_reference_obey_the_signed_affine_law_on_every_regular_branch
      S s a r' W B z₀ hW hB hBU hzW hzχ hzB href Y Z hY
      (fun i z hz => hrec i z (hΩ hz))
  refine ⟨F, τ, R, hzF, hsource, htarget, hF, hinv, hL, hR, hframe, hmatrix, hderiv, ?_⟩
  have hsub : F.source ⊆ Ω := fun _ hz => hΩ (hsource hz).2
  have hrep :=
    (the_same_completed_configuration_and_reference_determine_the_physical_cover_coefficients_almost_everywhere
      S hG s c d hc hd hclosed).2
  have heach (n : ℕ) : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict F.source,
      ∃ hz : z ∈ D, H n (p ⟨z,hz⟩) = A' n (p ⟨z,hz⟩) :=
    ae_mono (Measure.restrict_mono hsub le_rfl)
      (hrep (x n) (H n) (A' n) (hH n) (hphys n)).2
  filter_upwards [ae_all_iff.mpr heach, ae_restrict_mem F.open_source.measurableSet]
    with z hz hzF'
  intro n i
  obtain ⟨hoff, hval⟩ := hz n
  let t : ↥D := ⟨z, hoff⟩
  have hread := read_at_physical_value E J C (H n) (A' n) t hval (e i)
  exact (hA t (hsub hzF') n i).trans
    ((congrArg (fun v : V => Z (Y z (e i)) + v) hread).trans
      (haffine t hzF' (A' n) i))

end KnotHolonomy.ProofExecution20261113.OriginalMixedPhysicalBranchesHaveTheActualSignedAffineLawForEverySample
