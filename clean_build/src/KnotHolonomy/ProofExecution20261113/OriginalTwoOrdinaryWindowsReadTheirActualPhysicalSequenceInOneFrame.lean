import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFramesReadEveryActualTensorOnTheirCommonBranch
import KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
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
open OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
set_option maxHeartbeats 33000000
open OriginalOrdinaryFramesReadEveryActualTensorOnTheirCommonBranch
open OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
set_option maxHeartbeats 39000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoOrdinaryWindowsReadTheirActualPhysicalSequenceInOneFrame

universe u

open private physical_representatives_agree from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover

private theorem all_representatives_agree_in_the_ordinary_window :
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
    let phys := fun (x : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x A
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (A A' : ℕ → ASDAdjoint.CovariantTensor E 1),
    (∀ n, phys (x n) (A n)) → (∀ n, phys (x n) (A' n)) →
    ∀ (a : P) (C : Set (Model 4)), IsCompact C →
      C ⊆ (extChartAt (𝓡 4) a).target →
      ∀ᵐ z ∂(volume : Measure (Model 4)).restrict C,
        ∀ n, A n ((extChartAt (𝓡 4) a).symm z) = A' n ((extChartAt (𝓡 4) a).symm z) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro phys hG x A A' hA hA' a C hC htarget
  have hall : ∀ᵐ q ∂S.measure, ∀ n, A n q = A' n q := by
    apply ae_all_iff.mpr
    intro n
    exact physical_representatives_agree S (x n) (A n) (A' n) (hA n) (hA' n)
  have htransfer :=
    the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
      S hG a C hC htarget
  exact htransfer.1 (fun q => ∀ n, A n q = A' n q) hall

private theorem equal_values_give_equal_coefficient_sums :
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
    let b := ASDDomains.coefficientBasis
    ∀ (a : P) (z : Model 4) (A A' : ASDAdjoint.CovariantTensor E 1),
      A ((extChartAt (𝓡 4) a).symm z) = A' ((extChartAt (𝓡 4) a).symm z) →
      ∀ i : Fin 4,
        (∑ l, CovariantWeakSobolev.tensorCoefficient V b A a ![i] l z • b l) =
        ∑ l, CovariantWeakSobolev.tensorCoefficient V b A' a ![i] l z • b l := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P b a z A A' h i
  apply Finset.sum_congr rfl
  intro l _
  unfold CovariantWeakSobolev.tensorCoefficient
  rw [h]

theorem the_same_ordinary_branch_transports_every_actual_connection_of_the_original_sequence_on_each_compact_subset :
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
    let phys := fun (x : S.Configuration) (A : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) x A
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (A A' : ℕ → ASDAdjoint.CovariantTensor E 1),
    (∀ n, phys (x n) (A n)) → (∀ n, phys (x n) (A' n)) →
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
    ∀ (a a' : P) (r r' : Fin 4 → Model 4 → V)
      (W B : Set (Model 4)) (z₀ : Model 4),
      IsOpen W → W ⊆ U a → IsOpen B → B ⊆ U a' → z₀ ∈ W →
      (χ a).symm z₀ ∈ (χ a').source → χ a' ((χ a).symm z₀) ∈ B →
      ref a r → ref a' r' →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4))
        (τ : Model 4 → V ≃ₗᵢ[ℝ] V) (R : Fin 4 → Model 4 → V),
        let L := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
        let p := fun (i j : Fin 4) z => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
        z₀ ∈ F.source ∧ F.source ⊆ W ∧ F.target ⊆ B ∧
        ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
        ContDiffOn ℝ ∞ L F.source ∧ (∀ i, ContDiffOn ℝ ∞ (R i) F.source) ∧
        (∀ z ∈ F.source, (χ a').symm (F z) = (χ a).symm z ∧
          F z = χ a' ((χ a).symm z) ∧
          (∀ v, (T a).continuousLinearMapAt ℝ ((χ a).symm z) v =
            τ z ((T a').continuousLinearMapAt ℝ ((χ a).symm z) v)) ∧
          (∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
            ∀ v : V, matrixRead (τ z v) = D * matrixRead v * star D) ∧
          ∀ i v, (fderiv ℝ L z (e i)) v = bracket (τ z v) (R i z)) ∧
        ∀ C : Set (Model 4), IsCompact C → C ⊆ F.source →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict C,
            ∀ n i, row a r (A n) i z =
              τ z (∑ j, p i j z • row a' r' (A' n) j (F z)) + R i z := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro phys hG x A A' hA hA' e b χ T U row ref
  intro a a' r r' W B z₀ hW hWU hB hBU hzW hzχ hzB hr hr'
  obtain ⟨F, τ, R, hzF, hFW, hFB, hF, hinv, hL, hR, hbranch, haffine⟩ :=
    the_actual_ordinary_reference_and_coordinate_tensor_transform_together_on_a_common_smooth_branch
      S a a' r r' W B z₀ hW hWU hB hBU hzW hzχ hzB hr hr'
  refine ⟨F, τ, R, hzF, hFW, hFB, hF, hinv, hL, hR, hbranch, ?_⟩
  intro C hC hCF
  have htarget : C ⊆ (χ a).target := fun _ hz => (hWU (hFW (hCF hz))).1
  have hagree :=
    all_representatives_agree_in_the_ordinary_window S hG x A A' hA hA' a C hC htarget
  filter_upwards [hagree, ae_restrict_mem hC.measurableSet] with z hz hzC
  intro n i
  have hrow : row a r (A n) i z = row a r (A' n) i z :=
    congrArg (fun v : V => r i z + v)
      (equal_values_give_equal_coefficient_sums S a z (A n) (A' n) (hz n) i)
  exact hrow.trans (haffine z (hCF hzC) (A' n) i)

end KnotHolonomy.ProofExecution20261113.OriginalTwoOrdinaryWindowsReadTheirActualPhysicalSequenceInOneFrame
