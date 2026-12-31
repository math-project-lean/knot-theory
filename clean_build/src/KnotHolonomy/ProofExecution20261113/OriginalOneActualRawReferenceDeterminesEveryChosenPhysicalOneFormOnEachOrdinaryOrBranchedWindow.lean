import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open private cover_reference_smooth common_reference_on_ball from
  KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualRawReferenceDeterminesEveryChosenPhysicalOneFormOnEachOrdinaryOrBranchedWindow

universe u

theorem the_same_original_chart_rows_have_one_fixed_smooth_reference_with_its_connection_law_and_all_physical_values :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a => AdjointTensorChartReadout.chartDomain E J a)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let e := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) x h
    let read := fun (i : I) (h : H) (z : X) => Sum.elim
      (fun a : P => (continuousMultilinearCurryFin1 ℝ X V).symm (anchoredHomRead V a h z))
      (fun s => originalActualOffAxisCoverTensor E J (C s) 1 h z) i
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → X → V),
      let c := ctr i
      let W := Metric.ball c R
      SameOriginalChartRows S x i R A →
      0 < R ∧ Metric.closedBall c R ⊆ valid i ∧
      ∃ r : Fin 4 → X → V, (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
        Sum.elim (fun a : P => ∀ z ∈ W, ∀ j (o l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r j z) (b l)) o =
            CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z)
          (fun s => ASDGeometry.normalProjection c = 0 ∧
            ∃ Y : X → X →L[ℝ] V →L[ℝ] V,
              ASDAdjoint.CoverConnectionCondition E (C s) J A₀ D₀ Y ∧
              ∀ j z, z ∈ W → bracket (r j z) = Y z (e j)) i ∧
        ∀ n, ∃ h : H, Phys (x n) h ∧ ∀ z ∈ W, ∀ j,
          A n j z = r j z + read i h z (fun _ => e j) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  let : MeasurableSpace P := borel _
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro μ g b A₀ D₀ k V X I C χ ctr valid e H Phys read hG x i R A
  cases i with
  | inl a =>
    intro c W hrows
    obtain ⟨hR, hU, r, h, hH, hr, hlaw, hA⟩ := hrows
    refine ⟨hR, hU, r, fun j => (hr j).mono (Metric.ball_subset_closedBall.trans hU), ?_, ?_⟩
    · exact fun z hz => hlaw z (hU (Metric.ball_subset_closedBall hz))
    intro n
    refine ⟨h n, hH n, ?_⟩
    intro z hz j
    refine (congrFun (congrFun (congrFun hA n) j) z).trans (congrArg (r j z + ·) ?_)
    have hh := same_anchored_hom_basis_read_is_the_original_tensor_coefficient
      V a (h n) z (hU (Metric.ball_subset_closedBall hz)) j
    rw [EuclideanSpace.basisFun_apply] at hh
    change _ = (continuousMultilinearCurryFin1 ℝ X V).symm
      (anchoredHomRead V a (h n) z) (fun _ => e j)
    rw [continuousMultilinearCurryFin1_symm_apply]
    refine Eq.trans ?_ hh.symm
    have hj : (![j] : Fin 1 → Fin 4) = fun _ => j := by
      funext t
      rw [show t = 0 from Subsingleton.elim _ _]
      rfl
    rw [hj]
    exact b.sum_repr _
  | inr s =>
    intro c W hrows
    obtain ⟨hR, hnormal, hU, hsample⟩ := hrows
    let D := ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
    let T := ASDGeometry.uniformizingSource G ν (C s).chart
    obtain ⟨H₀, Y₀, Z₀, hH₀, hY₀, hZ₀, hrecover₀, _⟩ := hsample 0
    let r := fun (j : Fin 4) (z : X) => Z₀ (Y₀ z (e j))
    have hr : ∀ j, ContDiffOn ℝ ∞ (r j) W :=
      cover_reference_smooth T c R hU Y₀ Z₀ hY₀.1
    refine ⟨hR, hU, r, hr, ?_, ?_⟩
    · exact And.intro hnormal (Exists.intro Y₀ (And.intro hY₀ hrecover₀))
    obtain ⟨hcomparison, hrealization⟩ :=
      the_same_completed_configuration_and_reference_determine_the_physical_cover_coefficients_almost_everywhere
        S hG s c R hnormal hR hU
    have hD : ∀ᵐ z ∂(OriginalASDRegularSourcePRO002HigherFixedReadWeakJets.Flat W), z ∈ D := by
      have hfull := (hrealization (x 0) H₀ H₀ hH₀ hH₀).2
      filter_upwards [hfull] with z hz
      obtain ⟨hzD, _⟩ := hz
      exact hzD
    intro n
    obtain ⟨h, Y, Z, hH, hY, _, hrecover, hA⟩ := hsample n
    let r' := fun (j : Fin 4) (z : X) => Z (Y z (e j))
    have hr' : ∀ j, ContDiffOn ℝ ∞ (r' j) W :=
      cover_reference_smooth T c R hU Y Z hY.1
    have heqD (z : ↥D) (hz : z.val ∈ W) :
        ∀ j, r j z.val = r' j z.val :=
      (hcomparison Y₀ Y Z₀ Z hY₀ hY hZ₀ hrecover z).2 hz
    have heq : ∀ j, EqOn (r j) (r' j) W :=
      common_reference_on_ball c R D r r' hr hr' hD heqD
    refine ⟨h, hH, ?_⟩
    intro z hz j
    have hj : (![e j] : Fin 1 → X) = fun _ => e j := by
      funext t
      rw [show t = 0 from Subsingleton.elim _ _]
      rfl
    refine (congrFun (congrFun hA j) z).trans ?_
    rw [heq j hz, hj]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalOneActualRawReferenceDeterminesEveryChosenPhysicalOneFormOnEachOrdinaryOrBranchedWindow
