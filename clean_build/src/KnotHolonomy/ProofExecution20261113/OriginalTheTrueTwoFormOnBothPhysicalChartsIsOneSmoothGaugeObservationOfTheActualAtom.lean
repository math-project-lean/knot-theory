import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead
import KnotHolonomy.ProofExecution20261113.OriginalOneObservationOnTheActualPhysicalSheetRecoversEveryGaugedFormInItsGenuineFrame
import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open private inverse_change_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
set_option maxHeartbeats 234000000
set_option maxRecDepth 92000
set_option synthInstance.maxHeartbeats 2900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalThePhysicalGaugeReadingOfEveryAdjointValueIsOneSmoothLinearObservationOfTheNormalizedAtom OriginalTheSameInjectiveSheetSuppliesTheActualFrameAndSmoothCoefficientsOnOneSupportedNeighborhood
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open PhysicalTangentMetric PhysicalTangent
set_option maxHeartbeats 499000000
set_option maxRecDepth 118000
set_option synthInstance.maxHeartbeats 4400000
open OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead OriginalOneObservationOnTheActualPhysicalSheetRecoversEveryGaugedFormInItsGenuineFrame OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open scoped Classical
set_option maxHeartbeats 579000000
set_option maxRecDepth 147000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTrueTwoFormOnBothPhysicalChartsIsOneSmoothGaugeObservationOfTheActualAtom

universe u

private theorem original_rows_are_valid_on_the_centered_ball
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ)
      (A : ℕ → Fin 4 → Model 4 → V),
      SameOriginalChartRows S x i R A →
      Metric.ball (ctr i) R ⊆ valid i := by
  intro G
  let := G.ambientCharts
  intro P I C χ ctr valid x i R A hrows
  cases i with
  | inl a =>
    obtain ⟨_, hclosed, _⟩ := hrows
    intro z hz
    have hmem : z ∈ Metric.closedBall (χ a a) R :=
      Metric.ball_subset_closedBall hz
    exact (hclosed hmem).1
  | inr s =>
    obtain ⟨_, _, hclosed, _⟩ := hrows
    intro z hz
    have hmem : z ∈ Metric.closedBall (ctr (.inr s)) R :=
      Metric.ball_subset_closedBall hz
    exact hclosed hmem

private theorem normalized_window_in_valid_chart
    (α : Model 4 ≃ₜ Model 4) (c : Model 4) (R : ℝ)
    (D X U Ω : Set (Model 4))
    (hvalid : Metric.ball c R ⊆ D)
    (himage : α '' ClosedBall ⊆ Metric.ball c R)
    (hsmall : X ⊆ Metric.ball (0 : Model 4) (1 / 8 : ℝ))
    (hUX : U ⊆ X) (hΩU : Ω ⊆ U) :
    MapsTo α Ω D := by
  have hunit : Metric.ball (0 : Model 4) (1 / 8 : ℝ) ⊆ ClosedBall := by
    apply Set.Subset.trans Metric.ball_subset_closedBall
    apply Metric.closedBall_subset_closedBall
    norm_num
  intro z hz
  have hzX : z ∈ X := hUX (hΩU hz)
  have hzunit : z ∈ ClosedBall := hunit (hsmall hzX)
  exact hvalid (himage ⟨z, hzunit, rfl⟩)

private theorem section_observation_of_the_pair
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    let E := S.bundle
    let P := ASDGeometry.Complement G
    ∀ (p : P) (b : ASDAdjoint.Fiber E p → V)
      (f : ASDAdjoint.Section E → V) (Y : ASDClosedGraph.TwoForm E)
      (v : Fin 4 → TangentSpace (𝓡 4) p) (k l : Fin 4) (r : V),
      (∀ γ : ASDAdjoint.Section E, b (γ p) = f γ) →
      (∃ γ : ASDAdjoint.Section E,
        γ p = Y p ![v k,v l] ∧ f γ = r) →
      b (Y p ![v k,v l]) = r := by
  intro G
  let := G.ambientCharts
  intro E P p b f Y v k l r hsections hpair
  obtain ⟨γ, hvalue, hread⟩ := hpair
  calc
    b (Y p ![v k,v l]) = b (γ p) := congrArg b hvalue.symm
    _ = f γ := hsections γ
    _ = r := hread

private theorem unitary_action_on_the_observed_pair
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    let E := S.bundle
    let P := ASDGeometry.Complement G
    ∀ (p : P) (N b : ASDAdjoint.Fiber E p → V)
      (J₀ : Matrix2 →L[ℝ] V) (M₀ : Matrix2)
      (u g : SU2) (Y : ASDClosedGraph.TwoForm E)
      (v : Fin 4 → TangentSpace (𝓡 4) p) (k l : Fin 4) (r : V),
      (M₀ * star M₀ = 1 → star M₀ * M₀ = 1 →
        ∀ u' g' : SU2, (g' : Matrix2) = M₀ * (u' : Matrix2) * star M₀ →
        ∀ (H : ASDClosedGraph.TwoForm E) (w : Fin 2 → TangentSpace (𝓡 4) p),
          J₀ ((g' : Matrix2) * matrixRead (N (H p w)) * ((g'⁻¹ : SU2) : Matrix2)) =
            actualAd u' (b (H p w))) →
      (M₀ * star M₀ = 1 ∧ star M₀ * M₀ = 1 ∧
        (g : Matrix2) = M₀ * (u : Matrix2) * star M₀) →
      b (Y p ![v k,v l]) = r →
      J₀ ((g : Matrix2) * matrixRead (N (Y p ![v k,v l])) * ((g⁻¹ : SU2) : Matrix2)) =
        actualAd u r := by
  intro G
  let := G.ambientCharts
  intro E P p N b J₀ M₀ u g Y v k l r haction hunitary hread
  obtain ⟨hleft, hright, hg⟩ := hunitary
  have hpair := haction hleft hright u g hg Y ![v k,v l]
  exact hpair.trans (congrArg (actualAd u) hread)

theorem the_actual_gauged_two_form_reading_on_either_physical_sheet_is_the_same_fixed_smooth_observation_on_all_tangent_pairs :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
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
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A₀ : ℕ → Fin 4 → Model 4 → V)
      (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
      (O : Set M) (X : Set (Model 4)) (y : Model 4) (a : P) (R' : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
      let q := proj i ∘ α
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun K : Set M => (α ⁻¹' valid i) ∩ q ⁻¹' K
      SameOriginalChartRows S x i R A₀ → SameOriginalChartRows S x (.inl a) R' A' →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      (∀ K : Set M, IsCompact K → K ⊆ closure O →
        lifts K ⊆ B₂ ∧ q '' lifts K = K) →
      IsOpen X → X ⊆ B₂ → y ∈ X → q y = a.val →
      ∃ U : Set (Model 4),
        IsOpen U ∧ y ∈ U ∧ U ⊆ X ∧ InjOn q U ∧
        (∀ z ∈ U, ∀ p : P, q z = p.val → ∃ B, Frame i (α z) p B) ∧
        ∀ (Z : Atom S) (W : Set P), IsOpen W → a ∈ W →
          W ⊆ complementFrameDomain E Z.frameChart → a ∈ tsupport Z.ζ →
        ∃ (Ω : Set E4) (ρ : E4 → P)
          (v : ∀ z, Fin 4 → TangentSpace (𝓡 4) (ρ z)) (J₀ : E4 → Matrix2 →L[ℝ] V),
          let R₀ := restrictedFrame E Z.frameChart
          let U₀ := normalizedActualAdjointFrame E Z.frameChart
          let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
          IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ U ∧ ρ y = a ∧
          MapsTo ρ Ω W ∧ (∀ z ∈ Ω, q z = (ρ z).val) ∧
          ContDiffOn ℝ ∞ J₀ Ω ∧
          ContDiffOn ℝ ∞ (fun z => χ Z.baseChart (ρ z)) Ω ∧
          ContDiffOn ℝ ∞ (fun z => Z.ζ (ρ z)) Ω ∧
          (∀ k l, ContDiffOn ℝ ∞ (fun z => Z.η (ρ z) ![v z k, v z l]) Ω) ∧
          ∀ (u₀ : E4 → SU2) (g : P → SU2),
          (∀ z ∈ U, ∀ p : P, q z = p.val → ∀ B : E.Fiber p ≃ₗᵢ[ℂ] SU2Model,
            Frame i (α z) p B →
            let M₀ := op.symm ((B.symm.trans (R₀ p)).toContinuousLinearEquiv.toContinuousLinearMap)
            M₀ * star M₀ = 1 ∧ star M₀ * M₀ = 1 ∧
            (g p : Matrix2) = M₀ * (u₀ z : Matrix2) * star M₀) →
          ∀ z ∈ Ω, ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4),
            J₀ z ((g (ρ z) : Matrix2) * matrixRead (U₀ (ρ z) (Y (ρ z) ![v z k, v z l])) *
              (((g (ρ z))⁻¹ : SU2) : Matrix2)) = actualAd (u₀ z) (read i Y (α z) k l) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  let : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs read valid M Frame hG x i R A₀ L t α O X y a R' A'
    q B₂ lifts hi hj ht hα himage hlifts hX hsmall hy hbase
  have hsmooth : ContDiff ℝ ∞ α :=
    (the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
      S hG x i R A₀ hi L t α ht hα himage).2.2.1
  have hvalid : Metric.ball (ctr i) R ⊆ valid i :=
    original_rows_are_valid_on_the_centered_ball S x i R A₀ hi
  obtain ⟨U, hU, hyU, hUX, hinj, hframes, hatoms⟩ :=
    one_open_physical_sheet_reads_every_gauged_form_in_every_actual_frame_by_the_same_smooth_linear_observation
      S hG x i R A₀ L t α O X y a R' A' hi hj ht hα himage hlifts hX hsmall hy hbase
  refine ⟨U, hU, hyU, hUX, hinj, hframes, ?_⟩
  intro Z W hW haW hframeW hsupport
  obtain ⟨Ω, d, J₀, C₀, hΩ, hyΩ, hΩU, _, hρy, hρW, hproj,
    _, hJ, _, hchart, hζ, _, haction⟩ :=
    hatoms Z W hW haW hframeW hsupport
  let ρ := fun z => (χ a).symm (d z)
  have hm : MapsTo α Ω (valid i) :=
    normalized_window_in_valid_chart α (ctr i) R (valid i) X U Ω
      hvalid himage hsmall hUX hΩU
  obtain ⟨D, v, hD, hyD, hDΩ, hη, hpairs⟩ :=
    each_actual_chart_pair_is_one_smooth_scalar_form_reading_and_uses_the_same_tangents_as_the_original_two_form
      S i α ρ Ω y hΩ hyΩ hsmooth.contDiffOn hm hproj
  have hDU : D ⊆ U := hDΩ.trans hΩU
  have hmap : MapsTo ρ D W := fun _ hz => hρW (hDΩ hz)
  have hbaseD (z : E4) (hz : z ∈ D) : q z = (ρ z).val :=
    hproj z (hDΩ hz)
  refine ⟨D, ρ, v, J₀, hD, hyD, hDU, hρy, hmap, hbaseD,
    hJ.mono hDΩ, hchart.mono hDΩ, hζ.mono hDΩ, hη Z, ?_⟩
  intro u₀ g hg z hz Y k l
  have hzU : z ∈ U := hDU hz
  have hq : q z = (ρ z).val := hbaseD z hz
  obtain ⟨B, hB⟩ := hframes z hzU (ρ z) hq
  obtain ⟨hsections, _, htransport⟩ := haction z (hDΩ hz) B hB
  have hunitary := hg z hzU (ρ z) hq B hB
  let b := AdjointUnitaryConjugation.adjointConjugation E (ρ z) B
  let f := fun γ : ASDAdjoint.Section E => obs i γ (α z)
  let r := read i Y (α z) k l
  have hread : b (Y (ρ z) ![v z k,v z l]) = r :=
    section_observation_of_the_pair S (ρ z) b f Y (v z) k l r
      hsections (hpairs z hz Y k l)
  let N := normalizedActualAdjointFrame E Z.frameChart (ρ z)
  let R₀ := restrictedFrame E Z.frameChart
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  let M₀ := op.symm ((B.symm.trans (R₀ (ρ z))).toContinuousLinearEquiv.toContinuousLinearMap)
  exact unitary_action_on_the_observed_pair S (ρ z) N b (J₀ z) M₀
    (u₀ z) (g (ρ z)) Y (v z) k l r htransport hunitary hread

end KnotHolonomy.ProofExecution20261113.OriginalTheTrueTwoFormOnBothPhysicalChartsIsOneSmoothGaugeObservationOfTheActualAtom
