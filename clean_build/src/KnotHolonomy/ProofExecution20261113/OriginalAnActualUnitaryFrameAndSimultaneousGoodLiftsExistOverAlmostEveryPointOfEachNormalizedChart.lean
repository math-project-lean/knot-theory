import KnotHolonomy.ProofExecution20261113.OriginalFullMeasureReadingsAdmitSimultaneousLiftsInEveryCountableNormalizedWindow
import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalAffineLiftPairsKeepTheirActualValueAndGaugeLawAtEveryScale
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 37000000
set_option synthInstance.maxHeartbeats 1500000
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
open OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
open OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball ClosedBall)
open OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

open OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
set_option maxRecDepth 38000
set_option maxHeartbeats 98000000
open OriginalFullMeasureReadingsAdmitSimultaneousLiftsInEveryCountableNormalizedWindow
open OriginalPhysicalChartsRealizeAllSectionReadingsInOneGenuineUnitaryFrame
set_option maxHeartbeats 154000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalAnActualUnitaryFrameAndSimultaneousGoodLiftsExistOverAlmostEveryPointOfEachNormalizedChart

universe u

/-- The physical germ theorem allows an ordinary source only with an
ordinary target. In the remaining mixed case switch the two indices. -/
private theorem orient_pair
    {P Q : Type*} (i j : P ⊕ Q) :
    (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) ∨
    (∀ a : P, j = .inl a → ∃ b : P, i = .inl b) := by
  cases j with
  | inl b =>
    exact Or.inl (fun _ _ => ⟨b, rfl⟩)
  | inr s =>
    right
    intro a h
    cases h

/-- Both endpoints of a coincidence are tested in their original row balls. -/
private theorem normalized_core_inside
    (α : Model 4 ≃ₜ Model 4)
    (c : Model 4) (R : ℝ)
    (himage : α '' ClosedBall ⊆ Metric.ball c R) :
    MapsTo α (Metric.ball (0 : Model 4) (1 / 8 : ℝ)) (Metric.ball c R) := by
  intro z hz
  have hdist : dist z (0 : Model 4) < (1 / 8 : ℝ) :=
    Metric.mem_ball.mp hz
  have hclosed : z ∈ ClosedBall :=
    Metric.mem_closedBall.mpr (hdist.le.trans (by norm_num))
  exact himage ⟨z, hclosed, rfl⟩

/-- Restrict the chart family to the selected countable subfamily. The
orientation condition is tested on the underlying chart indices. -/
private theorem selected_good_lifts
    {P Q M : Type*}
    (D : Set (P ⊕ Q)) (hD : D.Countable)
    (X : Set (Model 4)) (hX : IsOpen X)
    (α : P ⊕ Q → Model 4 ≃ₜ Model 4)
    (proj : P ⊕ Q → Model 4 → M)
    (P₀ : ↥D → Model 4 → Prop)
    (hα : ∀ i, ContDiff ℝ ∞ (α i) ∧ ContDiff ℝ ∞ (α i).symm)
    (hgerm : ∀ i j : P ⊕ Q,
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
      ∀ z ∈ X, ∀ y ∈ X, proj i (α i z) = proj j (α j y) →
        ∃ F : OpenPartialHomeomorph (Model 4) (Model 4),
          α i z ∈ F.source ∧ F (α i z) = α j y ∧
          ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
          ∀ w ∈ F.source, proj i w = proj j (F w))
    (hP : ∀ i, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict X, P₀ i z) :
    let q := fun i => proj i ∘ α i
    ∀ i : ↥D, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict X,
      P₀ i z ∧ ∀ j : ↥D, (∃ y ∈ X, q j.val y = q i.val z) →
        ∃ y ∈ X, q j.val y = q i.val z ∧ P₀ j y := by
  intro q
  let : Countable ↥D := hD.to_subtype
  refine almost_every_source_point_has_a_good_lift_in_each_other_window_whenever_it_has_any_lift
    X (fun i : ↥D => α i.val) (fun i : ↥D => proj i.val) P₀ hX
    (fun i => hα i.val) ?_ hP
  intro i j z hz y hy heq
  rcases orient_pair i.val j.val with h | h
  · exact Or.inl (hgerm i.val j.val h z hz y hy heq)
  · exact Or.inr (hgerm j.val i.val h y hy z hz heq.symm)

/-- The first lift in a target window need only witness existence. Apply the
frame assertion afresh to the good lift chosen by the simultaneous reading. -/
private theorem frame_at_selected_lift
    {P M : Type*}
    (X : Set (Model 4)) (q : Model 4 → M)
    (base : P → M)
    (HasFrame : Model 4 → P → Prop)
    (test : Model 4 → Prop)
    (p : P) (m : M) (heq : m = base p)
    (hframe : ∀ y ∈ X, ∀ a : P, q y = base a → HasFrame y a)
    (hex : ∃ y ∈ X, q y = base p ∧ HasFrame y p)
    (hgood : (∃ y ∈ X, q y = m) →
      ∃ y ∈ X, q y = m ∧ test y) :
    ∃ y ∈ X, q y = base p ∧ test y ∧ HasFrame y p := by
  obtain ⟨w, hw, hwp, _⟩ := hex
  have hmatch : ∃ y ∈ X, q y = m :=
    ⟨w, hw, hwp.trans heq.symm⟩
  obtain ⟨y, hy, hym, htest⟩ := hgood hmatch
  have hyp : q y = base p := hym.trans heq
  exact ⟨y, hy, hyp, htest, hframe y hy p hyp⟩

theorem the_actual_countable_atlas_has_all_its_good_lifts_and_unitary_frames_over_the_same_full_measure_set :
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
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let M := Completion.Ambient disk
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (R : I → ℝ) (A₀ : I → ℕ → Fin 4 → Model 4 → V)
      (L : I → Model 4 ≃L[ℝ] Model 4) (t : I → ℝ) (α : I → Model 4 ≃ₜ Model 4)
      (O : I → Set M) (D₀ : Set I),
      let q := fun i => proj i ∘ α i
      let B₂ := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
      let lifts := fun i (K : Set M) => ((α i) ⁻¹' valid i) ∩ (q i) ⁻¹' K
      D₀.Countable →
      (∀ i, SameOriginalChartRows S x i (R i) (A₀ i)) →
      (∀ i, 0 < t i ∧ (∀ z, α i z = L i ((L i).symm (ctr i) + t i • z)) ∧
        α i '' ClosedBall ⊆ Metric.ball (ctr i) (R i)) →
      (∀ i (K : Set M), IsCompact K → K ⊆ closure (O i) →
        lifts i K ⊆ B₂ ∧ q i '' lifts i K = K) →
      ∀ P₀ : ↥D₀ → Model 4 → Prop,
        (∀ i, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂, P₀ i z) →
        ∀ i : ↥D₀, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂,
          P₀ i z ∧ ∃ a : P, q i.val z = a.val ∧
            (∃ A : E.Fiber a ≃ₗᵢ[ℂ] SU2Model, Frame i.val (α i.val z) a A) ∧
            ∀ j : ↥D₀, a.val ∈ closure (O j.val) →
              ∃ y ∈ B₂, q j.val y = a.val ∧ P₀ j y ∧
                ∃ B : E.Fiber a ≃ₗᵢ[ℂ] SU2Model, Frame j.val (α j.val y) a B := by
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
  intro I C χ T ctr proj obs valid M Frame
    hG x R A₀ L t α O D₀ q B₂ lifts
    hcount hrows hnorm hsupply P₀ hP
  have hopen : IsOpen B₂ := Metric.isOpen_ball
  have hinside : ∀ i : I, MapsTo (α i) B₂ (Metric.ball (ctr i) (R i)) := by
    intro i
    exact normalized_core_inside (α i) (ctr i) (R i) (hnorm i).2.2
  have hsmooth : ∀ i : I,
      ContDiff ℝ ∞ (α i) ∧ ContDiff ℝ ∞ (α i).symm := by
    intro i
    obtain ⟨ht, ha, himage⟩ := hnorm i
    obtain ⟨_, _, hf, hg, _⟩ :=
      the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores
        S hG x i (R i) (A₀ i) (hrows i) (L i) (t i) (α i) ht ha himage
    exact ⟨hf, hg⟩
  have hgerm : ∀ i j : I,
      (∀ a : P, i = .inl a → ∃ b : P, j = .inl b) →
      ∀ z ∈ B₂, ∀ y ∈ B₂, proj i (α i z) = proj j (α j y) →
        ∃ F : OpenPartialHomeomorph (Model 4) (Model 4),
          α i z ∈ F.source ∧ F (α i z) = α j y ∧
          ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
          ∀ w ∈ F.source, proj i w = proj j (F w) := by
    intro i j horient z hz y hy heq
    have hi : α i z ∈ Metric.ball (ctr i) (R i) := hinside i hz
    have hj : α j y ∈ Metric.ball (ctr j) (R j) := hinside j hy
    obtain ⟨F, τ, r, hs, hFy, hoverlap⟩ :=
      the_three_original_chart_pairs_have_their_actual_physical_germ_and_transport_every_adjoint_section
        S hG x i j (R i) (R j) (A₀ i) (A₀ j) (hrows i) (hrows j)
          horient (α i z) hi (α j y) hj heq
    obtain ⟨hf, hg, _, _, hread, _⟩ := hoverlap
    refine ⟨F, hs, hFy, hf, hg, ?_⟩
    intro w hw
    exact (hread w hw).1
  have hgood : ∀ i : ↥D₀, ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂,
      P₀ i z ∧ ∀ j : ↥D₀, (∃ y ∈ B₂, q j.val y = q i.val z) →
        ∃ y ∈ B₂, q j.val y = q i.val z ∧ P₀ j y :=
    selected_good_lifts D₀ hcount B₂ hopen α proj P₀ hsmooth hgerm hP
  let HasFrame := fun (i : I) (y : Model 4) (p : P) =>
    ∃ A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model, Frame i (α i y) p A
  have hframes : ∀ i : I,
      (∀ y ∈ B₂, ∀ p : P, q i y = p.val → HasFrame i y p) ∧
      (∀ p : P, p.val ∈ closure (O i) →
        ∃ y ∈ B₂, q i y = p.val ∧ HasFrame i y p) ∧
      ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B₂,
        ∃ p : P, q i z = p.val ∧ HasFrame i z p := by
    intro i
    obtain ⟨ht, ha, himage⟩ := hnorm i
    obtain ⟨hpoint, hsupport, hae⟩ :=
      actual_normalized_windows_have_unitary_readings_on_every_off_axis_lift_and_above_every_physical_support_point
        S hG x i (R i) (A₀ i) (L i) (t i) (α i) (O i)
          (hrows i) ht ha himage (hsupply i)
    exact ⟨hpoint, hsupport, hae B₂ hopen (fun _ hz => hz)⟩
  intro i
  filter_upwards [hgood i, (hframes i.val).2.2] with z hz hsource
  obtain ⟨a, ha, hA⟩ := hsource
  refine ⟨hz.1, a, ha, hA, ?_⟩
  intro j hj
  have htarget := hframes j.val
  exact frame_at_selected_lift B₂ (q j.val) (fun p : P => p.val)
    (HasFrame j.val) (P₀ j) a (q i.val z) ha htarget.1
    (htarget.2.1 a hj) (hz.2 j)

end KnotHolonomy.ProofExecution20261113.OriginalAnActualUnitaryFrameAndSimultaneousGoodLiftsExistOverAlmostEveryPointOfEachNormalizedChart
