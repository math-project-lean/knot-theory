import KnotHolonomy.ProofExecution20261113.OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues
import KnotHolonomy.ProofExecution20261113.OriginalNativeRealizationsAndTheirReferenceRowsAgreeOnTheActualCover
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore

universe u

open private affine_coordinates from
  KnotHolonomy.ProofExecution20261113.OriginalNormalizedOverlapKeepsTheActualPhysicalUnitaryAndReferenceDifference

/-- An arbitrary section has no compatibility condition at other points.
    Updating the zero section keeps the prescribed value in its own fiber. -/
private theorem prescribe_one_value :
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
    ∀ (q : P) (w : ASDAdjoint.Fiber E q),
      ∃ γ : ASDAdjoint.Section E, γ q = w := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  intro q w
  let γ₀ : ASDAdjoint.Section E := fun _ => 0
  let γ : ASDAdjoint.Section E := Function.update γ₀ q w
  exact ⟨γ, Function.update_self q w γ₀⟩

private theorem regular_reads :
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (a : P) (R : ℝ)
        (A : ℕ → Fin 4 → Model 4 → V),
      let i : I := Sum.inl a
      let Ω := Metric.ball (ctr i) R
      SameOriginalChartRows S x i R A →
      (∀ z ∈ Ω, proj i z ∉ range (Completion.surfaceMap disk) →
        Function.Surjective (fun γ => obs i γ z)) ∧
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict Ω,
        proj i z ∉ range (Completion.surfaceMap disk) ∧
        Function.Surjective (fun γ => obs i γ z)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x a R A i Ω hrows
  obtain ⟨_, hclosed, _⟩ := hrows
  have hbase (z : Model 4) (hz : z ∈ Ω) :
      (χ a).symm z ∈ (T a).baseSet :=
    (hclosed (Metric.ball_subset_closedBall hz)).2
  have hread (z : Model 4) (hz : z ∈ Ω) :
      Function.Surjective (fun γ => obs i γ z) := by
    let q : P := (χ a).symm z
    have hq : q ∈ (T a).baseSet := hbase z hz
    let e := (T a).continuousLinearEquivAt ℝ q hq
    intro w
    obtain ⟨γ, hγ⟩ := prescribe_one_value S q (e.symm w)
    refine ⟨γ, ?_⟩
    change (T a).continuousLinearMapAt ℝ q (γ q) = w
    rw [hγ]
    have hmap : e (e.symm w) = (T a).continuousLinearMapAt ℝ q (e.symm w) :=
      congrFun (Trivialization.coe_continuousLinearEquivAt_eq (T a) hq) (e.symm w)
    exact hmap.symm.trans (e.apply_symm_apply w)
  constructor
  · intro z hz _
    exact hread z hz
  · have hm : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
    filter_upwards [ae_restrict_mem hm] with z hz
    exact ⟨((χ a).symm z).property, hread z hz⟩

private theorem centered_reads :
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (s : Completion.Surface disk) (R : ℝ)
        (A : ℕ → Fin 4 → Model 4 → V),
      let i : I := Sum.inr s
      let Ω := Metric.ball (ctr i) R
      SameOriginalChartRows S x i R A →
      (∀ z ∈ Ω, proj i z ∉ range (Completion.surfaceMap disk) →
        Function.Surjective (fun γ => obs i γ z)) ∧
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict Ω,
        proj i z ∉ range (Completion.surfaceMap disk) ∧
        Function.Surjective (fun γ => obs i γ z)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x s R A i Ω hrows
  obtain ⟨hR, hnormal, hclosed, hcover⟩ := hrows
  let D := ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
  let p := ASDAdjoint.coverPoint ν (C s).chart
  have hread (z : Model 4) (hz : z ∈ D) :
      Function.Surjective (fun γ => obs i γ z) := by
    let a : ↥D := ⟨z, hz⟩
    let e := (C s).fiberIsometry a
    intro w
    obtain ⟨γ, hγ⟩ := prescribe_one_value S (p a) (e.symm w)
    refine ⟨γ, ?_⟩
    change (if h : z ∈ D then
      (C s).fiberIsometry ⟨z,h⟩ (γ (p ⟨z,h⟩)) else 0) = w
    rw [dite_eq_left hz]
    change e (γ (p a)) = w
    rw [hγ]
    exact e.apply_symm_apply w
  constructor
  · intro z hz hproj
    have hsource : z ∈ ASDGeometry.uniformizingSource G ν (C s).chart :=
      hclosed (Metric.ball_subset_closedBall hz)
    exact hread z ⟨hsource, hproj⟩
  · -- Only existence of an off-axis lift is needed from the comparison.
    obtain ⟨H, Y, Z, hH, _⟩ := hcover 0
    have hcompare :=
      (the_same_completed_configuration_and_reference_determine_the_physical_cover_coefficients_almost_everywhere
        S hG s (ctr i) R hnormal hR hclosed).2
        (x 0) H H hH hH
    have hlift : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Ω,
        ∃ hz : z ∈ D, H (p ⟨z,hz⟩) = H (p ⟨z,hz⟩) :=
      hcompare.2
    filter_upwards [hlift] with z h
    obtain ⟨hz, _⟩ := h
    exact ⟨hz.2, hread z hz⟩

/-- Transport one event across the prescribed affine map. The smooth
    overlap estimate is used on the open buffer, before restriction to
    a possibly nonmeasurable subset. -/
private theorem transport_event
    (c : Model 4) (Ω : Set (Model 4))
    (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4)
    (ht : 0 < t) (hα : ∀ z, α z = L (L.symm c + t • z))
    (himage : α '' ClosedBall ⊆ Ω)
    (p : Model 4 → Prop)
    (hp : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Ω, p z) :
    let B := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
    ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ α.symm ∧
      ∀ O : Set (Model 4), O ⊆ B →
        ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O, p (α z) := by
  intro B
  obtain ⟨a, heq, ha, hi⟩ := affine_coordinates L c t ht
  have hsame : α = a := by
    apply Homeomorph.ext
    intro z
    exact (hα z).trans (congrFun heq z).symm
  have hf : ContDiff ℝ ∞ α := hsame.symm ▸ ha
  have hg : ContDiff ℝ ∞ α.symm := hsame.symm ▸ hi
  refine ⟨hf, hg, ?_⟩
  let F := α.toOpenPartialHomeomorph
  have hF : ContDiffOn ℝ ∞ F F.source := hf.contDiffOn
  have hFi : ContDiffOn ℝ ∞ F.symm F.target := hg.contDiffOn
  have hopen : IsOpen B := Metric.isOpen_ball
  have hsmall : B ⊆ Ball :=
    Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have hclosure : closure B ⊆ ClosedBall :=
    closure_minimal (hsmall.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall
  have hsource : closure B ⊆ F.source := subset_univ _
  have htarget : F '' closure B ⊆ Ω :=
    (Set.image_mono hclosure : α '' closure B ⊆ α '' ClosedBall).trans himage
  have hrestricted : ∀ᵐ y ∂(volume : Measure (Model 4)).restrict (F '' closure B),
      p y :=
    ae_mono (Measure.restrict_mono htarget le_rfl) hp
  have hpull : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict B, p (F z) :=
    (one_smooth_four_dimensional_overlap_pulls_back_the_actual_null_sets_lp_rows_and_weighted_test_limits
      F B hF hFi hopen hsmall hsource).2.2.2.1 p hrestricted
  intro O hO
  exact ae_mono (Measure.restrict_mono hO le_rfl) hpull

theorem the_actual_section_evaluation_reads_every_adjoint_value_on_the_normalized_regular_and_axis_cores :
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
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → Model 4 → V),
      let Ω := Metric.ball (ctr i) R
      SameOriginalChartRows S x i R A →
      ∀ (L : Model 4 ≃L[ℝ] Model 4) (t : ℝ) (α : Model 4 ≃ₜ Model 4),
        let B := Metric.ball (0 : Model 4) (1 / 8 : ℝ)
        0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) → α '' ClosedBall ⊆ Ω →
        (∀ z ∈ Ω, proj i z ∉ range (Completion.surfaceMap disk) →
          Function.Surjective (fun γ => obs i γ z)) ∧
        (∀ᵐ z ∂(volume : Measure (Model 4)).restrict Ω,
          proj i z ∉ range (Completion.surfaceMap disk) ∧ Function.Surjective (fun γ => obs i γ z)) ∧
        ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ α.symm ∧
        ∀ O : Set (Model 4), O ⊆ B →
          ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
            proj i (α z) ∉ range (Completion.surfaceMap disk) ∧
            Function.Surjective (fun γ => obs i γ (α z)) := by
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs hG x i R A Ω hrows L t α B ht hα himage
  let p := fun z : Model 4 =>
    proj i z ∉ range (Completion.surfaceMap disk) ∧
      Function.Surjective (fun γ => obs i γ z)
  have hphysical :
      (∀ z ∈ Ω, proj i z ∉ range (Completion.surfaceMap disk) →
        Function.Surjective (fun γ => obs i γ z)) ∧
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict Ω, p z) := by
    cases i with
    | inl a => exact regular_reads S hG x a R A hrows
    | inr s => exact centered_reads S hG x s R A hrows
  refine ⟨hphysical.1, hphysical.2, ?_⟩
  exact transport_event (ctr i) Ω L t α ht hα himage p hphysical.2

end KnotHolonomy.ProofExecution20261113.OriginalSectionReadsAreSurjectiveAlmostEverywhereOnEverySelectedPhysicalCore
