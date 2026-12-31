import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

/-!
The literal physical measures on the original finite body patches and the two
original end regions.  The second theorem supplies physical coefficient L²
cutoff maps for these same measures and the same scalar cutoffs.  It does not
identify a native rank-one graph with a closed Hessian cylinder.
-/

noncomputable section
open Set Function MeasureTheory Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013
open scoped Topology Manifold ContDiff ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualMeasures
universe u

/-- The two literal local-measure clauses of the original V002 contract. -/
def SameOriginalChartMeasuresExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  ∀ (q : ℕ) (V : Fin q → Set P) (endRegion : Bool → Set P),
    (∀ j, IsOpen (V j)) → (∀ e, IsOpen (endRegion e)) →
    let I := Fin q ⊕ Bool
    let chart : I → Set P := Sum.elim V endRegion
    ∃ (νloc : ∀ i, Measure (↥(chart i))),
      (∀ i, νloc i = Measure.comap (fun p : ↥(chart i) => p.val) S.measure) ∧
      (∀ i, MeasurePreserving (fun p : ↥(chart i) => p.val)
        (νloc i) (S.measure.restrict (chart i)))

theorem same_original_atlas_has_its_literal_pullback_measures
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : SameOriginalChartMeasuresExpected S := by
  unfold SameOriginalChartMeasuresExpected
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro q V endRegion hV hEnd I chart
  let νloc (i : I) : Measure (↥(chart i)) :=
    Measure.comap (fun p : ↥(chart i) => p.val) S.measure
  have hChart (i : I) : IsOpen (chart i) := by
    cases i with
    | inl j => exact hV j
    | inr e => exact hEnd e
  refine ⟨νloc, fun _ => rfl, ?_⟩
  intro i
  exact ⟨measurable_subtype_coe, map_comap_subtype_coe (hChart i).measurableSet S.measure⟩

/-- Physical target coefficient cutoffs on the actual chart subtypes, with
identity coefficient frames and the original twelve-dimensional target. -/
def SameOriginalPhysicalTargetCutoffsExpected
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let N := EuclideanSpace ℝ (Fin 12)
  let Y := Lp N 2 S.measure
  ∀ (q : ℕ) (V : Fin q → Set P) (endRegion : Bool → Set P)
    (χ : (Fin q ⊕ Bool) → P → ℝ),
    (∀ j, IsOpen (V j)) → (∀ e, IsOpen (endRegion e)) →
    (∀ i : Fin q ⊕ Bool, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
      ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) →
    (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) →
    (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) →
    let I := Fin q ⊕ Bool
    let chart : I → Set P := Sum.elim V endRegion
    let νloc : ∀ i, Measure (↥(chart i)) :=
      fun i => Measure.comap (fun p : ↥(chart i) => p.val) S.measure
    let YL := fun i => Lp N 2 (νloc i)
    ∀ i : I,
      ∃ (read : Y →L[ℝ] YL i) (ret : YL i →L[ℝ] Y)
        (sq : Y →L[ℝ] Y) (sqc : YL i →L[ℝ] YL i),
        ‖read‖ ≤ 1 ∧ ‖ret‖ ≤ 1 ∧ ‖sq‖ ≤ 1 ∧ ‖sqc‖ ≤ 1 ∧
        (∀ f : Y, (fun p => read f p) =ᵐ[νloc i]
          fun p : ↥(chart i) => χ i p.val • f p.val) ∧
        (∀ f : YL i, (fun p : ↥(chart i) => ret f p.val) =ᵐ[νloc i]
          fun p => χ i p.val • f p) ∧
        (∀ f : YL i, (fun p : P => ret f p) =ᵐ[S.measure.restrict (chart i)ᶜ] 0) ∧
        (∀ f : Y, (fun p => sq f p) =ᵐ[S.measure]
          fun p => (χ i p ^ 2) • f p) ∧
        (∀ f : YL i, (fun p => sqc f p) =ᵐ[νloc i]
          fun p => (χ i p.val ^ 2) • f p) ∧
        ret.comp read = sq ∧ read.comp ret = sqc

theorem same_original_chart_measures_supply_the_actual_physical_target_cutoffs
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : SameOriginalPhysicalTargetCutoffsExpected S := by
  unfold SameOriginalPhysicalTargetCutoffsExpected
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro N Y q V endRegion χ hV hEnd hχ hBody hEnds I chart νloc YL i
  have hChart : IsOpen (chart i) := by
    cases i with
    | inl j => exact hV j
    | inr e => exact hEnd e
  have hSupport : tsupport (χ i) ⊆ chart i := by
    cases i with
    | inl j => exact hBody j
    | inr e => exact hEnds e
  have he : MeasurableEmbedding (fun p : ↥(chart i) => (p.val : P)) :=
    MeasurableEmbedding.subtype_coe hChart.measurableSet
  have hBound : ∀ p, |χ i p| ≤ 1 := by
    intro p
    rw [abs_of_nonneg ((hχ i).2 p).1]
    exact ((hχ i).2 p).2
  have hOff : ∀ p ∉ range (fun p : ↥(chart i) => (p.val : P)), χ i p = 0 := by
    intro p hp
    by_contra hne
    exact hp ⟨⟨p, hSupport (subset_tsupport (χ i) hne)⟩, rfl⟩
  have hData :=
    OriginalASDActualWeightedAtlasAndFredholm.original_chart_pullback_volume_and_frames_supply_the_literal_cutoff_read_and_return
      P (↥(chart i)) S.measure N N (fun p => p.val) he
      (χ i) (hχ i).1.continuous.measurable hBound hOff
      (fun _ => ContinuousLinearMap.id ℝ N) (fun _ => ContinuousLinearMap.id ℝ N)
      1 1 (by norm_num) (by norm_num) aestronglyMeasurable_const aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ => ⟨ContinuousLinearMap.norm_id_le,
        ContinuousLinearMap.norm_id_le, by simp, by simp⟩)
  simpa only [ContinuousLinearMap.id_apply, Subtype.range_coe] using hData.2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002ActualMeasures
