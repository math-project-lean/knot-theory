import KnotHolonomy.ProofExecution20261113.OriginalASDCountablePreferredManifoldChartsKeepTheSameAtlas

noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped ContDiff Manifold _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTheSameManifoldAtlasHasBorelTangentFrameReads

universe u

/-- The given countable Borel cells suffice for both preferred tangent frame
reads on the same charted manifold. -/
private theorem actual_tangent_frame_reads_measurable_of_countable_preferred_chart_cells
    (M : Type u) [TopologicalSpace M] :
    let E := EuclideanSpace ℝ (Fin 4)
    ∀ [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
      (U : ℕ → Set M) (center : ℕ → M),
      (∀ i, @MeasurableSet M (borel M) (U i)) →
      (∀ q, ∃ i, q ∈ U i) →
      (∀ i q, q ∈ U i → chartAt E q = chartAt E (center i)) →
      let T := TangentSpace 𝓘(ℝ,E) (M := M)
      let Map := E →L[ℝ] E
      ∀ a : M,
        @Measurable M Map (borel M) (borel Map)
          (fun q => ((trivializationAt E T q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt E T a).symmL ℝ q)) ∧
        @Measurable M Map (borel M) (borel Map)
          (fun q => ((trivializationAt E T a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt E T q).symmL ℝ q)) := by
  classical
  intro E _ _ U center hU hCover hChart T Map
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : MeasurableSpace Map := borel Map
  letI : BorelSpace Map := ⟨rfl⟩
  let fixed (sourcePoint targetPoint q : M) : Map :=
    ((trivializationAt E T targetPoint).continuousLinearMapAt ℝ q).comp
      ((trivializationAt E T sourcePoint).symmL ℝ q)
  -- A fixed read is the continuous transition on its overlap, extended by zero.
  have hFixed (sourcePoint targetPoint : M) : Measurable (fixed sourcePoint targetPoint) := by
    let e := trivializationAt E T sourcePoint
    let e' := trivializationAt E T targetPoint
    let overlap := e.baseSet ∩ e'.baseSet
    let transition (q : M) : Map := e.coordChangeL ℝ e' q
    have hContinuous : ContinuousOn transition overlap :=
      continuousOn_coordChange ℝ e e'
    have hOverlap : MeasurableSet overlap :=
      (e.open_baseSet.inter e'.open_baseSet).measurableSet
    have hPiece : fixed sourcePoint targetPoint = overlap.piecewise transition (fun _ => 0) := by
      funext q
      apply ContinuousLinearMap.ext
      intro x
      by_cases hq : q ∈ overlap
      · rw [Set.piecewise_eq_of_mem _ _ _ hq]
        change e'.continuousLinearMapAt ℝ q (e.symmL ℝ q x) = e.coordChangeL ℝ e' q x
        rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e' hq.2, e.symmL_apply hq.1,
          e.coordChangeL_apply (R := ℝ) e' hq]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hq]
        change e'.continuousLinearMapAt ℝ q (e.symmL ℝ q x) = 0
        by_cases he : q ∈ e.baseSet
        · have he' : q ∉ e'.baseSet := fun h => hq ⟨he, h⟩
          change e'.linearMapAt ℝ q (e.symmL ℝ q x) = 0
          simp [Trivialization.linearMapAt_def_of_notMem (R := ℝ) e' he']
        · rw [e.symmL_apply_of_notMem he, map_zero]
    rw [hPiece]
    exact hContinuous.measurable_piecewise continuous_const.continuousOn hOverlap
  have hTriv (i : ℕ) (q : M) (hq : q ∈ U i) :
      trivializationAt E T q = trivializationAt E T (center i) := by
    have hAch : achart E q = achart E (center i) := Subtype.ext (hChart i q hq)
    simp only [TangentBundle.trivializationAt_eq_localTriv (I := 𝓘(ℝ,E)), hAch]
    rfl
  have hPatch (f : ℕ → M → Map) (hf : ∀ i, Measurable (f i)) (g : M → Map)
      (hAgree : ∀ i q, q ∈ U i → g q = f i q) : Measurable g := by
    have h := CountableBorelPatch.patch_measurable U hCover hU f
      (fun i => (hf i).comp measurable_subtype_coe)
    have hEq : CountableBorelPatch.patch U hCover f = g := by
      funext q
      let i := CountableBorelPatch.firstIndex U hCover q
      have hCell : q ∈ CountableBorelPatch.cell U i :=
        CountableBorelPatch.firstIndex_mem U hCover q
      rw [CountableBorelPatch.patch_on_cell U hCover f i q hCell]
      exact (hAgree i q (CountableBorelPatch.cell_subset U i hCell)).symm
    rwa [hEq] at h
  intro a
  constructor
  · apply hPatch (fun i => fixed a (center i)) (fun i => hFixed a (center i))
      (fun q => fixed a q q)
    intro i q hq
    simp only [fixed, hTriv i q hq]
  · apply hPatch (fun i => fixed (center i) a) (fun i => hFixed (center i) a)
      (fun q => fixed q a q)
    intro i q hq
    simp only [fixed, hTriv i q hq]

/-- Both actual frame reads are Borel after choosing the preferred charts
from a countable cover in the same smooth manifold atlas. -/
theorem the_same_smooth_manifold_atlas_admits_the_actual_borel_tangent_frame_reads :
    ∀ (M : Type u) [TopologicalSpace M] [SecondCountableTopology M] [Nonempty M],
      let E := EuclideanSpace ℝ (Fin 4)
      ∀ (A : ChartedSpace E M),
        (letI := A; IsManifold 𝓘(ℝ,E) ∞ M) →
        ∃ (B : ChartedSpace E M) (hB : letI := B; IsManifold 𝓘(ℝ,E) ∞ M),
          B.atlas = A.atlas ∧
          letI := B
          letI := hB
          let T := TangentSpace 𝓘(ℝ,E) (M := M)
          let Map := E →L[ℝ] E
          ∀ a : M,
            @Measurable M Map (borel M) (borel Map)
              (fun q => ((trivializationAt E T q).continuousLinearMapAt ℝ q).comp
                ((trivializationAt E T a).symmL ℝ q)) ∧
            @Measurable M Map (borel M) (borel Map)
              (fun q => ((trivializationAt E T a).continuousLinearMapAt ℝ q).comp
                ((trivializationAt E T q).symmL ℝ q)) := by
  classical
  intro M _ _ _ E A hA
  obtain ⟨B, hB, U, center, hAtlas, hU, hCover, hChart⟩ :=
    OriginalASDCountablePreferredManifoldChartsKeepTheSameAtlas.the_same_smooth_manifold_atlas_admits_a_countable_borel_chart_choice
      M A hA
  refine ⟨B, hB, hAtlas, ?_⟩
  letI := B
  letI := hB
  exact actual_tangent_frame_reads_measurable_of_countable_preferred_chart_cells
    M U center hU hCover hChart

#print axioms the_same_smooth_manifold_atlas_admits_the_actual_borel_tangent_frame_reads
end KnotHolonomy.ProofExecution20261113.OriginalASDTheSameManifoldAtlasHasBorelTangentFrameReads
