import KnotHolonomy.ProofExecution20261113.OriginalASDCountablePreferredManifoldChartsKeepTheSameAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDTheSameManifoldAtlasHasBorelTangentFrameReads

noncomputable section
open Set Bundle Manifold MeasureTheory TopologicalSpace
open scoped ContDiff Manifold _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTheSameAtlasHasBorelFramesOnEveryOpenSubtype

universe u

local macro "actualTangentReadsOfCells" : term =>
  pure (Lean.mkIdent ((Lean.Name.mkNum
    `_private.KnotHolonomy.ProofExecution20261113.OriginalASDTheSameManifoldAtlasHasBorelTangentFrameReads 0).append
    `KnotHolonomy.ProofExecution20261113.OriginalASDTheSameManifoldAtlasHasBorelTangentFrameReads.actual_tangent_frame_reads_measurable_of_countable_preferred_chart_cells))

set_option linter.style.haveILetI false in
/-- A single preferred chart choice supplies Borel tangent reads on the ambient
manifold and on every open subtype with its induced charted structure. -/
theorem the_same_atlas_supplies_borel_tangent_reads_on_every_actual_open_subtype :
    ∀ (M : Type u) [TopologicalSpace M] [SecondCountableTopology M] [Nonempty M],
      let E := EuclideanSpace ℝ (Fin 4)
      ∀ (A : ChartedSpace E M),
        (letI := A; IsManifold 𝓘(ℝ,E) ∞ M) →
        ∃ (B : ChartedSpace E M) (hB : letI := B; IsManifold 𝓘(ℝ,E) ∞ M),
          B.atlas = A.atlas ∧
          letI := B
          letI := hB
          let Reads (N : Type u) [TopologicalSpace N] [ChartedSpace E N]
              [IsManifold 𝓘(ℝ,E) ∞ N] : Prop :=
            let T := TangentSpace 𝓘(ℝ,E) (M := N)
            let Map := E →L[ℝ] E
            ∀ a : N,
              @Measurable N Map (borel N) (borel Map)
                (fun q => ((trivializationAt E T q).continuousLinearMapAt ℝ q).comp
                  ((trivializationAt E T a).symmL ℝ q)) ∧
              @Measurable N Map (borel N) (borel Map)
                (fun q => ((trivializationAt E T a).continuousLinearMapAt ℝ q).comp
                  ((trivializationAt E T q).symmL ℝ q))
          Reads M ∧ ∀ U : Opens M, Reads U := by
  classical
  intro M _ _ _ E A hA
  obtain ⟨B, hB, cells, centers, hAtlas, hCells, hCover, hChart⟩ :=
    OriginalASDCountablePreferredManifoldChartsKeepTheSameAtlas.the_same_smooth_manifold_atlas_admits_a_countable_borel_chart_choice
      M A hA
  refine ⟨B, hB, hAtlas, ?_⟩
  letI := B
  letI := hB
  constructor
  · exact actualTangentReadsOfCells M cells centers hCells hCover hChart
  · intro U
    by_cases hU : Nonempty U
    · let restricted (i : ℕ) : Set U := Subtype.val ⁻¹' cells i
      have hRestricted (i : ℕ) : @MeasurableSet U (borel U) (restricted i) := by
        letI : MeasurableSpace M := borel M
        letI : BorelSpace M := ⟨rfl⟩
        letI : MeasurableSpace U := borel U
        letI : BorelSpace U := ⟨rfl⟩
        have hVal : Measurable (Subtype.val : U → M) := continuous_subtype_val.measurable
        exact hVal (hCells i)
      have hRestrictedCover (q : U) : ∃ i, q ∈ restricted i := hCover q.val
      have hChoose (i : ℕ) : ∃ q : U, (restricted i).Nonempty → q ∈ restricted i := by
        by_cases h : (restricted i).Nonempty
        · obtain ⟨q, hq⟩ := h
          exact ⟨q, fun _ => hq⟩
        · exact ⟨Classical.choice hU, fun h' => (h h').elim⟩
      choose center hCenter using hChoose
      have hRestrictedChart (i : ℕ) (q : U) (hq : q ∈ restricted i) :
          chartAt E q = chartAt E (center i) := by
        have hc := hCenter i ⟨q, hq⟩
        have hSame : chartAt E q.val = chartAt E (center i).val :=
          (hChart i q.val hq).trans (hChart i (center i).val hc).symm
        calc
          chartAt E q = (chartAt E q.val).subtypeRestr hU := Opens.chartAt_eq
          _ = (chartAt E (center i).val).subtypeRestr hU :=
            congrArg (fun chart : OpenPartialHomeomorph M E => chart.subtypeRestr hU) hSame
          _ = chartAt E (center i) := Opens.chartAt_eq.symm
      exact actualTangentReadsOfCells U restricted center hRestricted hRestrictedCover hRestrictedChart
    · exact fun a => (hU ⟨a⟩).elim

#print axioms the_same_atlas_supplies_borel_tangent_reads_on_every_actual_open_subtype

end KnotHolonomy.ProofExecution20261113.OriginalASDTheSameAtlasHasBorelFramesOnEveryOpenSubtype
