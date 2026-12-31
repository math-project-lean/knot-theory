import KnotHolonomy.ProofExecution20261113.CountableChartCover
import KnotHolonomy.ProofExecution20261113.CountableBorelPatch
import KnotHolonomy.ProofExecution20261113.LocalTensorChartReadout
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.TensorHSReadout
open KnotHolonomy.ProofExecution20261113.LocalTensorChartReadout
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
run_cmd Lean.logInfo "GLOBAL_TRIVIAL_TENSOR:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.GlobalTrivialTensorReadout
universe u v
variable {n r p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M]
variable {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev U : ℕ → Set M := CountableChartCover.patches (H := Model n) (F := F)
  (V := Bundle.Trivial M F)

theorem cover (q : M) : ∃ i, q ∈ U (n := n) (M := M) (F := F) i :=
  CountableChartCover.patches_cover q

def localMap (g : SmoothMetric (n := n) M) (bF : OrthonormalBasis (Fin r) ℝ F)
    (i : ℕ) : NativeField (n := n) (p := p) (M := M) (F := F) →ₗ[ℝ]
      (M → EuclideanSpace ℝ (Index n r p)) :=
  match CountableChartCover.centers (H := Model n) (F := F) (V := Bundle.Trivial M F) i with
  | none => 0
  | some a =>
    { toFun := fun T q => localReadout g a bF T (extChartAt (𝓡 n) a q)
      map_add' := by intro T S; funext q; exact congrFun ((localReadout g a bF).map_add T S) _
      map_smul' := by intro c T; funext q; exact congrFun ((localReadout g a bF).map_smul c T) _ }

def globalReadout (g : SmoothMetric (n := n) M) (bF : OrthonormalBasis (Fin r) ℝ F) :
    NativeField (n := n) (p := p) (M := M) (F := F) →ₗ[ℝ]
      (M → EuclideanSpace ℝ (Index n r p)) :=
  CountableBorelPatch.linearPatch (U (n := n) (M := M) (F := F)) (cover (n := n) (M := M) (F := F)) (localMap g bF)

theorem localMap_full_value (g : SmoothMetric (n := n) M)
    (bF : OrthonormalBasis (Fin r) ℝ F) : (fun i T q => localMap (p := p) g bF i T q) =
      fun i T q => match CountableChartCover.centers (H := Model n) (F := F)
        (V := Bundle.Trivial M F) i with
        | none => 0
        | some a => localReadout g a bF T (extChartAt (𝓡 n) a q) := by
  funext i T q
  cases hc : CountableChartCover.centers (H := Model n) (F := F) (V := Bundle.Trivial M F) i <;> simp [localMap, hc]
theorem globalReadout_full_value (g : SmoothMetric (n := n) M)
    (bF : OrthonormalBasis (Fin r) ℝ F) : ⇑(globalReadout (p := p) g bF) =
      fun T q => localMap g bF (CountableBorelPatch.firstIndex (U (n := n) (M := M) (F := F)) (cover (n := n) (M := M) (F := F)) q) T q := rfl

theorem globalReadout_on_cell (g : SmoothMetric (n := n) M)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (i : ℕ) (q : M) (hq : q ∈ CountableBorelPatch.cell (U (n := n) (M := M) (F := F)) i) :
    globalReadout g bF T q = localMap g bF i T q := by
  exact CountableBorelPatch.patch_on_cell (U (n := n) (M := M) (F := F)) (cover (n := n) (M := M) (F := F)) (fun i => localMap g bF i T) i q hq

run_cmd Lean.logInfo "GLOBAL_TRIVIAL_TENSOR:DATA_NOT_PASS"

theorem localMap_measurable [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (n := n) M) (bF : OrthonormalBasis (Fin r) ℝ F)
    (T : NativeTensor (n := n) (M := M) F (p := p)) (hT : SmoothTensor F T) (i : ℕ) :
    CountableBorelPatch.LocalMeasurable (U (n := n) (M := M) (F := F) i) (localMap g bF i T) := by
  classical
  cases hc : CountableChartCover.centers (H := Model n) (F := F) (V := Bundle.Trivial M F) i with
  | none =>
    simp [CountableBorelPatch.LocalMeasurable, localMap, hc]
  | some a =>
    have hs : U (n := n) (M := M) (F := F) i ⊆ (extChartAt (𝓡 n) a).source := by
      intro q hq
      have hq' := CountableChartCover.patches_membership i q hq
      rcases hq' with ⟨b, hb, hsource, _⟩
      rw [hc] at hb
      cases hb
      simpa only [extChartAt_source] using hsource
    have hcont : Continuous (fun q : U (n := n) (M := M) (F := F) i =>
        (⟨extChartAt (𝓡 n) a q.1, (extChartAt (𝓡 n) a).map_source (hs q.2)⟩ :
          (extChartAt (𝓡 n) a).target)) := by
      apply Continuous.subtype_mk
      exact ((continuousOn_extChartAt a).mono hs).domRestrict
    have hm := localReadout_restrict_measurable g a bF T
      ((original_smooth_iff_chart F T).1 hT a)
    simpa [CountableBorelPatch.LocalMeasurable, localMap, hc, Function.comp_def] using hm.comp hcont.measurable

theorem globalReadout_measurable [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (n := n) M) (bF : OrthonormalBasis (Fin r) ℝ F)
    (T : NativeTensor (n := n) (M := M) F (p := p)) (hT : SmoothTensor F T) :
    Measurable (globalReadout g bF T) := by
  change Measurable (CountableBorelPatch.patch (U (n := n) (M := M) (F := F)) (cover (n := n) (M := M) (F := F)) (fun i => localMap g bF i T))
  apply CountableBorelPatch.patch_measurable
  · intro i; exact CountableChartCover.patches_measurable i
  · intro i; exact localMap_measurable g bF T hT i

theorem globalReadout_stronglyMeasurable [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric (n := n) M) (bF : OrthonormalBasis (Fin r) ℝ F)
    (T : NativeTensor (n := n) (M := M) F (p := p)) (hT : SmoothTensor F T) :
    StronglyMeasurable (globalReadout g bF T) :=
  (globalReadout_measurable g bF T hT).stronglyMeasurable

run_cmd Lean.logInfo "GLOBAL_TRIVIAL_TENSOR:MEASURABLE_NOT_PASS"

theorem selected_chart (g : SmoothMetric (n := n) M)
    (bF : OrthonormalBasis (Fin r) ℝ F) (q : M) :
    ∃ a : M, q ∈ (extChartAt (𝓡 n) a).source ∧
      ∀ T : NativeField (n := n) (p := p) (M := M) (F := F),
        globalReadout g bF T q = localReadout g a bF T (extChartAt (𝓡 n) a q) := by
  let i := CountableBorelPatch.firstIndex (U (n := n) (M := M) (F := F)) (cover (n := n) (M := M) (F := F)) q
  have hcell : q ∈ CountableBorelPatch.cell (U (n := n) (M := M) (F := F)) i := CountableBorelPatch.firstIndex_mem (U (n := n) (M := M) (F := F)) (cover (n := n) (M := M) (F := F)) q
  have hp : q ∈ (U (n := n) (M := M) (F := F)) i := CountableBorelPatch.cell_subset (U (n := n) (M := M) (F := F)) i hcell
  obtain ⟨a, ha, hs, _⟩ := CountableChartCover.patches_membership i q hp
  refine ⟨a, ?_, ?_⟩
  · simpa only [extChartAt_source] using hs
  · intro T
    rw [globalReadout_on_cell g bF T i q hcell]
    simp [localMap, ha]

private theorem transport_norm_sq (g : SmoothMetric (n := n) M)
    (T : NativeField (n := n) (p := p) (M := M) (F := F))
    (q' q : M) (e : q' = q) (b : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q')) :
    (∑ alpha : Fin p → Fin n,
      ‖PhysicalTangent.physicalTensor g q' (T q') (fun j => b (alpha j))‖ ^ 2) =
    (∑ alpha : Fin p → Fin n,
      ‖PhysicalTangent.physicalTensor g q (T q)
        (fun j => ((e ▸ b) : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q)) (alpha j))‖ ^ 2) := by
  cases e
  rfl
theorem globalReadout_selected_norm_sq (g : SmoothMetric (n := n) M)
    (bF : OrthonormalBasis (Fin r) ℝ F)
    (T : NativeField (n := n) (p := p) (M := M) (F := F)) (q : M) :
    ∃ (a : M) (hs : q ∈ (extChartAt (𝓡 n) a).source),
      ‖globalReadout g bF T q‖ ^ 2 =
        ∑ alpha : Fin p → Fin n,
          ‖PhysicalTangent.physicalTensor g q (T q)
            (fun j => (((extChartAt (𝓡 n) a).left_inv hs ▸
              physicalONB g a (extChartAt (𝓡 n) a q)
                ((extChartAt (𝓡 n) a).map_source hs)) :
                  OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q)) (alpha j))‖ ^ 2 := by
  obtain ⟨a, hs, heq⟩ := selected_chart (p := p) g bF q
  refine ⟨a, hs, ?_⟩
  rw [heq T, localReadout_norm_sq g a bF T _ ((extChartAt (𝓡 n) a).map_source hs)]
  exact transport_norm_sq g T _ q ((extChartAt (𝓡 n) a).left_inv hs) _

theorem globalReadout_injective (g : SmoothMetric (n := n) M)
    (bF : OrthonormalBasis (Fin r) ℝ F) :
    Function.Injective (globalReadout (p := p) g bF) := by
  intro T S h
  funext q
  obtain ⟨a, hs, heq⟩ := selected_chart (p := p) g bF q
  have hz := (extChartAt (𝓡 n) a).map_source hs
  have hh := congrFun h q
  rw [heq T, heq S, localReadout_coord g a bF T _ hz,
    localReadout_coord g a bF S _ hz] at hh
  have hp := coord_injective (physicalONB g a (extChartAt (𝓡 n) a q) hz) bF hh
  have hn := congrArg (PhysicalTangent.nativeTensor g ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a q))) hp
  have hh' : T ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a q)) =
      S ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a q)) := by
    simpa only [PhysicalTangent.native_physical] using hn
  exact (congrArg (fun x => T x = S x) ((extChartAt (𝓡 n) a).left_inv hs)) ▸ hh'

run_cmd Lean.logInfo "GLOBAL_TRIVIAL_TENSOR:POINTWISE_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.GlobalTrivialTensorReadout
run_cmd Lean.logInfo "GLOBAL_TRIVIAL_TENSOR:SOURCE_EOF_NOT_PASS"





