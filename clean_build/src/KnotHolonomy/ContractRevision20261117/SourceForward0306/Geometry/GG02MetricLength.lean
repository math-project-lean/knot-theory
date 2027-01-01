import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02DetourControl
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

abbrev CoordinateMetric := Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ

def coordinateMetricSpeed (g : CoordinateMetric) (z : Model 4 × Model 4) : ℝ :=
  Real.sqrt (g z.1 z.2 z.2)

def coordinateMetricLength (g : CoordinateMetric) (γ v : ℝ → Model 4) : ℝ :=
  ∫ t in Icc (0:ℝ) 1, coordinateMetricSpeed g (γ t,v t)

theorem coordinateMetricSpeed_positive (g : CoordinateMetric) (x v : Model 4)
    (h : 0<g x v v) : 0<coordinateMetricSpeed g (x,v) := Real.sqrt_pos.mpr h

/-- The compact bound is constructed from the very same tangent-quadratic
function. It is not a replacement constant metric or a supplied length bound. -/
theorem coordinateMetricSpeed_compact_bound (g : CoordinateMetric)
    (K : Set (Model 4 × Model 4)) (hK : IsCompact K)
    (hg : ContinuousOn (fun z : Model 4 × Model 4 => g z.1 z.2 z.2) K) :
    ∃ C : ℝ, 0<C ∧ ∀z∈K, ‖coordinateMetricSpeed g z‖≤C := by
  have hs : ContinuousOn (coordinateMetricSpeed g) K := Real.continuous_sqrt.comp_continuousOn hg
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hs
  refine ⟨|C|+1,by positivity,?_⟩
  intro z hz
  exact (hC z hz).trans (by linarith [le_abs_self C])

/-- Local variable-metric length convergence on a constructed compact
position/velocity domain. The hypotheses here are curve regularity and the
original quadratic metric continuity, never the desired length conclusion. -/
theorem coordinateMetricLength_tendsto (g : CoordinateMetric)
    (K : Set (Model 4 × Model 4)) (hK : IsCompact K)
    (hg : ContinuousOn (fun z : Model 4 × Model 4 => g z.1 z.2 z.2) K)
    (γ v : ℝ → Model 4) (γn vn : ℕ → ℝ → Model 4)
    (hc : ∀n, ContinuousOn (fun t => (γn n t,vn n t)) (Icc (0:ℝ) 1))
    (hnK : ∀n, ∀t∈Icc (0:ℝ) 1, (γn n t,vn n t)∈K)
    (hlim : ∀t∈Icc (0:ℝ) 1, Tendsto (fun n => (γn n t,vn n t)) atTop (𝓝 (γ t,v t)))
    (hKlim : ∀t∈Icc (0:ℝ) 1, (γ t,v t)∈K) :
    Tendsto (fun n => coordinateMetricLength g (γn n) (vn n)) atTop
      (𝓝 (coordinateMetricLength g γ v)) := by
  have hs : ContinuousOn (coordinateMetricSpeed g) K := Real.continuous_sqrt.comp_continuousOn hg
  obtain ⟨C,hC,hbound⟩ := coordinateMetricSpeed_compact_bound g K hK hg
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => C)
  · exact Eventually.of_forall (fun n => (hs.comp (hc n) (hnK n)).aestronglyMeasurable measurableSet_Icc)
  · apply Eventually.of_forall
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hbound _ (hnK n t ht)
  · exact integrable_const C
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply (hs (γ t,v t) (hKlim t ht)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hlim t ht,Eventually.of_forall (fun n => hnK n t ht)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.coordinateMetricSpeed_compact_bound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.coordinateMetricLength_tendsto
