import Gauge1097Determinant
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
variable {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem weighted1097_transport {mu:Measure A} {nu:Measure B} {e:A→B}
 (he:MeasurableEmbedding e) (hp:MeasurePreserving e mu nu) (f:B→ℝ≥0∞):
 Measure.map e (mu.withDensity (f∘e))=nu.withDensity f :=by
 apply Measure.ext
 intro s hs
 rw [Measure.map_apply he.measurable hs,withDensity_apply _ (he.measurable hs),withDensity_apply _ hs]
 have eq:=he.lintegral_map (μ:=mu) (s.indicator f)
 rw [hp.map_eq] at eq
 have ind:(fun a=>s.indicator f (e a))=(e⁻¹' s).indicator (f∘e):=by
  funext a
  by_cases ha:e a∈s <;> simp [ha]
 rw [ind,lintegral_indicator (he.measurable hs),lintegral_indicator hs] at eq
 exact eq.symm

#print axioms weighted1097_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306
