import FiberMetricDescent
import GG02OriginalProjectionQuotient
noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {M B : Type*} [TopologicalSpace M] [TB : TopologicalSpace B]
/-- Even with a branched (not locally invertible) quotient, the small-diameter condition upstairs transfers openness from the image metric to the existing quotient topology. -/
theorem image_metric_open_isOriginal (f : M → B) (q : IsQuotientMap f)
    (ρ : M → M → ENNReal) (D : EMetricSpace B) (short : ∀ a b,D.edist (f a) (f b)≤ρ a b)
    (small : ∀ a ε, 0<ε → ∃ U : Set M,IsOpen U ∧ a∈U ∧ ∀ b∈U,ρ a b<ENNReal.ofReal ε)
    (V : Set B) (ho : @IsOpen B D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace V) :
    IsOpen V := by
  apply q.isOpen_preimage.mp
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  obtain ⟨r,hr,bs⟩ := (@EMetric.isOpen_iff B V D.toPseudoEMetricSpace).mp ho (f a) ha
  have hh : ∃ ε : ℝ,0<ε ∧ ENNReal.ofReal ε<r := by
    by_cases top : r=⊤
    · exact ⟨1,zero_lt_one,top ▸ ENNReal.ofReal_lt_top⟩
    · have hpos : 0<r.toReal := ENNReal.toReal_pos hr.ne' top
      refine ⟨r.toReal/2,by positivity,?_⟩
      conv_rhs => rw [←ENNReal.ofReal_toReal top]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  obtain ⟨ε,he,her⟩ := hh
  obtain ⟨U,hU,haU,bd⟩ := small a ε he
  refine ⟨U,?_,hU,haU⟩
  intro b hb
  apply bs
  change D.edist (f b) (f a)<r
  rw [D.edist_comm (f b) (f a)]
  exact (short a b).trans_lt ((bd b hb).trans her)

theorem image_metric_topology_eq_original (f : M → B) (q : IsQuotientMap f)
    (ρ : M → M → ENNReal) (D : EMetricSpace B) (short : ∀ a b,D.edist (f a) (f b)≤ρ a b)
    (small : ∀ a ε, 0<ε → ∃ U : Set M,IsOpen U ∧ a∈U ∧ ∀ b∈U,ρ a b<ENNReal.ofReal ε)
    (prior : ∀ V : Set B,IsOpen V → @IsOpen B D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace V) :
    D.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace=TB := by
  apply TopologicalSpace.ext
  funext V
  apply propext
  exact ⟨image_metric_open_isOriginal f q ρ D short small V,prior V⟩
#print axioms image_metric_topology_eq_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
