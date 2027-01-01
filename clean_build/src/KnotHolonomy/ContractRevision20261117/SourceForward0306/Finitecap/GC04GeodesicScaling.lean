import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04ZeroSectionConsumer
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
def reparam {m : ℕ} (c : ℝ) (Y : ℝ → Coord m × Coord m) (t : ℝ) : Coord m × Coord m :=
  ((Y (c*t)).1,c • (Y (c*t)).2)
theorem reparam_equation {m : ℕ} (g : MetricCoeff m) (c t : ℝ)
    (Y : ℝ → Coord m × Coord m) (hY : HasDerivAt Y (spray g (Y (c*t))) (c*t)) :
    HasDerivAt (reparam c Y) (spray g (reparam c Y t)) t := by
  have h := solution_components _ _ _ hY
  have ht : HasDerivAt (fun s : ℝ => c*s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h1 := h.1.scomp t ht
  have h2 := (h.2.scomp t ht).const_smul c
  change HasDerivAt (fun x => ((Y (c*x)).1, c • (Y (c*x)).2)) _ t
  simpa [reparam,spray,acceleration_smul,smul_smul,pow_two,Function.comp_def] using h1.prodMk h2
/-- The chosen solution with scaled velocity agrees with the rescaled chosen
solution, for every |c|≤1. No differentiability in initial parameters assumed. -/
theorem flow_scale {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer) (p v : Coord m) (c : ℝ) (hc : |c| ≤ 1)
    (hv : (p,v) ∈ Metric.thickening D.radius (phaseZero K))
    (hw : (p,c • v) ∈ Metric.thickening D.radius (phaseZero K)) :
    ∀ t ∈ Ioo (-D.time) D.time, D.flow (p,c • v) t = reparam c (D.flow (p,v)) t := by
  have hct (t : ℝ) (h : t ∈ Ioo (-D.time) D.time) : c*t ∈ Icc (-D.time) D.time := by
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg t)).trans (by simpa using (abs_lt.mpr h).le)
  have h0 : (0:ℝ) ∈ Ioo (-D.time) D.time := ⟨neg_lt_zero.mpr D.time_pos,D.time_pos⟩
  apply D.unique_in_chart h0
  · simp [reparam,D.initial _ hw,D.initial _ hv]
  · intro t ht
    exact hio (D.chart_bound _ hw t ⟨ht.1.le,ht.2.le⟩)
  · intro t ht
    exact D.equation _ hw t ⟨ht.1.le,ht.2.le⟩
  · intro t ht
    exact reparam_equation _ _ _ _ (D.equation _ hv _ (hct t ht))
#print axioms reparam_equation
#print axioms flow_scale
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
