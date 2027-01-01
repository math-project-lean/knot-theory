import DG09965OpenFiniteRoute
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
/-- Common regular parameter using only the new finite-compact critical
image route, followed by finite union and positive ball measure. -/
theorem finite_regular_finite_route {d:ℕ} {ι:Type*} [Fintype ι]
    (f:ι→Coord d→Coord d) (U:ι→Set (Coord d))
    (hU:∀j,IsOpen (U j)) (hf:∀j,ContDiffOn ℝ 1 (f j) (U j))
    (c:Coord d) (ε:ℝ) (hε:0<ε) :
    ∃y∈Metric.ball c ε,∀j x,x∈U j→f j x=y→Function.Bijective (fderiv ℝ (f j) x) := by
  let bad:Set (Coord d) := ⋃j,f j '' criticalSet (f j) (U j)
  have hz:volume bad=0 := measure_iUnion_null
    (fun j => open_critical_null_finite_route (f j) (U j) (hU j) (hf j))
  have hn:¬Metric.ball c ε⊆bad := by
    intro hs
    have hm:volume (Metric.ball c ε)≤volume bad := measure_mono hs
    rw [hz] at hm
    exact (Metric.measure_ball_pos volume c hε).not_ge hm
  obtain ⟨y,hy,hny⟩ := not_subset.mp hn
  refine ⟨y,hy,?_⟩
  intro j x hx hxy
  apply det_ne_zero_bijective
  intro hdet
  exact hny (mem_iUnion.mpr ⟨j,x,⟨hx,hdet⟩,hxy⟩)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
