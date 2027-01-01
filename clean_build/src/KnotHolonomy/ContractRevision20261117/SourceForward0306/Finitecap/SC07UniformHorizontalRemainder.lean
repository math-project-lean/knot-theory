import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07RectangularPrism
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
open Set Filter Metric
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Use a segment inside the closed chart: no derivative through the
unavailable exterior of the halfspace is used. Compactness gives one
remainder bound uniformly over the entire time interval. -/
theorem uniform_horizontal_remainder {S : Set X} (hS : IsCompact S) (hcv : Convex ℝ S)
    (f : X × ℝ → E) (L : X × ℝ → X →L[ℝ] E)
    (hL : ContinuousOn L (S ×ˢ Icc (0:ℝ) 1))
    (hder : ∀ y ∈ S, ∀ t ∈ Icc (0:ℝ) 1, HasFDerivWithinAt (fun z => f (z,t)) (L (y,t)) S y)
    (x : X) (hx : x ∈ S) :
    ∀ c > (0:ℝ), ∀ᶠ y in nhdsWithin x S,
      ∀ t ∈ Icc (0:ℝ) 1, ‖f (y,t) - f (x,t) - L (x,t) (y-x)‖ ≤ c * ‖y-x‖ := by
  intro c hc
  have huc := (hS.prod isCompact_Icc).uniformContinuousOn_of_continuous hL
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff_le.mp huc c hc
  have hball : ball x δ ∈ nhdsWithin x S := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)
  filter_upwards [hball,self_mem_nhdsWithin] with y hy hyS
  intro t ht
  let s := S ∩ ball x δ
  let g := fun w : X => f (w,t) - f (x,t) - L (x,t) (w-x)
  let Lg := fun w : X => L (w,t) - L (x,t)
  have hg (w : X) (hw : w ∈ s) : HasFDerivWithinAt g (Lg w) s w := by
    have he : HasFDerivAt (fun a => L (x,t) (a-x)) (L (x,t)) w := by
      have H := (L (x,t)).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const x)
      simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using H
    exact (((hder w hw.1 t ht).mono inter_subset_left).sub_const (f (x,t))).sub he.hasFDerivWithinAt
  have hg_bound (w : X) (hw : w ∈ s) : ‖Lg w‖ ≤ c := by
    have hdist : dist (w,t) (x,t) ≤ δ := by
      simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using (mem_ball.mp hw.2).le
    simpa [Lg, dist_eq_norm] using hclose (w,t) ⟨hw.1,ht⟩ (x,t) ⟨hx,ht⟩ hdist
  have hs : Convex ℝ s := hcv.inter (convex_ball _ _)
  have hdist := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hg_bound
    ⟨hx,mem_ball_self hδ⟩ ⟨hyS,hy⟩
  simpa [g] using hdist

#print axioms uniform_horizontal_remainder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
