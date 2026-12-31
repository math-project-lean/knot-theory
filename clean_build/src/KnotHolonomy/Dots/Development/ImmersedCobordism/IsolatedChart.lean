import KnotHolonomy.Dots.Development.ImmersedCobordism.AmbientStraightening

/-! # Ambient straightening isolated from every other sheet of the actual closed disk -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Compactness removes all other sheets from the constructed positive ambient chart.
The resulting inverse chart has the literal zero-normal-coordinate formula on every
point of the whole closed disk whose image lies in the chart target. -/
theorem exists_isolated_positive_chart (d : ImmersedDisk K) {p : E2}
    (hp : p ∈ interiorD2) (hsingle : d.map p ∉ doubleImages d.map) :
    ∃ e : OpenPartialHomeomorph E4 E4,
      0 ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ v ∈ e.source, 0 < LinearMap.det (fderiv ℝ e v).toLinearMap) ∧
      e.target ⊆ Metric.ball (0 : E4) 1 ∧
      (∀ u, e (sourcePlane u) = d.map (p + u)) ∧
      (∀ q ∈ closedD2, d.map q ∈ e.target →
        sourcePlane (q - p) ∈ e.source ∧ e.symm (d.map q) = sourcePlane (q - p)) := by
  obtain ⟨T, e₀, he₀, hzero, _, ht, hpos, htarget, hplane⟩ :=
    exists_positive_ambient_chart d hp
  have he₀smooth : ContDiff ℝ ∞ e₀ := by
    have heq : (e₀ : E4 → E4) = ambientExtension d p T := funext he₀
    rw [heq]
    exact ambientExtension_smooth d p T
  let W : Set E2 := (fun q => sourcePlane (q - p)) ⁻¹' e₀.source
  have hW : IsOpen W := e₀.open_source.preimage
    (sourcePlane.continuous.comp (continuous_id.sub continuous_const))
  have hpW : p ∈ W := by simpa [W] using hzero
  obtain ⟨ε, hε, hiso⟩ := exists_ambient_isolation d hp hsingle hW hpW
  let U : Set E4 := e₀ ⁻¹' Metric.ball (d.map p) ε
  have hU : IsOpen U := Metric.isOpen_ball.preimage he₀smooth.continuous
  let e := e₀.restrOpen U hU
  have hzeroU : (0 : E4) ∈ U := by
    change e₀ 0 ∈ Metric.ball (d.map p) ε
    simpa [he₀] using Metric.mem_ball_self (x := d.map p) hε
  have he : ∀ u, e (sourcePlane u) = d.map (p + u) := hplane
  refine ⟨e, ⟨hzero, hzeroU⟩, he₀smooth, ht.mono (fun _ h => h.1),
    (fun v hv => hpos v hv.1), (fun y hy => htarget hy.1), he, ?_⟩
  intro q hq hqtarget
  have hnear : d.map q ∈ Metric.ball (d.map p) ε := by
    have h := (e.map_target hqtarget).2
    change e (e.symm (d.map q)) ∈ Metric.ball (d.map p) ε at h
    rwa [e.right_inv hqtarget] at h
  have hqW := hiso q hq hnear
  have hpeq : p + (q - p) = q := by abel
  have hsource : sourcePlane (q - p) ∈ e.source := by
    refine ⟨hqW, ?_⟩
    change e₀ (sourcePlane (q - p)) ∈ Metric.ball (d.map p) ε
    rwa [hplane, hpeq]
  refine ⟨hsource, ?_⟩
  have hinv := e.left_inv hsource
  rwa [he, hpeq] at hinv

end KnotHolonomy.Dots.Development.ImmersedCobordism
