import ChartCostAtoms
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem relativeCompactNormalTube (F : AxisNormalBox →L[ℝ] E) {K V R T : Set E}
    (k : IsCompact K) (ov : IsOpen V) (kv : K⊆V) (kr : K⊆R) (vt : V∩R⊆T)
    (normalStable : ∀ a∈R,∀ w : AxisNormalPlane,a+normalOffset F w∈R) :
    ∃ rad : ℝ,0<rad ∧ ∀ w∈Metric.ball (0:AxisNormalPlane) rad,∀ a∈K,
       a+normalOffset F w∈T := by
  obtain ⟨u,hu,near⟩ := k.exists_cthickening_subset_open ov kv
  have c : Continuous (normalOffset F) := F.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨rad,hr,bd⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x:=0)) u hu
  refine ⟨rad,hr,?_⟩
  intro w hw a ha
  have h := bd (Metric.mem_ball.mp hw)
  have zero : normalOffset F 0=0 := F.map_zero
  rw [zero,dist_zero_right] at h
  apply vt
  exact ⟨near (Metric.mem_cthickening_of_dist_le _ a u K ha (by simpa [dist_eq_norm] using h.le)),normalStable a (kr ha) w⟩
#print axioms relativeCompactNormalTube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
