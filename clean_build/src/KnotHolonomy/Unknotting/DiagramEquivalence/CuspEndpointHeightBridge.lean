import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointPhysical
import KnotHolonomy.Unknotting.DiagramEquivalence.RegularDiagramMovie

/-!
# Actual nearby height choices agree with the central spatial height

A literal linear interpolation of heights keeps the nearby planar projection.
At time zero every interpolation parameter is the same actual embedding.
Compact parameter stability gives a uniform time window of actual embeddings;
the intermediate value theorem then forces equal crossing orders. No assumed
crossing-label constancy or Reidemeister completeness is used.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointHeightBridge
abbrev Space := PlanarLift.Space

/-- The actual nearby plane with linearly interpolated actual/central height. -/
def interpolation (H : ℝ × Circle → Space) (t₀ : ℝ)
    (q : (ℝ × ℝ) × Circle) : Space :=
  PlanarLift.lift
    (fun x => PlanarLift.projection (H (t₀ + q.1.1, x)))
    (fun x => (1 - q.1.2) * H (t₀ + q.1.1, x) 2 + q.1.2 * H (t₀, x) 2) q.2

@[simp] theorem interpolation_projection (H : ℝ × Circle → Space) (t₀ : ℝ)
    (q : (ℝ × ℝ) × Circle) :
    PlanarLift.projection (interpolation H t₀ q) =
      PlanarLift.projection (H (t₀ + q.1.1, q.2)) :=
  PlanarLift.projection_lift _ _ _

@[simp] theorem interpolation_height (H : ℝ × Circle → Space) (t₀ : ℝ)
    (q : (ℝ × ℝ) × Circle) :
    interpolation H t₀ q 2 =
      (1 - q.1.2) * H (t₀ + q.1.1, q.2) 2 + q.1.2 * H (t₀, q.2) 2 := rfl

@[simp] theorem interpolation_zero (H : ℝ × Circle → Space) (t₀ l : ℝ) (x : Circle) :
    interpolation H t₀ ((0, l), x) = H (t₀, x) := by
  ext i
  fin_cases i
  · simp [interpolation, PlanarLift.lift, PlanarLift.projection]
  · simp [interpolation, PlanarLift.lift, PlanarLift.projection]
  · change (1-l) * H (t₀+0, x) 2 + l * H (t₀, x) 2 = H (t₀, x) 2
    simp only [add_zero]
    ring

theorem interpolation_contMDiff (H : ℝ × Circle → Space) (t₀ : ℝ)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (interpolation H t₀) := by
  have ht : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => q.1.1) :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have hl : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => q.1.2) :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  have hnear : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun q : (ℝ × ℝ) × Circle => H (t₀ + q.1.1, q.2)) :=
    hH.comp ((contMDiff_const.add ht).prodMk contMDiff_snd)
  have hcentral : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun q : (ℝ × ℝ) × Circle => H (t₀, q.2)) :=
    hH.comp (contMDiff_const.prodMk contMDiff_snd)
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (contMDiff_pi_space.mp hnear) 0
  · exact (contMDiff_pi_space.mp hnear) 1
  · exact ((contMDiff_const.sub hl).mul ((contMDiff_pi_space.mp hnear) 2)).add
      (hl.mul ((contMDiff_pi_space.mp hcentral) 2))

/-- Uniform actual embeddings for all interpolation parameters in [0,1]. -/
theorem exists_interpolation_embedding_radius (H : ℝ × Circle → Space) (t₀ : ℝ)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hbase : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t₀, x))) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, |t| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
        (fun x => interpolation H t₀ ((t, l), x)) := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞
        (fun x => interpolation H t₀ ((t, l), x)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro l _
    apply eventually_isSmoothEmbedding_circle (interpolation_contMDiff H t₀ hH)
    simpa only [interpolation_zero] using hbase
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r, hr, fun t ht => hball (by simpa using ht)⟩

/-- A continuous nonzero real function has the same positive sign at the two
ends of the unit interval. This is an elementary IVT application. -/
theorem positive_iff_at_endpoints {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ l ∈ Icc (0 : ℝ) 1, f l ≠ 0) : 0 < f 0 ↔ 0 < f 1 := by
  constructor
  · intro h0
    by_contra h1
    obtain ⟨l, hl, hz⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf
      (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨le_of_not_gt h1, le_of_lt h0⟩)
    exact hn l hl hz
  · intro h1
    by_contra h0
    obtain ⟨l, hl, hz⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf
      (show (0 : ℝ) ∈ Icc (f 0) (f 1) from ⟨le_of_not_gt h0, le_of_lt h1⟩)
    exact hn l hl hz

/-- Actual nearby and central heights give exactly the same crossing order
for every actual nearby planar double pair, on one uniform time window. -/
theorem exists_height_order_radius (H : ℝ × Circle → Space) (t₀ : ℝ)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hbase : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t₀, x))) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, |t| < r → ∀ x y : Circle, x ≠ y →
      PlanarLift.projection (H (t₀ + t, x)) = PlanarLift.projection (H (t₀ + t, y)) →
      (H (t₀ + t, x) 2 > H (t₀ + t, y) 2 ↔ H (t₀, x) 2 > H (t₀, y) 2) := by
  obtain ⟨r, hr, he⟩ := exists_interpolation_embedding_radius H t₀ hH hbase
  refine ⟨r, hr, ?_⟩
  intro t ht x y hxy hp
  let f : ℝ → ℝ := fun l => interpolation H t₀ ((t, l), x) 2 -
    interpolation H t₀ ((t, l), y) 2
  have hf : Continuous f := by
    simp only [f, interpolation_height]
    fun_prop
  have hn : ∀ l ∈ Icc (0 : ℝ) 1, f l ≠ 0 := by
    intro l hl hz
    apply hxy
    apply (he t ht l hl).isEmbedding.injective
    apply RegularDiagramMovie.eq_of_projection_eq_height_eq
    · simpa only [interpolation_projection] using hp
    · exact sub_eq_zero.mp hz
  have hi := positive_iff_at_endpoints hf.continuousOn hn
  simpa only [f, interpolation_height, sub_zero, one_mul, zero_mul, add_zero,
    sub_self, zero_add, sub_pos] using hi

/-- The order theorem transports compatibility on any actual Diagram with
these planar double pairs. Smoothness of both actual heights is derived. -/
theorem exists_compatible_height_radius (H : ℝ × Circle → Space) (t₀ : ℝ)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (hbase : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun x => H (t₀, x))) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, |t| < r → ∀ D : Diagram,
      (∀ x y, D.curve x = D.curve y →
        PlanarLift.projection (H (t₀ + t, x)) = PlanarLift.projection (H (t₀ + t, y))) →
      (CompatibleHeight D (fun x => H (t₀ + t, x) 2) ↔
        CompatibleHeight D (fun x => H (t₀, x) 2)) := by
  obtain ⟨r, hr, ho⟩ := exists_height_order_radius H t₀ hH hbase
  refine ⟨r, hr, ?_⟩
  intro t ht D hp
  have hs (u : ℝ) : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun x => H (u, x) 2) :=
    ((contMDiff_pi_space.mp hH) 2).comp (contMDiff_const.prodMk contMDiff_id)
  constructor
  · intro hD
    refine ⟨hs t₀, ?_⟩
    intro c
    exact (ho t ht c.val.1 c.val.2 c.property.1
      (hp _ _ c.property.2)).symm.trans (hD.order c)
  · intro hD
    refine ⟨hs (t₀ + t), ?_⟩
    intro c
    exact (ho t ht c.val.1 c.val.2 c.property.1
      (hp _ _ c.property.2)).trans (hD.order c)

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointHeightBridge