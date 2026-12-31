import KnotHolonomy.Dots.Development.ImmersedCobordism.UniformCollarWidth

/-! # A genuine uniform outer shell collar onto an actual relative-open neighborhood -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The actual relative-open outer collar neighborhood of the literal shell. -/
def outerShellNeighborhood (d : ImmersedDisk K) : Set (PuncturedSpace d) :=
  {y | 1 - uniformCollarWidth d < ‖(y : E4)‖}

theorem outerShellNeighborhood_isOpen (d : ImmersedDisk K) : IsOpen (outerShellNeighborhood d) :=
  isOpen_lt continuous_const continuous_subtype_val.norm

theorem outerSphere_mem_collarNeighborhood (d : ImmersedDisk K) (s : UnitS3) :
    outerSphereMap d s ∈ outerShellNeighborhood d := by
  change 1 - uniformCollarWidth d < ‖(s : E4)‖
  rw [mem_sphere_zero_iff_norm.mp s.property]
  linarith [(uniformCollarWidth_properties d).1]

/-- Uniform compact separation places the whole outer radial band in the shell. -/
theorem outerRadialBand_subset_shell (d : ImmersedDisk K) :
    radialBand (0 : E4) (Ioc (1 - uniformCollarWidth d) 1) ⊆ PuncturedSpace d := by
  intro y hy
  have hn : 1 - uniformCollarWidth d < ‖y‖ ∧ ‖y‖ ≤ 1 := by
    simpa only [radialBand, mem_ofPred_eq, mem_Ioc, dist_zero_right] using hy
  refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hn.2, ?_⟩
  rintro ⟨v, hv, heq⟩
  have hδ := uniformCollarWidth_properties d
  have hv' : v ∈ Metric.closedBall (0 : E4) ((punctureGeometry d).radius + uniformCollarWidth d) :=
    Metric.closedBall_subset_closedBall (by linarith [hδ.1]) (Metric.ball_subset_closedBall hv)
  have hh := hδ.2.2.2.2.2.1 v hv'
  rw [heq] at hh
  exact (not_lt_of_ge hn.1.le) hh

/-- The radial band is exactly the stated relative-open neighborhood, as an
actual homeomorphism between the literal subtypes. -/
def outerBandToShellNeighborhood (d : ImmersedDisk K) :
    radialBand (0 : E4) (Ioc (1 - uniformCollarWidth d) 1) ≃ₜ outerShellNeighborhood d where
  toFun y := ⟨⟨y, outerRadialBand_subset_shell d y.property⟩, by
    have hh := y.property
    change 1 - uniformCollarWidth d < ‖(y : E4)‖
    exact (show 1 - uniformCollarWidth d < ‖(y : E4)‖ ∧ ‖(y : E4)‖ ≤ 1 by
      simpa only [radialBand, mem_ofPred_eq, mem_Ioc, dist_zero_right] using hh).1⟩
  invFun y := ⟨(y.val : E4), by
    change dist (y.val : E4) 0 ∈ Ioc (1 - uniformCollarWidth d) 1
    rw [dist_zero_right]
    exact ⟨y.property, by simpa [Metric.mem_closedBall, dist_zero_right] using y.val.property.1⟩⟩
  left_inv y := rfl
  right_inv y := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A genuine uniform collar homeomorphism onto the actual relative-open outer
neighborhood. Its boundary factor is the actual full standard sphere. -/
def outerShellCollarHomeomorph (d : ImmersedDisk K) :
    (UnitS3 × CollarTime (uniformCollarWidth d)) ≃ₜ outerShellNeighborhood d :=
  (((Homeomorph.refl UnitS3).prodCongr (outerCollarRadius (uniformCollarWidth d))).trans
    (radialBandHomeomorph (0 : E4) (Ioc (1 - uniformCollarWidth d) 1) (by
      intro r hr
      linarith [hr.1, (uniformCollarWidth_properties d).2.1]))).trans
    (outerBandToShellNeighborhood d)

/-- The actual collar as a map into the entire literal shell. -/
def outerShellCollar (d : ImmersedDisk K) (w : UnitS3 × CollarTime (uniformCollarWidth d)) :
    PuncturedSpace d := (outerShellCollarHomeomorph d w).val

@[simp] theorem outerShellCollar_val (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (uniformCollarWidth d)) :
    (outerShellCollar d w : E4) = (1 - (w.2 : ℝ)) • (w.1 : E4) := by
  change (0 : E4) + (1 - (w.2 : ℝ)) • (w.1 : E4) = _
  rw [zero_add]

theorem outerShellCollar_isEmbedding (d : ImmersedDisk K) : Topology.IsEmbedding (outerShellCollar d) :=
  Topology.IsEmbedding.subtypeVal.comp (outerShellCollarHomeomorph d).isEmbedding

theorem range_outerShellCollar (d : ImmersedDisk K) : range (outerShellCollar d) = outerShellNeighborhood d := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact (outerShellCollarHomeomorph d w).property
  · intro hy
    obtain ⟨w, hw⟩ := (outerShellCollarHomeomorph d).surjective ⟨y, hy⟩
    exact ⟨w, congrArg Subtype.val hw⟩

/-- The inverse recovers actual radial time, including boundary time zero. -/
theorem outerShellCollar_inverse_time (d : ImmersedDisk K) (y : outerShellNeighborhood d) :
    (((outerShellCollarHomeomorph d).symm y).2 : ℝ) = 1 - ‖(y.val : E4)‖ := by
  change 1 - dist (y.val : E4) 0 = _
  rw [dist_zero_right]

theorem outerShellCollar_inverse_sphere (d : ImmersedDisk K) (y : outerShellNeighborhood d) :
    (((outerShellCollarHomeomorph d).symm y).1 : E4) = ‖(y.val : E4)‖⁻¹ • (y.val : E4) := by
  change (dist (y.val : E4) 0)⁻¹ • ((y.val : E4) - 0) = _
  rw [dist_zero_right, sub_zero]

end KnotHolonomy.Dots.Development.ImmersedCobordism
