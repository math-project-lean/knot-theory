import KnotHolonomy.Dots.Development.ImmersedCobordism.OuterShellCollar

/-! # A genuine inner shell collar through the actual ambient coordinate chart -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The actual relative-open inner collar neighborhood, measured in the proved
ambient inverse coordinates. -/
def innerShellNeighborhood (d : ImmersedDisk K) : Set (PuncturedSpace d) :=
  {y | (y : E4) ∈ (punctureGeometry d).chart.target ∧
    ‖(punctureGeometry d).chart.symm (y : E4)‖ < (punctureGeometry d).radius + uniformCollarWidth d}

theorem innerShellNeighborhood_isOpen (d : ImmersedDisk K) : IsOpen (innerShellNeighborhood d) := by
  have hh := ((punctureGeometry d).chart.isOpen_inter_preimage_symm
    (Metric.isOpen_ball (x := (0 : E4)) (ε := (punctureGeometry d).radius + uniformCollarWidth d))).preimage
      (continuous_subtype_val : Continuous (Subtype.val : PuncturedSpace d → E4))
  convert hh using 1
  ext y
  simp [innerShellNeighborhood, Metric.mem_ball, dist_zero_right]

theorem innerRadialBand_subset_chart (d : ImmersedDisk K) :
    radialBand (0 : E4) (Ico (punctureGeometry d).radius ((punctureGeometry d).radius + uniformCollarWidth d)) ⊆
      (punctureGeometry d).chart.source := by
  intro v hv
  exact (uniformCollarWidth_properties d).2.2.2.2.1 (Metric.mem_closedBall.mpr hv.2.le)

/-- The actual chart carries every point of the retained inner radial band into the shell. -/
theorem innerRadialBand_mapsTo_shell (d : ImmersedDisk K) :
    MapsTo (punctureGeometry d).chart
      (radialBand (0 : E4) (Ico (punctureGeometry d).radius ((punctureGeometry d).radius + uniformCollarWidth d)))
      (PuncturedSpace d) := by
  intro v hv
  have hs := innerRadialBand_subset_chart d hv
  apply (innerBoundaryLevel_cut d ((punctureGeometry d).chart.map_source hs)).mpr
  rw [innerBoundaryLevel, (punctureGeometry d).chart.left_inv hs]
  have hn : (punctureGeometry d).radius ≤ ‖v‖ := by simpa only [dist_zero_right] using hv.1
  nlinarith [(punctureGeometry d).radius_pos]

/-- The existing ambient chart restricts to a genuine homeomorphism from the
entire radial band onto the actual relative-open inner shell neighborhood. -/
def innerBandToShellNeighborhood (d : ImmersedDisk K) :
    radialBand (0 : E4) (Ico (punctureGeometry d).radius ((punctureGeometry d).radius + uniformCollarWidth d)) ≃ₜ
      innerShellNeighborhood d where
  toFun v := ⟨⟨(punctureGeometry d).chart v, innerRadialBand_mapsTo_shell d v.property⟩, by
    have hs := innerRadialBand_subset_chart d v.property
    refine ⟨(punctureGeometry d).chart.map_source hs, ?_⟩
    rw [(punctureGeometry d).chart.left_inv hs]
    simpa only [dist_zero_right] using v.property.2⟩
  invFun y := ⟨(punctureGeometry d).chart.symm (y.val : E4), by
    change dist ((punctureGeometry d).chart.symm (y.val : E4)) 0 ∈
      Ico (punctureGeometry d).radius ((punctureGeometry d).radius + uniformCollarWidth d)
    rw [dist_zero_right]
    refine ⟨?_, y.property.2⟩
    have hh := y.val.property.2
    rw [coordinateBall_mem_iff_inverse (punctureGeometry d).chart (punctureGeometry d).chart_ball y.property.1,
      Metric.mem_ball, dist_zero_right, not_lt] at hh
    exact hh⟩
  left_inv v := by apply Subtype.ext; exact (punctureGeometry d).chart.left_inv (innerRadialBand_subset_chart d v.property)
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact (punctureGeometry d).chart.right_inv y.property.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (punctureGeometry d).smooth.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro y
    have hval : ContinuousAt (fun w : innerShellNeighborhood d => (w.val : E4)) y :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    exact ContinuousAt.comp (f := fun w : innerShellNeighborhood d => (w.val : E4))
      ((punctureGeometry d).chart.continuousAt_symm y.property.1) hval

/-- The full standard sphere times actual half-open collar time is homeomorphic
to the actual inner neighborhood; this is a collar, not a global shell product. -/
def innerShellCollarHomeomorph (d : ImmersedDisk K) :
    (UnitS3 × CollarTime (uniformCollarWidth d)) ≃ₜ innerShellNeighborhood d :=
  (((Homeomorph.refl UnitS3).prodCongr (innerCollarRadius (punctureGeometry d).radius (uniformCollarWidth d))).trans
    (radialBandHomeomorph (0 : E4)
      (Ico (punctureGeometry d).radius ((punctureGeometry d).radius + uniformCollarWidth d))
      (fun _r hr => (punctureGeometry d).radius_pos.trans_le hr.1))).trans
    (innerBandToShellNeighborhood d)

def innerShellCollar (d : ImmersedDisk K) (w : UnitS3 × CollarTime (uniformCollarWidth d)) :
    PuncturedSpace d := (innerShellCollarHomeomorph d w).val

@[simp] theorem innerShellCollar_val (d : ImmersedDisk K)
    (w : UnitS3 × CollarTime (uniformCollarWidth d)) :
    (innerShellCollar d w : E4) =
      (punctureGeometry d).chart (((punctureGeometry d).radius + (w.2 : ℝ)) • (w.1 : E4)) := by
  change (punctureGeometry d).chart (0 + ((punctureGeometry d).radius + (w.2 : ℝ)) • (w.1 : E4)) = _
  rw [zero_add]

theorem innerShellCollar_isEmbedding (d : ImmersedDisk K) : Topology.IsEmbedding (innerShellCollar d) :=
  Topology.IsEmbedding.subtypeVal.comp (innerShellCollarHomeomorph d).isEmbedding

theorem range_innerShellCollar (d : ImmersedDisk K) : range (innerShellCollar d) = innerShellNeighborhood d := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact (innerShellCollarHomeomorph d w).property
  · intro hy
    obtain ⟨w, hw⟩ := (innerShellCollarHomeomorph d).surjective ⟨y, hy⟩
    exact ⟨w, congrArg Subtype.val hw⟩

theorem innerShellCollar_inverse_time (d : ImmersedDisk K) (y : innerShellNeighborhood d) :
    (((innerShellCollarHomeomorph d).symm y).2 : ℝ) =
      ‖(punctureGeometry d).chart.symm (y.val : E4)‖ - (punctureGeometry d).radius := by
  change dist ((punctureGeometry d).chart.symm (y.val : E4)) 0 - (punctureGeometry d).radius = _
  rw [dist_zero_right]

theorem innerShellCollar_inverse_sphere (d : ImmersedDisk K) (y : innerShellNeighborhood d) :
    (((innerShellCollarHomeomorph d).symm y).1 : E4) =
      ‖(punctureGeometry d).chart.symm (y.val : E4)‖⁻¹ • (punctureGeometry d).chart.symm (y.val : E4) := by
  change (dist ((punctureGeometry d).chart.symm (y.val : E4)) 0)⁻¹ •
    ((punctureGeometry d).chart.symm (y.val : E4) - 0) = _
  rw [dist_zero_right, sub_zero]

/-- The two full collar neighborhoods are genuinely disjoint in the actual shell. -/
theorem shell_collar_neighborhoods_disjoint (d : ImmersedDisk K) :
    Disjoint (outerShellNeighborhood d) (innerShellNeighborhood d) := by
  rw [Set.disjoint_left]
  intro y hyout hyin
  have hv : (punctureGeometry d).chart.symm (y : E4) ∈
      Metric.closedBall (0 : E4) ((punctureGeometry d).radius + uniformCollarWidth d) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hyin.2.le
  have hh := (uniformCollarWidth_properties d).2.2.2.2.2.1 _ hv
  rw [(punctureGeometry d).chart.right_inv hyin.1] at hh
  exact (not_lt_of_ge hyout.le) hh

end KnotHolonomy.Dots.Development.ImmersedCobordism
