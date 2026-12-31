import KnotHolonomy.Dots.Development.ImmersedCobordism.InnerShellCollar

/-! # Genuine source collars onto the two actual annular neighborhoods -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The original complex circle and the actual standard source-plane sphere,
with the literal circlePoint formula and its genuine continuous linear inverse. -/
def sourceSphereHomeomorph : Circle ≃ₜ Metric.sphere (0 : E2) 1 where
  toFun z := ⟨circlePoint z, mem_sphere_zero_iff_norm.mpr (circlePoint_norm z)⟩
  invFun u := ⟨Complex.orthonormalBasisOneI.repr.symm (u : E2), by
    change Complex.orthonormalBasisOneI.repr.symm (u : E2) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.orthonormalBasisOneI.repr.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property⟩
  left_inv z := by apply Subtype.ext; exact Complex.orthonormalBasisOneI.repr.symm_apply_apply (z : ℂ)
  right_inv u := by apply Subtype.ext; exact Complex.orthonormalBasisOneI.repr.apply_symm_apply (u : E2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.continuous
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val

@[simp] theorem sourceSphereHomeomorph_val (z : Circle) : (sourceSphereHomeomorph z : E2) = circlePoint z := rfl

def outerSourceNeighborhood (d : ImmersedDisk K) : Set (PuncturedSource d) :=
  {x | 1 - uniformCollarWidth d < ‖(x : E2)‖}

def innerSourceNeighborhood (d : ImmersedDisk K) : Set (PuncturedSource d) :=
  {x | dist (x : E2) (punctureGeometry d).center < (punctureGeometry d).radius + uniformCollarWidth d}

theorem outerSourceNeighborhood_isOpen (d : ImmersedDisk K) : IsOpen (outerSourceNeighborhood d) :=
  isOpen_lt continuous_const continuous_subtype_val.norm

theorem innerSourceNeighborhood_isOpen (d : ImmersedDisk K) : IsOpen (innerSourceNeighborhood d) :=
  isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const

theorem outerRadialBand_subset_source (d : ImmersedDisk K) :
    radialBand (0 : E2) (Ioc (1 - uniformCollarWidth d) 1) ⊆ PuncturedSource d := by
  intro x hx
  have hn : 1 - uniformCollarWidth d < ‖x‖ ∧ ‖x‖ ≤ 1 := by
    simpa only [radialBand, mem_ofPred_eq, mem_Ioc, dist_zero_right] using hx
  refine ⟨by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using hn.2, ?_⟩
  intro hh
  have hdist : dist x (punctureGeometry d).center < (punctureGeometry d).radius := hh
  have htri : ‖x‖ ≤ dist x (punctureGeometry d).center + ‖(punctureGeometry d).center‖ := by
    simpa only [dist_zero_right] using dist_triangle x (punctureGeometry d).center (0 : E2)
  linarith [(uniformCollarWidth_properties d).2.2.2.1]

theorem innerRadialBand_subset_source (d : ImmersedDisk K) :
    radialBand (punctureGeometry d).center
      (Ico (punctureGeometry d).radius ((punctureGeometry d).radius + uniformCollarWidth d)) ⊆ PuncturedSource d := by
  intro x hx
  have htri : ‖x‖ ≤ dist x (punctureGeometry d).center + ‖(punctureGeometry d).center‖ := by
    simpa only [dist_zero_right] using dist_triangle x (punctureGeometry d).center (0 : E2)
  have hnorm : ‖x‖ < 1 := by
    have hh : dist x (punctureGeometry d).center < (punctureGeometry d).radius + uniformCollarWidth d := hx.2
    linarith [(uniformCollarWidth_properties d).2.2.2.1]
  refine ⟨interiorD2_subset_closedD2 (by simpa [interiorD2, dist_zero_right] using hnorm), ?_⟩
  exact not_lt.mpr hx.1

def outerBandToSourceNeighborhood (d : ImmersedDisk K) :
    radialBand (0 : E2) (Ioc (1 - uniformCollarWidth d) 1) ≃ₜ outerSourceNeighborhood d where
  toFun x := ⟨⟨x, outerRadialBand_subset_source d x.property⟩, by
    change 1 - uniformCollarWidth d < ‖(x : E2)‖
    simpa only [dist_zero_right] using x.property.1⟩
  invFun x := ⟨(x.val : E2), by
    change dist (x.val : E2) 0 ∈ Ioc (1 - uniformCollarWidth d) 1
    rw [dist_zero_right]
    exact ⟨x.property, by simpa [closedD2, Metric.mem_closedBall, dist_zero_right] using x.val.property.1⟩⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def innerBandToSourceNeighborhood (d : ImmersedDisk K) :
    radialBand (punctureGeometry d).center
      (Ico (punctureGeometry d).radius ((punctureGeometry d).radius + uniformCollarWidth d)) ≃ₜ
      innerSourceNeighborhood d where
  toFun x := ⟨⟨x, innerRadialBand_subset_source d x.property⟩, x.property.2⟩
  invFun x := ⟨(x.val : E2), by
    exact ⟨not_lt.mp x.val.property.2, x.property⟩⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A full source-circle collar homeomorphism onto the literal outer neighborhood. -/
def outerSourceCollarHomeomorph (d : ImmersedDisk K) :
    (Circle × CollarTime (uniformCollarWidth d)) ≃ₜ outerSourceNeighborhood d :=
  ((sourceSphereHomeomorph.prodCongr (outerCollarRadius (uniformCollarWidth d))).trans
    (radialBandHomeomorph (0 : E2) (Ioc (1 - uniformCollarWidth d) 1) (by
      intro r hr
      linarith [hr.1, (uniformCollarWidth_properties d).2.1]))).trans (outerBandToSourceNeighborhood d)

/-- A full source-circle collar homeomorphism onto the literal inner neighborhood. -/
def innerSourceCollarHomeomorph (d : ImmersedDisk K) :
    (Circle × CollarTime (uniformCollarWidth d)) ≃ₜ innerSourceNeighborhood d :=
  ((sourceSphereHomeomorph.prodCongr (innerCollarRadius (punctureGeometry d).radius (uniformCollarWidth d))).trans
    (radialBandHomeomorph (punctureGeometry d).center
      (Ico (punctureGeometry d).radius ((punctureGeometry d).radius + uniformCollarWidth d))
      (fun _r hr => (punctureGeometry d).radius_pos.trans_le hr.1))).trans (innerBandToSourceNeighborhood d)

def outerSourceCollar (d : ImmersedDisk K) (w : Circle × CollarTime (uniformCollarWidth d)) :
    PuncturedSource d := (outerSourceCollarHomeomorph d w).val

def innerSourceCollar (d : ImmersedDisk K) (w : Circle × CollarTime (uniformCollarWidth d)) :
    PuncturedSource d := (innerSourceCollarHomeomorph d w).val

@[simp] theorem outerSourceCollar_val (d : ImmersedDisk K) (w : Circle × CollarTime (uniformCollarWidth d)) :
    (outerSourceCollar d w : E2) = (1 - (w.2 : ℝ)) • circlePoint w.1 := by
  change (0 : E2) + (1 - (w.2 : ℝ)) • circlePoint w.1 = _
  rw [zero_add]

@[simp] theorem innerSourceCollar_val (d : ImmersedDisk K) (w : Circle × CollarTime (uniformCollarWidth d)) :
    (innerSourceCollar d w : E2) =
      (punctureGeometry d).center + ((punctureGeometry d).radius + (w.2 : ℝ)) • circlePoint w.1 := rfl

theorem outerSourceCollar_isEmbedding (d : ImmersedDisk K) : Topology.IsEmbedding (outerSourceCollar d) :=
  Topology.IsEmbedding.subtypeVal.comp (outerSourceCollarHomeomorph d).isEmbedding

theorem innerSourceCollar_isEmbedding (d : ImmersedDisk K) : Topology.IsEmbedding (innerSourceCollar d) :=
  Topology.IsEmbedding.subtypeVal.comp (innerSourceCollarHomeomorph d).isEmbedding

theorem range_outerSourceCollar (d : ImmersedDisk K) : range (outerSourceCollar d) = outerSourceNeighborhood d := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact (outerSourceCollarHomeomorph d w).property
  · intro hx
    obtain ⟨w, hw⟩ := (outerSourceCollarHomeomorph d).surjective ⟨x, hx⟩
    exact ⟨w, congrArg Subtype.val hw⟩

theorem range_innerSourceCollar (d : ImmersedDisk K) : range (innerSourceCollar d) = innerSourceNeighborhood d := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact (innerSourceCollarHomeomorph d w).property
  · intro hx
    obtain ⟨w, hw⟩ := (innerSourceCollarHomeomorph d).surjective ⟨x, hx⟩
    exact ⟨w, congrArg Subtype.val hw⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
