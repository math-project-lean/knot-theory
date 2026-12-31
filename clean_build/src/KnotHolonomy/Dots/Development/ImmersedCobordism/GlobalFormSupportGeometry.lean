import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalFormSiteInverse

/-! # Compact form support strictly inside the actual gluing inner radius -/
noncomputable section
open Set Function Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalFormSupportRadius (d : ImmersedDisk K) (y : ActualDoublePoint d) : ℝ := gluingInnerRadius d y / 2

def globalFormCutoffParameter (d : ImmersedDisk K) (y : ActualDoublePoint d) : ℝ := globalFormSupportRadius d y ^ 2

theorem globalFormSupportRadius_properties (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    0 < globalFormSupportRadius d y ∧ globalFormSupportRadius d y < gluingInnerRadius d y ∧
      globalFormSupportRadius d y < (disjointDoublePointSites d y).radius := by
  have h := gluing_radii_order d y
  unfold globalFormSupportRadius
  constructor
  · linarith [h.1]
  constructor <;> linarith [h.1,h.2.1,h.2.2]

theorem globalFormCutoffParameter_pos (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    0 < globalFormCutoffParameter d y := sq_pos_of_pos (globalFormSupportRadius_properties d y).1

theorem globalFormCutoffParameter_sqrt (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Real.sqrt (globalFormCutoffParameter d y) = globalFormSupportRadius d y :=
  Real.sqrt_sq (globalFormSupportRadius_properties d y).1.le

def globalFormCompactLocalPoint (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : localBlowupClosedBall (globalFormSupportRadius d y)) : globalLocalOpen d y :=
  ⟨x.val, by
    have hx : ‖realBlowdown x.val‖ ≤ globalFormSupportRadius d y := by
      simpa only [localBlowupClosedBall, mem_preimage, Metric.mem_closedBall, dist_zero_right] using x.property
    exact hx.trans_lt (globalFormSupportRadius_properties d y).2.2⟩

def globalFormCompactLocalInclusion (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    localBlowupClosedBall (globalFormSupportRadius d y) → GlobalBlowup d :=
  fun x => globalLocalSiteInclusion d y (globalFormCompactLocalPoint d y x)

theorem globalFormCompactLocalInclusion_continuous (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Continuous (globalFormCompactLocalInclusion d y) :=
  (globalLocalSiteInclusion_isOpenEmbedding d y).continuous.comp (continuous_subtype_val.subtype_mk _)

def globalFormSiteRegion (d : ImmersedDisk K) (y : ActualDoublePoint d) : Set (GlobalBlowup d) :=
  range (globalFormCompactLocalInclusion d y)

theorem globalFormSiteRegion_isCompact (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsCompact (globalFormSiteRegion d y) := by
  let : CompactSpace (localBlowupClosedBall (globalFormSupportRadius d y)) :=
    isCompact_iff_compactSpace.mp (localBlowupClosedBall_isCompact _)
  exact isCompact_range (globalFormCompactLocalInclusion_continuous d y)

theorem globalFormSiteRegion_subset_image (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalFormSiteRegion d y ⊆ globalLocalSiteImage d y := by
  rintro q ⟨x,rfl⟩
  exact globalLocalSiteInclusion_mem_image d y (globalFormCompactLocalPoint d y x)

/-- The support-containing compact region is disjoint from the actual old exterior piece. -/
theorem globalFormSiteRegion_disjoint_exterior (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Disjoint (globalFormSiteRegion d y) (globalExteriorImage d : Set (GlobalBlowup d)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨x,rfl⟩ ⟨a,ha⟩
  have he := (globalExterior_local_eq_iff d a ⟨y,globalFormCompactLocalPoint d y x⟩).mp ha
  have hex : globalLocalMap d ⟨y,globalFormCompactLocalPoint d y x⟩ ∉
      ⋃ j : ActualDoublePoint d, gluingInnerClosed d j := by
    rw [← he]
    exact a.property
  have hlarge := (globalLocalShell_mem_exterior_iff d y (globalFormCompactLocalPoint d y x)).mp hex
  have hsmall : ‖realBlowdown x.val‖ ≤ globalFormSupportRadius d y := by
    simpa only [localBlowupClosedBall, mem_preimage, Metric.mem_closedBall, dist_zero_right] using x.property
  have hr := (globalFormSupportRadius_properties d y).2.1
  change gluingInnerRadius d y < ‖realBlowdown x.val‖ at hlarge
  linarith

theorem globalLocalSiteImages_disjoint (d : ImmersedDisk K) (i j : ActualDoublePoint d) (hij : i ≠ j) :
    Disjoint (globalLocalSiteImage d i : Set (GlobalBlowup d)) (globalLocalSiteImage d j : Set (GlobalBlowup d)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨x,hx⟩ ⟨z,hz⟩
  have he : globalLocalInclusion d ⟨i,x⟩ = globalLocalInclusion d ⟨j,z⟩ := hx.trans hz.symm
  exact hij (congrArg Sigma.fst (globalLocalInclusion_injective d he))

end KnotHolonomy.Dots.Development.ImmersedCobordism
