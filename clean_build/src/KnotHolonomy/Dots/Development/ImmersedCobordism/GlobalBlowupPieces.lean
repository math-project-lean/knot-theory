import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalNormalIntersection
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Bases

/-! # Actual open exterior and local pieces for finite blow-up gluing

The exterior explicitly excludes every original double-point center. All local
radii are physical E4 radii and all maps use the proved signed normalization.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def gluingInnerRadius (d : ImmersedDisk K) (y : ActualDoublePoint d) : ℝ :=
  (disjointDoublePointSites d y).radius / 3

def gluingMiddleRadius (d : ImmersedDisk K) (y : ActualDoublePoint d) : ℝ :=
  2 * (disjointDoublePointSites d y).radius / 3

theorem gluing_radii_order (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    0 < gluingInnerRadius d y ∧ gluingInnerRadius d y < gluingMiddleRadius d y ∧
      gluingMiddleRadius d y < (disjointDoublePointSites d y).radius := by
  have h := (disjointDoublePointSites d y).radius_pos
  dsimp [gluingInnerRadius, gluingMiddleRadius]
  constructor
  · linarith
  constructor <;> linarith

def gluingInnerClosed (d : ImmersedDisk K) (y : ActualDoublePoint d) : Set E4 :=
  (disjointDoublePointSites d y).chart '' Metric.closedBall (0 : E4) (gluingInnerRadius d y)

theorem gluingInnerClosed_isCompact (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsCompact (gluingInnerClosed d y) :=
  (isCompact_closedBall (0 : E4) _).image (disjointDoublePointSites d y).smooth.continuous

theorem gluingInnerClosed_subset_outer (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    gluingInnerClosed d y ⊆ (disjointDoublePointSites d y).ambientClosed := by
  exact image_mono (Metric.closedBall_subset_closedBall ((gluing_radii_order d y).2.1.trans (gluing_radii_order d y).2.2).le)

theorem center_mem_gluingInnerClosed (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    y.val ∈ gluingInnerClosed d y :=
  ⟨0, Metric.mem_closedBall_self (gluing_radii_order d y).1.le, (disjointDoublePointSites d y).chart_zero⟩

/-- The actual old shell, with all closed inner site images removed. -/
def globalExteriorOpen (d : ImmersedDisk K) : TopologicalSpace.Opens (PuncturedSpace d) :=
  ⟨{q | (q : E4) ∉ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y},
    ((isCompact_iUnion (fun y => gluingInnerClosed_isCompact d y)).isClosed.isOpen_compl).preimage continuous_subtype_val⟩

/-- Explicit center exclusion: an exceptional fiber can never be identified with an exterior point. -/
theorem globalExterior_ne_center (d : ImmersedDisk K) (q : globalExteriorOpen d) (y : ActualDoublePoint d) :
    (q.val : E4) ≠ y.val := by
  intro h
  apply q.property
  rw [h]
  exact mem_iUnion.mpr ⟨y, center_mem_gluingInnerClosed d y⟩

def globalLocalOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) : TopologicalSpace.Opens LocalBlowup :=
  ⟨{x | ‖realBlowdown x‖ < (disjointDoublePointSites d y).radius},
    isOpen_lt realBlowdown_smooth.continuous.norm continuous_const⟩

abbrev GlobalLocalPieces (d : ImmersedDisk K) := (y : ActualDoublePoint d) × globalLocalOpen d y
abbrev GlobalBlowupPieces (d : ImmersedDisk K) := (globalExteriorOpen d) ⊕ GlobalLocalPieces d

/-- Actual local maps before taking a quotient. -/
def globalLocalMap (d : ImmersedDisk K) (x : GlobalLocalPieces d) : E4 :=
  normalizedSiteBlowdown (disjointDoublePointSites d x.1) x.2.val

theorem globalLocalMap_continuous (d : ImmersedDisk K) : Continuous (globalLocalMap d) := by
  apply continuous_sigma
  intro y
  exact (normalizedSiteBlowdown_smooth (disjointDoublePointSites d y)).continuous.comp continuous_subtype_val

theorem globalLocal_mem_closedCut (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    x.val ∈ localBlowupClosedBall (disjointDoublePointSites d y).radius := by
  change realBlowdown x.val ∈ Metric.closedBall (0 : E4) _
  simpa [Metric.mem_closedBall, dist_zero_right] using x.property.le

theorem globalLocalMap_mem_outer (d : ImmersedDisk K) (x : GlobalLocalPieces d) :
    globalLocalMap d x ∈ (disjointDoublePointSites d x.1).ambientClosed := by
  have hx := globalLocal_mem_closedCut d x.1 x.2
  have h : normalizedSiteChart (disjointDoublePointSites d x.1) (realBlowdown x.2.val) ∈
      normalizedSiteChart (disjointDoublePointSites d x.1) ''
        Metric.closedBall (0 : E4) (disjointDoublePointSites d x.1).radius := ⟨_, hx, rfl⟩
  rw [normalizedSiteChart_image_closedBall] at h
  exact h

theorem globalLocalMap_mem_shell_interior (d : ImmersedDisk K) (x : GlobalLocalPieces d) :
    globalLocalMap d x ∈ interior (PuncturedSpace d) :=
  (disjointDoublePointSites d x.1).ambientClosed_subset_interior (globalLocalMap_mem_outer d x)

theorem globalLocal_real_mem_chart (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    realBlowdown x.val ∈ (normalizedSiteChart (disjointDoublePointSites d y)).source :=
  normalizedSiteChart_closedBall_source _ (globalLocal_mem_closedCut d y x)

/-- Equality of local blowdown images forces equality of the original site indices. -/
theorem globalLocalMap_index_eq (d : ImmersedDisk K) (x z : GlobalLocalPieces d)
    (h : globalLocalMap d x = globalLocalMap d z) : x.1 = z.1 := by
  by_contra hn
  exact Set.disjoint_left.mp (disjointDoublePointSites_pairwise d hn) (globalLocalMap_mem_outer d x)
    (h ▸ globalLocalMap_mem_outer d z)

/-- The center exclusion is used before invoking the nonexceptional blowdown inverse. -/
theorem globalLocal_nonexceptional_over_exterior (d : ImmersedDisk K) (q : globalExteriorOpen d)
    (x : GlobalLocalPieces d) (h : (q.val : E4) = globalLocalMap d x) : realBlowdown x.2.val ≠ 0 := by
  intro hz
  apply globalExterior_ne_center d q x.1
  rw [h]
  change normalizedSiteChart (disjointDoublePointSites d x.1) (realBlowdown x.2.val) = _
  rw [hz, normalizedSiteChart_zero]

/-- Distinct exceptional points remain distinct: injectivity is only asserted over the exterior. -/
theorem globalLocalMap_injective_over_exterior (d : ImmersedDisk K) (q : globalExteriorOpen d)
    (x z : GlobalLocalPieces d) (hx : (q.val : E4) = globalLocalMap d x)
    (hz : (q.val : E4) = globalLocalMap d z) : x = z := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, z⟩ := z
  have hij : i = j := globalLocalMap_index_eq d ⟨i, x⟩ ⟨j, z⟩ (hx.symm.trans hz)
  subst j
  have he : realBlowdown x.val = realBlowdown z.val :=
    (normalizedSiteChart (disjointDoublePointSites d i)).injOn
      (globalLocal_real_mem_chart d i x) (globalLocal_real_mem_chart d i z) (hx.symm.trans hz)
  have hx0 := globalLocal_nonexceptional_over_exterior d q ⟨i, x⟩ hx
  have hz0 := globalLocal_nonexceptional_over_exterior d q ⟨i, z⟩ hz
  have heq : x.val = z.val := by
    rw [← realBlowdownInverse_blowdown x.val hx0, ← realBlowdownInverse_blowdown z.val hz0, he]
  exact congrArg (Sigma.mk i) (Subtype.ext heq)

end KnotHolonomy.Dots.Development.ImmersedCobordism
