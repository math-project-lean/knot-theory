import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointHeightBridge
import Mathlib.Topology.Order.ProjIcc

/-!
# Actual exterior height order through a possibly critical projected movie

The actual spatial movie is continuous and injective at every time of the
closed unit interval. For a fixed distinct source pair whose projections
coincide throughout that interval, the actual height gap never vanishes.
The existing generic endpoint sign theorem therefore preserves its order.

No all-time Diagram, projected regularity, or free equivalence is assumed.
Only the actual endpoint Diagrams and their actual compatible heights are
needed to conclude equality of the two ordered over labels. A frozen planar
projection on a selected source set supplies pair persistence from the
actual time-zero diagram curve. Establishing that the final RII/RIII exterior
pairs have both sources in this set remains a separate geometric obligation.
-/

noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorHeightOrder

abbrev Space := PlanarLift.Space

/-- Actual spatial injectivity throughout the critical interval separates
heights of any persistent projected pair, so its endpoint order agrees. -/
theorem height_order_iff_at_endpoints (H : ℝ × Circle → Space) (hH : Continuous H)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (fun z => H (t,z)))
    {x y : Circle} (hxy : x ≠ y)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1,
      PlanarLift.projection (H (t,x)) = PlanarLift.projection (H (t,y))) :
    H (0,x) 2 > H (0,y) 2 ↔ H (1,x) 2 > H (1,y) 2 := by
  let f : ℝ → ℝ := fun t => H (t,x) 2 - H (t,y) 2
  have hx : Continuous (fun t : ℝ => H (t,x) 2) :=
    (continuous_apply 2).comp (hH.comp (continuous_id.prodMk continuous_const))
  have hy : Continuous (fun t : ℝ => H (t,y) 2) :=
    (continuous_apply 2).comp (hH.comp (continuous_id.prodMk continuous_const))
  have hf : Continuous f := hx.sub hy
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hz
    apply hxy
    apply hinj t ht
    exact RegularDiagramMovie.eq_of_projection_eq_height_eq (hp t ht) (sub_eq_zero.mp hz)
  have hs := CuspEndpointHeightBridge.positive_iff_at_endpoints hf.continuousOn hn
  simpa only [f, sub_pos] using hs

/-- Actual compatible endpoint heights convert persistent-pair height order
into equality of actual ordered over labels. No over constancy is an input. -/
theorem over_eq_of_persistent_projected_pair (H : ℝ × Circle → Space) (hH : Continuous H)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (fun z => H (t,z)))
    (D E : Diagram)
    (hD : CompatibleHeight D (fun z => H (0,z) 2))
    (hE : CompatibleHeight E (fun z => H (1,z) 2))
    (c : OrderedDouble D.curve) (d : OrderedDouble E.curve) (hpair : c.val = d.val)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1,
      PlanarLift.projection (H (t,c.val.1)) = PlanarLift.projection (H (t,c.val.2))) :
    D.over c = E.over d := by
  apply Bool.eq_iff_iff.mpr
  have hs := height_order_iff_at_endpoints H hH hinj c.property.1 hp
  have hEnd : H (1,c.val.1) 2 > H (1,c.val.2) 2 ↔ E.over d = true := by
    simpa only [hpair.symm] using hE.order d
  exact (hD.order c).symm.trans (hs.trans hEnd)

/-- Pointwise frozen projection on a chosen source set preserves all actual
exterior endpoint labels whose ordered pair lies in that set. Both endpoint
projection matches are explicit geometric inputs; the time-zero match alone
supplies persistence of the pair from its actual diagram double equality. -/
theorem over_eq_of_frozen_projection_on (H : ℝ × Circle → Space) (hH : Continuous H)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (fun z => H (t,z)))
    (D E : Diagram)
    (hDcurve : ∀ z, D.curve z = PlanarLift.projection (H (0,z)))
    (_hEcurve : ∀ z, E.curve z = PlanarLift.projection (H (1,z)))
    (hD : CompatibleHeight D (fun z => H (0,z) 2))
    (hE : CompatibleHeight E (fun z => H (1,z) 2))
    (C : Set Circle)
    (hfrozen : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ C,
      PlanarLift.projection (H (t,z)) = PlanarLift.projection (H (0,z)))
    (c : OrderedDouble D.curve) (d : OrderedDouble E.curve) (hpair : c.val = d.val)
    (hx : c.val.1 ∈ C) (hy : c.val.2 ∈ C) : D.over c = E.over d := by
  apply over_eq_of_persistent_projected_pair H hH hinj D E hD hE c d hpair
  intro t ht
  calc
    PlanarLift.projection (H (t,c.val.1)) = PlanarLift.projection (H (0,c.val.1)) :=
      hfrozen t ht c.val.1 hx
    _ = D.curve c.val.1 := (hDcurve c.val.1).symm
    _ = D.curve c.val.2 := c.property.2
    _ = PlanarLift.projection (H (0,c.val.2)) := hDcurve c.val.2
    _ = PlanarLift.projection (H (t,c.val.2)) := (hfrozen t ht c.val.2 hy).symm

/-- Unit-interval spatial movies require only their actual continuous family
and actual injective slices. A continuous interval projection supplies the
real-time wrapper, so no extension of the actual spatial diffeotopy is assumed. -/
theorem over_eq_of_frozen_projection_on_unitInterval
    (H : unitInterval × Circle → Space) (hH : Continuous H)
    (hinj : ∀ t : unitInterval, Injective (fun z => H (t,z)))
    (D E : Diagram)
    (hDcurve : ∀ z, D.curve z = PlanarLift.projection (H (0,z)))
    (hEcurve : ∀ z, E.curve z = PlanarLift.projection (H (1,z)))
    (hD : CompatibleHeight D (fun z => H (0,z) 2))
    (hE : CompatibleHeight E (fun z => H (1,z) 2))
    (C : Set Circle)
    (hfrozen : ∀ t : unitInterval, ∀ z ∈ C,
      PlanarLift.projection (H (t,z)) = PlanarLift.projection (H (0,z)))
    (c : OrderedDouble D.curve) (d : OrderedDouble E.curve) (hpair : c.val = d.val)
    (hx : c.val.1 ∈ C) (hy : c.val.2 ∈ C) : D.over c = E.over d := by
  let G : ℝ × Circle → Space := fun p => H (Set.projIcc 0 1 zero_le_one p.1,p.2)
  have hG : Continuous G :=
    hH.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hGzero : ∀ z, G (0,z) = H (0,z) := by intro z; simp [G]
  have hGone : ∀ z, G (1,z) = H (1,z) := by intro z; simp [G]
  apply over_eq_of_frozen_projection_on G hG
    (fun t _ => hinj (Set.projIcc 0 1 zero_le_one t)) D E
    (fun z => by rw [hGzero]; exact hDcurve z)
    (fun z => by rw [hGone]; exact hEcurve z)
    (by simpa only [hGzero] using hD) (by simpa only [hGone] using hE)
    C ?_ c d hpair hx hy
  intro t _ z hz
  change PlanarLift.projection (H (Set.projIcc 0 1 zero_le_one t,z)) =
    PlanarLift.projection (G (0,z))
  rw [hGzero]
  exact hfrozen (Set.projIcc 0 1 zero_le_one t) z hz

end KnotHolonomy.Unknotting.DiagramEquivalence.ExteriorHeightOrder

