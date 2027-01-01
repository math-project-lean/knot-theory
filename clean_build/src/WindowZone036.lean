import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
import CochainOff036
import OrdinaryExtension036
import TopEval036
import PointMultiplicity036
import ClampedSeed036
import ActualCycle036
import RelativePeriod036
import ExactPole036
import ColourSquares036
import PrimalPolar036
import DualGradient036
import WeakClosedCap036
import InnerCut036
import PrimalGradient036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Knot036.Tail

open Set
open scoped ContDiff Manifold
open Knot036.Chart

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ, Plane)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ, V)
local notation "tr" => 𝓘(ℝ, ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

private theorem collared_interval_image (e : Dr) (r : M → ℝ) (h : collared e γ r)
    (a b : ℝ) (ha : 0 < a) :
    (e : Y × ℝ → M) '' ((univ : Set Y) ×ˢ Icc a b) =
      {p | a ≤ r p ∧ r p ≤ b} := by
  obtain ⟨hγ, _, _, _, hRad, hCover⟩ := h
  ext p
  constructor
  · rintro ⟨⟨y, s⟩, hs, rfl⟩
    have hs' : s ∈ Icc a b := hs.2
    have hspos : 0 < s := ha.trans_le hs'.1
    have hr : r (e (y, s)) = s :=
      (hRad y s (by linarith)).trans (max_eq_right hspos.le)
    change a ≤ r (e (y, s)) ∧ r (e (y, s)) ≤ b
    rw [hr]
    exact hs'
  · intro hp
    have hp' : a ≤ r p ∧ r p ≤ b := hp
    obtain ⟨y, s, hs, hsp⟩ := hCover p (ha.trans_le hp'.1)
    have hr : r (e (y, s)) = s :=
      (hRad y s (by linarith)).trans (max_eq_right hs)
    have heq : r p = s := (congrArg r hsp).symm.trans hr
    refine ⟨(y, s), ⟨mem_univ y, ?_⟩, hsp⟩
    change s ∈ Icc a b
    rw [← heq]
    exact hp'

/-- The core window and the full unit slab are continuous images of
compact collar products. The core inherits preconnectedness. -/
theorem window_zone [CompactSpace Y] [PreconnectedSpace Y]
    (e : Dr) (r : M → ℝ) (h : collared e γ r) :
    IsCompact (window_core r 1) ∧ IsPreconnected (window_core r 1) ∧ IsCompact (slab r 1) := by
  let a := (1 : ℝ) + 1 / 4
  let b := a + 1 / 2
  have ha : 0 < a := by norm_num [a]
  have hcore : (e : Y × ℝ → M) '' ((univ : Set Y) ×ˢ Icc a b) = window_core r 1 :=
    collared_interval_image e r h a b ha
  have hslab : (e : Y × ℝ → M) '' ((univ : Set Y) ×ˢ Icc 1 (1 + 1)) = slab r 1 :=
    collared_interval_image e r h 1 (1 + 1) zero_lt_one
  have hcont (l u : ℝ) (hl : 0 < l) :
      ContinuousOn (e : Y × ℝ → M) ((univ : Set Y) ×ˢ Icc l u) := by
    apply e.contMDiffOn.continuousOn.mono
    rw [h.2.1]
    intro q hq
    have hq' : l ≤ q.2 := hq.2.1
    change -γ < q.2
    linarith [h.1]
  rw [← hcore, ← hslab]
  exact ⟨(isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hcont a b ha),
    (isPreconnected_univ.prod isPreconnected_Icc).image _ (hcont a b ha),
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hcont 1 (1 + 1) zero_lt_one)⟩

/-- A nonempty collar cross-section gives a point at the middle radius. -/
theorem hit_middle [Nonempty Y] (e : Dr) (r : M → ℝ) (h : collared e γ r) :
    ∃ p, r p = 3 / 2 := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  refine ⟨e (y, (3 : ℝ) / 2), ?_⟩
  have hγ := h.1
  exact (h.2.2.2.2.1 y (3 / 2) (by linarith)).trans (max_eq_right (by norm_num))

#print axioms window_zone
#print axioms hit_middle

end Knot036.Tail
