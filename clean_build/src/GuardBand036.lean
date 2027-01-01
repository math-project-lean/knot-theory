import CylinderData036
import WalkIntegral036
import Slider036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000
namespace Knot036.Tail
open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
def guard (r H : M → ℝ) (K : Set M) (q : ℝ) : Prop :=
  0 < q-2 ∧ (∀ p, q-2 ≤ H p → 0 < r p) ∧ ∀ p, q-2 ≤ r p → p ∉ K

theorem guard_exists (H : M → ℝ) (hr : Continuous r) (hh : Continuous H)
    (hk : ∀ t, IsCompact {p | r p ≤ t}) (K : Set M) (hc : IsCompact K) :
    ∃ q, guard r H K q := by
  obtain ⟨a,ha⟩ := ((hk 0).image hh).bddAbove
  obtain ⟨b,hb⟩ := (hc.image hr).bddAbove
  refine ⟨|a|+|b|+3, by linarith [abs_nonneg a,abs_nonneg b], ?_, ?_⟩
  · intro p hp
    by_contra! hn
    have h1 : H p ≤ a := ha (mem_image_of_mem _ hn)
    linarith [le_abs_self a,abs_nonneg b]
  · intro p hp hpk
    have h1 : r p ≤ b := hb (mem_image_of_mem _ hpk)
    linarith [le_abs_self b,abs_nonneg a]

def stripBand (r : M → ℝ) (q : ℝ) := {p | q-2 ≤ r p ∧ r p ≤ q+2}

theorem strip_compact (hr : Continuous r) (hk : ∀ t, IsCompact {p | r p ≤ t}) (q : ℝ) :
    IsCompact (stripBand r q) :=
  (hk (q+2)).of_isClosed_subset ((isClosed_le continuous_const hr).inter
    (isClosed_le hr continuous_const)) (fun _ hx => hx.2)

theorem strip_walk [CompactSpace Y] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] (h : collared e γ r) (s q : ℝ) (hq : 0 < q-2) (hs : 0 ≤ s) :
    walk e γ s '' stripBand r q = stripBand r (q+s) := by
  unfold stripBand
  rw [walk_band e r h _ _ s hq (by linarith),show q-2+s=q+s-2 by ring,show q+2+s=q+s+2 by ring]

theorem curtain_off (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p)
    (K : Set M) (q : ℝ) (hq : guard r H K q) (s : ℝ) (hs : 0 ≤ s)
    (p : M) (hp : p ∉ stripBand r (q+s)) : curtain (H p - (q+s)) = 0 := by
  apply curtain_zero
  by_contra! hn
  have h1 := abs_lt.mp hn
  have he' := he p (hq.2.1 p (by linarith))
  exact hp ⟨by linarith,by linarith⟩
#print axioms guard
#print axioms guard_exists
#print axioms stripBand
#print axioms strip_compact
#print axioms strip_walk
#print axioms curtain_off
end Knot036.Tail
end
