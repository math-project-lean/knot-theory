import Travel036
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
open Set
open Filter
open Function
open MeasureTheory
open Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart


open Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ,Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ,ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)
def walk (e : Dr) (γ : ℝ) (s : ℝ) (p : M) := travel e γ (p,s)

theorem walk_smooth [CompactSpace Y] [T2Space M] (h : collared e γ r) (s : ℝ) :
    ContMDiff (eu) (eu) ∞ (walk e γ s) :=
  (travel_smooth e r h).comp (contMDiff_id.prodMk contMDiff_const)

theorem collar_read (h : collared e γ r) (p : M) (hp : 0 < r p) : ∃ y, e (y,r p) = p := by
  obtain ⟨y,t,ht,he⟩ := h.2.2.2.2.2 p hp
  have ht' : r p = t := by
    rw [← he,h.2.2.2.2.1 y t (lt_of_lt_of_le (neg_lt_zero.mpr h.1) ht),max_eq_right ht]
  exact ⟨y,ht' ▸ he⟩

theorem walk_height (h : collared e γ r) (s : ℝ) (p : M)
    (hp : 0 < r p) (hs : 0 ≤ r p + s) : r (walk e γ s p) = r p + s := by
  obtain ⟨y,hy⟩ := collar_read e r h p hp
  have hw := travel_value e r h y (r p) s hp.le hs
  rw [hy] at hw
  rw [walk,hw,h.2.2.2.2.1 y _ (lt_of_lt_of_le (neg_lt_zero.mpr h.1) hs),max_eq_right hs]

theorem walk_inverse (h : collared e γ r) (s : ℝ) (p : M)
    (hp : 0 < r p) (hs : 0 ≤ r p + s) :
    walk e γ (-s) (walk e γ s p) = p := by
  obtain ⟨y,hy⟩ := collar_read e r h p hp
  have hw := travel_value e r h y (r p) s hp.le hs
  rw [hy] at hw
  unfold walk
  rw [hw,travel_value e r h y _ _ hs (by linarith), add_neg_cancel_right,hy]

theorem walk_zero (h : collared e γ r) (p : M) (hp : 0 < r p) : walk e γ 0 p = p := by
  obtain ⟨y,hy⟩ := collar_read e r h p hp
  have hw := travel_value e r h y (r p) 0 hp.le (by linarith)
  rw [hy,add_zero,hy] at hw
  exact hw

theorem walk_add (h : collared e γ r) (s t : ℝ) (p : M)
    (hp : 0 < r p) (hs : 0 ≤ r p + s) (ht : 0 ≤ r p + s + t) :
    walk e γ t (walk e γ s p) = walk e γ (s+t) p := by
  obtain ⟨y,hy⟩ := collar_read e r h p hp
  have hw := travel_value e r h y (r p) s hp.le hs
  have hw' := travel_value e r h y (r p) (s+t) hp.le (by linarith)
  rw [hy] at hw hw'
  unfold walk
  rw [hw,hw',travel_value e r h y _ _ hs ht,add_assoc]

#print axioms walk
#print axioms walk_smooth
#print axioms collar_read
#print axioms walk_height
#print axioms walk_inverse
#print axioms walk_zero
#print axioms walk_add
end Knot036.Tail
end
