import RealTimeChart036
import CollarHom036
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

def collared (e : Dr) (γ : ℝ) (r : M → ℝ) : Prop :=
  0 < γ ∧ e.source = {q | -γ < q.2} ∧ Continuous r ∧ IsCompact {q | r q ≤ 0} ∧
  (∀ y t, -γ < t → r (e (y,t)) = max 0 t) ∧
  ∀ p, 0 < r p → ∃ y t, 0 ≤ t ∧ e (y,t) = p

variable [CompactSpace Y] [T2Space M] {e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞} {r : M → ℝ}

theorem collared.smooth (h : collared e γ r) : ContMDiff (piH) (eu) ∞ (collarHom e γ) := by
  obtain ⟨hg,hs,hr,_,hm,_⟩ := h
  apply collarHom_smooth e hg hs
  apply collar_closed _ r hr _ (by linarith)
  · apply e.contMDiffOn.continuousOn.mono
    rw [hs]
    intro q hq
    change -3*γ/4 ≤ q.2 at hq
    change -γ < q.2
    linarith
  intro y t ht
  exact hm y t (by linarith)

def bottom (e : Dr) (γ : ℝ) : M → M := fun p => collarHom e γ (p,0)

theorem collared.bottom_smooth (h : collared e γ r) :
    ContMDiff (eu) (eu) ∞ (bottom e γ) :=
  h.smooth.comp (contMDiff_id.prodMk contMDiff_const)

theorem bottom_end (h : collared e γ r) (y : Y) (t : ℝ) (ht : -γ/2 ≤ t) :
    bottom e γ (e (y,t)) = e (y,-γ/4) := by
  have hg := h.1
  have ha : (y,t) ∈ e.source := by
    rw [h.2.1]
    change -γ < t
    linarith
  unfold bottom
  rw [collarHom_value _ _ _ ha,collarTime_zero,collarBase_right hg ht]

theorem collared.bottom_compact (h : collared e γ r) : IsCompact (range (bottom e γ)) := by
  have hg := h.1
  apply collar_compact e r h.2.2.2.1 _ h.2.2.2.2.2 _ _ h.bottom_smooth.continuous
  · intro y t ht
    rw [bottom_end h y t (by linarith),bottom_end h y 0 (by linarith)]
  · apply e.contMDiffOn.continuousOn.mono
    rw [h.2.1]
    intro q hq
    change 0 ≤ q.2 at hq
    change -γ < q.2
    linarith
  · intro y t ht
    exact (h.2.2.2.2.1 y t (by linarith)).trans (max_eq_right ht)

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]
local notation "Core" => PartialDiffeomorph (eu) (eu) N M ∞

def inside_end (e : Dr) (γ : ℝ) (c : Core) : Prop :=
  c.source = univ ∧ (∀ p, p ∉ e.target → p ∈ c.target) ∧
    ∀ y t, -γ < t → t < 0 → e (y,t) ∈ c.target

theorem inside_end.mem {c : Core} (h : inside_end e γ c) (he : collared e γ r) (p : M) :
    bottom e γ p ∈ c.target := by
  by_cases hp : p ∈ e.target
  · unfold bottom
    rw [collarHom_mem e γ p hp,collarTime_zero]
    have hl := e.toPartialEquiv.map_target hp
    rw [he.2.1] at hl
    have ht := collarTime_gt he.1 (show -γ < (e.symm p).2 from hl) 0
    rw [collarTime_zero] at ht
    exact h.2.2 _ _ ht (collarBase_neg he.1 _)
  unfold bottom
  rw [collarHom_out _ _ p hp]
  exact h.2.1 p hp

theorem inside_end.smooth {c : Core} (h : inside_end e γ c) (he : collared e γ r) :
    ContMDiff (eu) (eu) ∞ (c.symm ∘ bottom e γ) :=
  fun q => (c.symm.contMDiffOn.contMDiffAt
    (c.open_target.mem_nhds (h.mem he q))).comp q he.bottom_smooth.contMDiffAt

theorem inside_end.compact {c : Core} (h : inside_end e γ c) (he : collared e γ r) :
    IsCompact (range (c.symm ∘ bottom e γ)) := by
  rw [range_comp]
  exact he.bottom_compact.image_of_continuousOn
    (c.symm.contMDiffOn.continuousOn.mono (range_subset_iff.mpr (h.mem he)))

#print axioms collared
#print axioms collared.smooth
#print axioms bottom
#print axioms collared.bottom_smooth
#print axioms bottom_end
#print axioms collared.bottom_compact
#print axioms inside_end
#print axioms inside_end.mem
#print axioms inside_end.smooth
#print axioms inside_end.compact
end Knot036.Tail
end
