import Collared036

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

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
local notation "eu" => 𝓘(ℝ, Plane)

variable [IsManifold eu ∞ M]
local notation "piH" => (eu).prod 𝓘(ℝ, ℝ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ, V)
local notation "tr" => 𝓘(ℝ, ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

private def travelClip (γ x : ℝ) : ℝ :=
  -γ / 4 + Real.smoothTransition ((2 * x + γ) / γ) * (x + γ / 4)

/-- Translate the collar time by a parameter and cut off near the inner edge. -/
def moveTime (γ t s : ℝ) : ℝ :=
  t + Real.smoothTransition ((4 * t + 3 * γ) / γ) * (travelClip γ (t + s) - t)

private theorem travelBlend_mem {S : Set ℝ} (hS : Convex ℝ S) {a b s : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : a + Real.smoothTransition s * (b - a) ∈ S := by
  let w := Real.smoothTransition s
  change a + w * (b - a) ∈ S
  rw [show a + w * (b - a) = (1 - w) * a + w * b by ring]
  exact hS ha hb (sub_nonneg.mpr (Real.smoothTransition.le_one s))
    (Real.smoothTransition.nonneg s) (sub_add_cancel 1 w)

private theorem travelClip_smooth (γ : ℝ) : ContDiff ℝ ∞ (travelClip γ) := by
  have harg : ContDiff ℝ ∞ (fun x : ℝ ↦ (2 * x + γ) / γ) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).div_const γ
  exact contDiff_const.add ((Real.smoothTransition.contDiff.comp harg).mul
    (contDiff_id.add contDiff_const))

private theorem travelClip_nonneg_time {γ x : ℝ} (hg : 0 < γ) (hx : 0 ≤ x) :
    travelClip γ x = x := by
  have harg : 1 ≤ (2 * x + γ) / γ := (le_div_iff₀ hg).2 (by linarith)
  rw [travelClip, Real.smoothTransition.one_of_one_le harg, one_mul] <;> ring

private theorem travelClip_gt {γ : ℝ} (hg : 0 < γ) (x : ℝ) :
    -γ < travelClip γ x := by
  have hbase : -γ < -γ / 4 := by linarith
  by_cases hx : x ≤ -γ / 2
  · have harg : (2 * x + γ) / γ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
    simpa [travelClip, Real.smoothTransition.zero_of_nonpos harg] using hbase
  · have htime : -γ < x := by linarith [lt_of_not_ge hx]
    change -γ / 4 + Real.smoothTransition ((2 * x + γ) / γ) * (x + γ / 4) ∈ Ioi (-γ)
    rw [show x + γ / 4 = x - (-γ / 4) by ring]
    exact travelBlend_mem (convex_Ioi (-γ)) hbase htime

private theorem travelClip_le {γ x A : ℝ} (hg : 0 < γ) (hA : 0 ≤ A) (hx : x ≤ A) :
    travelClip γ x ≤ A := by
  have hbase : -γ / 4 ≤ A := by linarith
  change -γ / 4 + Real.smoothTransition ((2 * x + γ) / γ) * (x + γ / 4) ∈ Iic A
  rw [show x + γ / 4 = x - (-γ / 4) by ring]
  exact travelBlend_mem (convex_Iic A) hbase hx

private theorem moveTime_smooth (γ : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ moveTime γ z.1 z.2) := by
  have harg : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (4 * z.1 + 3 * γ) / γ) :=
    ((contDiff_const.mul contDiff_fst).add contDiff_const).div_const γ
  have hclip : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ travelClip γ (z.1 + z.2)) :=
    (travelClip_smooth γ).comp (contDiff_fst.add contDiff_snd)
  exact contDiff_fst.add ((Real.smoothTransition.contDiff.comp harg).mul (hclip.sub contDiff_fst))

private theorem moveTime_left {γ t : ℝ} (hg : 0 < γ) (ht : t ≤ -3 * γ / 4) (s : ℝ) :
    moveTime γ t s = t := by
  have harg : (4 * t + 3 * γ) / γ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
  simp [moveTime, Real.smoothTransition.zero_of_nonpos harg]

private theorem moveTime_of_nonneg {γ t : ℝ} (hg : 0 < γ) (ht : 0 ≤ t) (s : ℝ) :
    moveTime γ t s = travelClip γ (t + s) := by
  have harg : 1 ≤ (4 * t + 3 * γ) / γ := (le_div_iff₀ hg).2 (by linarith)
  rw [moveTime, Real.smoothTransition.one_of_one_le harg, one_mul] <;> ring

private theorem moveTime_gt {γ t : ℝ} (hg : 0 < γ) (ht : -γ < t) (s : ℝ) :
    -γ < moveTime γ t s := by
  change t + Real.smoothTransition ((4 * t + 3 * γ) / γ) *
    (travelClip γ (t + s) - t) ∈ Ioi (-γ)
  exact travelBlend_mem (convex_Ioi (-γ)) ht (travelClip_gt hg (t + s))

private theorem moveTime_le {γ t s : ℝ} (hg : 0 < γ) (ht : t ≤ max 0 (-s)) :
    moveTime γ t s ≤ max 0 s := by
  have hv : t + s ≤ max 0 s := by
    by_cases hs : 0 ≤ s
    · rw [max_eq_right hs]
      have hm : max 0 (-s) = 0 := max_eq_left (by linarith)
      rw [hm] at ht
      linarith
    · have hs' : s ≤ 0 := (lt_of_not_ge hs).le
      rw [max_eq_left hs']
      have hm : max 0 (-s) = -s := max_eq_right (by linarith)
      rw [hm] at ht
      linarith
  have hmax : 0 ≤ max 0 s := le_max_left 0 s
  have hclip := travelClip_le hg hmax hv
  by_cases hstart : 0 ≤ t
  · rw [moveTime_of_nonneg hg hstart]
    exact hclip
  · have ht' : t ≤ max 0 s := (lt_of_not_ge hstart).le.trans hmax
    change t + Real.smoothTransition ((4 * t + 3 * γ) / γ) *
      (travelClip γ (t + s) - t) ∈ Iic (max 0 s)
    exact travelBlend_mem (convex_Iic (max 0 s)) ht' hclip

def travel (e : Dr) (γ : ℝ) (q : M × ℝ) : M := by
  classical
  exact if q.1 ∈ e.target then
    e ((e.symm q.1).1, moveTime γ (e.symm q.1).2 q.2) else q.1

private theorem travel_mem (e : Dr) (γ : ℝ) (p : M) (hp : p ∈ e.target) (s : ℝ) :
    travel e γ (p, s) = e ((e.symm p).1, moveTime γ (e.symm p).2 s) := by
  simp only [travel, ite_eq_left hp]

private theorem travel_out (e : Dr) (γ : ℝ) (p : M) (hp : p ∉ e.target) (s : ℝ) :
    travel e γ (p, s) = p := by
  simp only [travel, ite_eq_right hp]

private theorem travel_at (e : Dr) (γ : ℝ) (q : Y × ℝ) (hq : q ∈ e.source) (s : ℝ) :
    travel e γ (e q, s) = e (q.1, moveTime γ q.2 s) := by
  rw [travel_mem e γ _ (e.toPartialEquiv.map_source hq),
    show e.symm (e q) = q from e.toPartialEquiv.left_inv hq]

theorem travel_smooth [CompactSpace Y] [T2Space M] (e : Dr) (r : M → ℝ)
    (h : collared e γ r) : ContMDiff (piH) (eu) ∞ (travel e γ) := by
  obtain ⟨hg, hs, hr, _, hm, _⟩ := h
  have hcl : IsClosed (e '' {q | -3 * γ / 4 ≤ q.2}) := by
    apply collar_closed _ r hr _ (by linarith)
    · apply e.contMDiffOn.continuousOn.mono
      rw [hs]
      intro q hq
      change -3 * γ / 4 ≤ q.2 at hq
      change -γ < q.2
      linarith
    intro y t ht
    exact hm y t (by linarith)
  intro z
  have hx : ContMDiffAt (piH) (eu) ∞ (@Prod.fst M ℝ) z := contMDiff_fst.contMDiffAt
  have ht : ContMDiffAt (piH) (tr) ∞ (@Prod.snd M ℝ) z := contMDiff_snd.contMDiffAt
  by_cases hz : z.1 ∈ e.target
  · have ha : ContMDiffAt (piH) (yvP) ∞ (fun w : M × ℝ ↦ e.symm w.1) z :=
      (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hz)).comp z hx
    have hb : ContMDiffAt (piH) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun w : M × ℝ ↦ ((e.symm w.1).2, w.2)) z :=
      (contMDiffAt_prod_module_iff _).mpr ⟨ha.snd, ht⟩
    let F := fun w : M × ℝ ↦ ((e.symm w.1).1, moveTime γ (e.symm w.1).2 w.2)
    have hF : ContMDiffAt (piH) (yvP) ∞ F z :=
      ha.fst.prodMk ((moveTime_smooth γ).contMDiff.contMDiffAt.comp z hb)
    have h0 := e.toPartialEquiv.map_target hz
    rw [hs] at h0
    have hp : F z ∈ e.source := by
      rw [hs]
      exact moveTime_gt hg h0 z.2
    apply ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)).comp z hF).congr_of_eventuallyEq
    filter_upwards [hx.continuousAt (e.open_target.mem_nhds hz)] with w hw
    exact travel_mem e γ w.1 hw w.2
  · have hn : z.1 ∉ e '' {q | -3 * γ / 4 ≤ q.2} := by
      rintro ⟨q, hq, heq⟩
      apply hz
      rw [← heq]
      apply e.toPartialEquiv.map_source
      rw [hs]
      change -3 * γ / 4 ≤ q.2 at hq
      change -γ < q.2
      linarith
    apply hx.congr_of_eventuallyEq
    filter_upwards [hx.continuousAt (hcl.isOpen_compl.mem_nhds hn)] with w hw
    by_cases hw' : w.1 ∈ e.target
    · have he := e.toPartialEquiv.right_inv hw'
      have hlo : (e.symm w.1).2 ≤ -3 * γ / 4 := by
        by_contra! hu
        exact hw ⟨_, hu.le, he⟩
      rw [show travel e γ w = _ from travel_mem e γ w.1 hw' w.2, moveTime_left hg hlo]
      exact he
    exact travel_out e γ w.1 hw' w.2

theorem travel_value (e : Dr) (r : M → ℝ) (h : collared e γ r)
    (y : Y) (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ t + s) :
    travel e γ (e (y, t), s) = e (y, t + s) := by
  have hg := h.1
  have hq : (y, t) ∈ e.source := by
    rw [h.2.1]
    change -γ < t
    linarith
  rw [travel_at e γ (y, t) hq s]
  change e (y, moveTime γ t s) = e (y, t + s)
  rw [moveTime_of_nonneg hg ht, travelClip_nonneg_time hg hs]

theorem travel_low (e : Dr) (r : M → ℝ) (h : collared e γ r)
    (p : M) (s : ℝ) (hp : r p ≤ max 0 (-s)) :
    r (travel e γ (p, s)) ≤ max 0 s := by
  obtain ⟨hg, hs, _, _, hm, hend⟩ := h
  by_cases hpTarget : p ∈ e.target
  · let q := e.symm p
    have hq : -γ < q.2 := by
      have hqs := e.toPartialEquiv.map_target hpTarget
      rwa [hs] at hqs
    have he : e q = p := e.toPartialEquiv.right_inv hpTarget
    have hrq : r p = max 0 q.2 := by
      rw [← he]
      exact hm q.1 q.2 hq
    have ht : q.2 ≤ max 0 (-s) := (le_max_right 0 q.2).trans (hrq ▸ hp)
    rw [travel_mem e γ p hpTarget s]
    change r (e (q.1, moveTime γ q.2 s)) ≤ max 0 s
    rw [hm q.1 (moveTime γ q.2 s) (moveTime_gt hg hq s)]
    exact max_le (le_max_left 0 s) (moveTime_le hg ht)
  · have hrp : r p ≤ 0 := by
      by_contra! hpos
      obtain ⟨y, t, ht, hyt⟩ := hend p hpos
      apply hpTarget
      rw [← hyt]
      apply e.toPartialEquiv.map_source
      rw [hs]
      change -γ < t
      linarith
    rw [travel_out e γ p hpTarget s]
    exact hrp.trans (le_max_left 0 s)

#print axioms moveTime
#print axioms travel
#print axioms travel_smooth
#print axioms travel_value
#print axioms travel_low

end Knot036.Tail
end
