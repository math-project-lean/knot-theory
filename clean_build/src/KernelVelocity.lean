import Confined
import LpVelocity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 950000

open Filter MeasureTheory Set Topology

namespace Knot036.Chart

theorem kernel_velocity {K : Set Plane} {F R L : Kernel}
    (hf : Confined K F) (hr : Confined K R) (hl : Confined K L)
    (hd : ∀ t, 0 < t → ∀ y z, HasDerivAt (fun s => F s y z) (R t y z - L t y z) t)
    (t : ℝ) (ht : 0 < t) (y : Plane) :
    HasDerivAt (fun s => bin (F s y)) (bin (R t y) - bin (L t y)) t := by
  obtain ⟨Cᵣ, hCᵣ, hR⟩ := hr.bound t ht
  obtain ⟨Cₗ, hCₗ, hL⟩ := hl.bound t ht
  let U : Set ℝ := Ioo (t / 2) (2 * t)
  let G : Plane → ℝ := K.indicator (fun _ => Cᵣ + Cₗ)
  have hG : MemLp G 2 (volume : Measure Plane) :=
    memLp_indicator_const 2 hr.compact.isClosed.measurableSet (Cᵣ + Cₗ)
      (Or.inr hr.compact.measure_lt_top.ne)
  have htU : t ∈ U := ⟨by linarith, by linarith⟩
  have hPos (s : ℝ) (hs : s ∈ U) : 0 < s := (half_pos ht).trans hs.1
  have hTime (s : ℝ) (hs : s ∈ U) : s ∈ Icc (t / 2) (2 * t) := ⟨hs.1.le, hs.2.le⟩
  have hRep : ((bin (R t y) - bin (L t y) : LocalL2) : Plane → Fibre) =ᵐ[volume]
      fun z => R t y z - L t y z := by
    filter_upwards [Lp.coeFn_sub (bin (R t y)) (bin (L t y)), hr.section_rep t ht y,
      hl.section_rep t ht y] with z hsub hzR hzL
    exact hsub.trans (congrArg₂ Sub.sub hzR hzL)
  have hDom : ∀ᵐ z ∂(volume : Measure Plane), ∀ s ∈ U,
      HasDerivAt (fun r => F r y z) (R s y z - L s y z) s ∧ ‖R s y z - L s y z‖ ≤ G z := by
    apply Filter.Eventually.of_forall
    intro z s hs
    refine ⟨hd s (hPos s hs) y z, ?_⟩
    by_cases hz : z ∈ K
    · unfold G
      rw [Set.indicator_of_mem hz]
      exact (norm_sub_le _ _).trans
        (add_le_add (hR s (hTime s hs) y z) (hL s (hTime s hs) y z))
    · unfold G
      rw [Set.indicator_of_notMem hz, hr.right s (hPos s hs) y z hz,
        hl.right s (hPos s hs) y z hz, sub_self, norm_zero]
  exact Knot036.ShortIndex.lp_velocity volume (fun s => bin (F s y))
    (bin (R t y) - bin (L t y)) (fun s z => F s y z) (fun s z => R s y z - L s y z)
    t U isOpen_Ioo htU (convex_Ioo _ _) (fun s hs => hf.section_rep s (hPos s hs) y) hRep G hG hDom

theorem kernel_push_velocity {K : Set Plane} {F R L : Kernel}
    (hf : Confined K F) (hr : Confined K R) (hl : Confined K L)
    (hd : ∀ t, 0 < t → ∀ y z, HasDerivAt (fun s => F s y z) (R t y z - L t y z) t)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (S : LocalL2 →L[ℝ] H)
    (t : ℝ) (ht : 0 < t) (y : Plane) :
    HasDerivAt (fun s => S (bin (F s y))) (S (bin (R t y)) - S (bin (L t y))) t := by
  have hS : HasFDerivAt S S (bin (F t y)) := S.hasFDerivAt
  simpa only [Function.comp_def, map_sub] using
    hS.comp_hasDerivAt t (kernel_velocity hf hr hl hd t ht y)

#print axioms kernel_velocity
#print axioms kernel_push_velocity

end Knot036.Chart
end
