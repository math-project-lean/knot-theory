import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import ObservationLimit
import ObservationBound
import GaussianPanel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1250000

open Set
open Topology
open Filter
open MeasureTheory
open scoped ContDiff BigOperators

namespace Knot036.Chart

def deform (T : ZeroMatrix) (F : Kernel) : Kernel :=
  fun t y z => T z (F t y z)

private theorem gauged_norm_bound {K : Set Plane} (hK : IsCompact K) (T : ZeroMatrix)
    (ht : ContinuousOn T K) : ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ K, ‖T z‖ ≤ D := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn ht
  exact ⟨max D 0, le_max_right _ _, fun z hz => (hD z hz).trans (le_max_left _ _)⟩

private theorem deform_norm_le {K : Set Plane} {F : Kernel} (h : Confined K F)
    (T : ZeroMatrix) (D : ℝ) (hD : ∀ z ∈ K, ‖T z‖ ≤ D)
    (t : ℝ) (ht : 0 < t) (y z : Plane) :
    ‖deform T F t y z‖ ≤ D * ‖F t y z‖ := by
  by_cases hz : z ∈ K
  · exact ((T z).le_opNorm (F t y z)).trans
      (mul_le_mul_of_nonneg_right (hD z hz) (norm_nonneg _))
  · simp only [deform, h.right t ht y z hz, map_zero, norm_zero, mul_zero, le_refl]

theorem Confined.deform_by {K : Set Plane} {F : Kernel} (h : Confined K F)
    (T : ZeroMatrix) (ht : ContinuousOn T K) : Confined K (deform T F) := by
  refine ⟨h.compact, ?_, ?_, ?_⟩
  · let D₀ : Set (ℝ × Plane × Plane) := Ioi 0 ×ˢ univ
    have hOpen : IsOpen D₀ := isOpen_Ioi.prod isOpen_univ
    obtain ⟨D, _, hD⟩ := gauged_norm_bound h.compact T ht
    intro p hp
    change p ∈ D₀ at hp
    have hF := h.jointly.continuousAt (hOpen.mem_nhds hp)
    apply ContinuousAt.continuousWithinAt
    by_cases hz : p.2.2 ∈ interior K
    · have hP : Continuous (fun q : ℝ × Plane × Plane => q.2.2) :=
        continuous_snd.comp continuous_snd
      have hT : ContinuousAt (fun q : ℝ × Plane × Plane => T q.2.2) p :=
        (ht.continuousAt (mem_interior_iff_mem_nhds.mp hz)).comp (f:=fun q : ℝ × Plane × Plane => q.2.2) hP.continuousAt
      exact hT.clm_apply hF
    · have hZero : F p.1 p.2.1 p.2.2 = 0 := by
        by_contra hn
        have hClosed : IsClosed (F p.1 p.2.1 ⁻¹' ({0} : Set Fibre)) :=
          isClosed_singleton.preimage (h.centre p.1 hp.1 p.2.1)
        have hNearK : K ∈ 𝓝 p.2.2 :=
          Filter.mem_of_superset
            (hClosed.isOpen_compl.mem_nhds
              (show p.2.2 ∈ (F p.1 p.2.1 ⁻¹' ({0} : Set Fibre))ᶜ from hn))
            (fun z hz' => Classical.byContradiction fun hn' => hz' (h.right p.1 hp.1 p.2.1 z hn'))
        exact hz (mem_interior_iff_mem_nhds.mpr hNearK)
      have hMajor : Tendsto (fun q : ℝ × Plane × Plane => D * ‖F q.1 q.2.1 q.2.2‖)
          (𝓝 p) (𝓝 (0 : ℝ)) := by
        simpa only [hZero, norm_zero, mul_zero] using hF.tendsto.norm.const_mul D
      have hBound : ∀ᶠ q : ℝ × Plane × Plane in 𝓝 p,
          ‖deform T F q.1 q.2.1 q.2.2‖ ≤ D * ‖F q.1 q.2.1 q.2.2‖ := by
        filter_upwards [hOpen.mem_nhds hp] with q hq
        exact deform_norm_le h T D hD q.1 hq.1 q.2.1 q.2.2
      change Tendsto (fun q : ℝ × Plane × Plane => deform T F q.1 q.2.1 q.2.2)
        (𝓝 p) (𝓝 (T p.2.2 (F p.1 p.2.1 p.2.2)))
      rw [hZero, map_zero]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall (fun q => norm_nonneg (deform T F q.1 q.2.1 q.2.2)))
          hBound hMajor)
  · intro t ht₀ y hy z
    simp only [deform, h.left t ht₀ y hy z, map_zero]
  · intro t ht₀ y z hz
    simp only [deform, h.right t ht₀ y z hz, map_zero]

theorem TestIn.deform_by {U : Set Plane} {f : Plane → Fibre} (h : TestIn U f)
    (hu : IsOpen U) (T : ZeroMatrix) (ht : ContDiffOn ℝ ∞ T U) :
    TestIn U (fun z => T z (f z)) := by
  have hRun : TestIn U (operate (fun _ _ => 0) T f) :=
    h.forward (fun _ _ => 0) T hu (fun _ => contDiffOn_const) ht
  have he : operate (fun _ _ => 0) T f = fun z => T z (f z) := by
    funext z
    simp [operate]
  rw [he] at hRun
  exact hRun

theorem velocity_deform {U K : Set Plane} {b : Plane → ℝ} {k : Fin 12} {F C L R : Kernel}
    (h : GaussianPanel U K b k F C L R) (T : ZeroMatrix) (ht : ContinuousOn T K)
    (t : ℝ) (ht₀ : 0 < t) (y : Plane) :
    HasDerivAt (fun s => bin (deform T F s y))
      (bin (deform T R t y) - bin (deform T L t y)) t := by
  refine kernel_velocity (h.value.deform_by T ht) (h.remainder.deform_by T ht)
    (h.laplace.deform_by T ht) ?_ t ht₀ y
  intro s hs x z
  have hT : HasFDerivAt (T z) (T z) (F s x z) := (T z).hasFDerivAt
  simpa only [deform, Function.comp_def, map_sub] using
    hT.comp_hasDerivAt s (h.derivative s hs x z)

theorem bound_deform {U K : Set Plane} {b : Plane → ℝ} {k : Fin 12} {F C L R : Kernel}
    (h : GaussianPanel U K b k F C L R) (T : ZeroMatrix) (ht : ContinuousOn T K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y,
      (∫ z, ‖deform T F t y z‖) ≤ M ∧ ∀ z, ‖deform T R t y z‖ ≤ M := by
  obtain ⟨D, hD₀, hD⟩ := gauged_norm_bound h.value.compact T ht
  obtain ⟨P, hP₀, hP⟩ := h.base_bounds
  obtain ⟨Q, _, hQ⟩ := h.residual_bounds
  have hF := h.value.deform_by T ht
  refine ⟨D * max P Q, mul_nonneg hD₀ (hP₀.trans (le_max_left _ _)), ?_⟩
  intro t ht' y
  have hBase := ((hP t ht').2 y).2.1
  have hRest := (hQ t ht' y).2
  have hInt : Integrable (fun z => ‖F t y z‖) (volume : Measure Plane) :=
    ((h.value.centre t ht'.1 y).integrable_of_hasCompactSupport (h.value.compactly t ht'.1 y)).norm
  have hIntT : Integrable (fun z => ‖deform T F t y z‖) (volume : Measure Plane) :=
    ((hF.centre t ht'.1 y).integrable_of_hasCompactSupport (hF.compactly t ht'.1 y)).norm
  constructor
  · calc
      _ ≤ ∫ z, D * ‖F t y z‖ :=
        integral_mono hIntT (hInt.const_mul D) (deform_norm_le h.value T D hD t ht'.1 y)
      _ = D * (∫ z, ‖F t y z‖) := integral_const_mul D _
      _ ≤ D * max P Q := mul_le_mul_of_nonneg_left (hBase.trans (le_max_left _ _)) hD₀
  · intro z
    exact (deform_norm_le h.remainder T D hD t ht'.1 y z).trans
      (mul_le_mul_of_nonneg_left ((hRest z).trans (le_max_right _ _)) hD₀)

#print axioms deform
#print axioms Confined.deform_by
#print axioms TestIn.deform_by
#print axioms velocity_deform
#print axioms bound_deform

end Knot036.Chart

end
