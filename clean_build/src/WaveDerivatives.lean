import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import ParamSmooth
import OperatorSquare
import ChartPulse

noncomputable section

open Set Topology
open scoped ContDiff

namespace Knot036.Chart
open Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

private abbrev readSpace : Plane ≃L[ℝ] Rect :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

private abbrev packFibre : (Fin 12 → ℝ) ≃L[ℝ] Fibre :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 => ℝ)).symm

theorem wave_smooth (p : WavePoly) (t : ℝ) (ht : 0 < t) : ContDiff ℝ ∞ (wave p t) := by
  have hMap : ContDiff ℝ ∞ (fun x : Plane => (Real.sqrt t, readSpace x)) :=
    contDiff_const.prodMk readSpace.toContinuousLinearMap.contDiff
  have hMaps : MapsTo (fun x : Plane => (Real.sqrt t, readSpace x))
      univ (Ioi 0 ×ˢ (univ : Set Rect)) :=
    fun _ _ => ⟨Real.sqrt_pos.2 ht, mem_univ _⟩
  have hPi : ContDiff ℝ ∞ (fun x : Plane => (wave p t x).ofLp) := by
    apply contDiff_pi.mpr
    intro i
    have hcomp := (bundle_joint_smooth 5 (fun m => p m i)).comp hMap.contDiffOn hMaps
    exact contDiffOn_univ.mp hcomp
  have hp := packFibre.toContinuousLinearMap.contDiff.comp hPi
  exact hp

theorem wave_time (p : WavePoly) (t : ℝ) (ht : 0 < t) (x : Plane) :
    DifferentiableAt ℝ (fun s => wave p s x) t := by
  have hMap : ContDiffAt ℝ ∞ (fun s : ℝ => (Real.sqrt s, x.ofLp)) t :=
    (Real.contDiffAt_sqrt (ne_of_gt ht)).prodMk contDiffAt_const
  have hPoint : (Real.sqrt t, x.ofLp) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Rect) :=
    ⟨Real.sqrt_pos.2 ht, mem_univ _⟩
  have hNear := (isOpen_Ioi.prod isOpen_univ).mem_nhds hPoint
  have hPi : ContDiffAt ℝ ∞ (fun s => (wave p s x).ofLp) t := by
    apply contDiffAt_pi.mpr
    intro i
    exact ((bundle_joint_smooth 5 (fun m => p m i)).contDiffAt hNear).comp t hMap
  have hPack : ContDiffAt ℝ ∞ packFibre ((wave p t x).ofLp) :=
    packFibre.toContinuousLinearMap.contDiff.contDiffAt
  exact (hPack.comp t hPi).differentiableAt (by simp)

private theorem deriv_component {F : ℝ → Fibre} {s : ℝ}
    (h : DifferentiableAt ℝ F s) (i : Fin 12) :
    deriv F s i = deriv (fun r => F r i) s := by
  let L : Fibre →L[ℝ] ℝ := EuclideanSpace.proj i
  have hL : HasFDerivAt L L (F s) := L.hasFDerivAt
  exact (hL.comp_hasDerivAt s h.hasDerivAt).deriv.symm

theorem wave_deriv (p : WavePoly) (t : ℝ) (ht : 0 < t) (x : Plane) (i : Fin 12) :
    deriv (fun s => wave p s x) t i =
      deriv (fun s => bundle 5 (fun m => p m i) (Real.sqrt s) x.ofLp) t :=
  deriv_component (wave_time p t ht x) i

private theorem slot_component (F : Plane → Fibre) (x : Plane)
    (hF : DifferentiableAt ℝ F x) (i : Fin 12) (j : Fin 4)
    (f : Rect → ℝ) (hf : ∀ z : Plane, F z i = f z.ofLp) :
    slotD j F x i = «partial» j f x.ofLp := by
  let e : Plane := EuclideanSpace.single j 1
  let γ : ℝ → Plane := fun s => x + s • e
  have hγ : HasDerivAt γ e 0 := by
    simpa only [γ, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x)
  have hzero : γ 0 = x := by simp [γ]
  have hCurve : HasDerivAt (F ∘ γ) (fderiv ℝ F x e) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hzero.symm
  have hLine (s : ℝ) :
      (γ s).ofLp = fun k => x.ofLp k + if k = j then s else 0 := by
    funext k
    change x.ofLp k + s * (EuclideanSpace.single j (1 : ℝ)) k =
      x.ofLp k + if k = j then s else 0
    by_cases h : k = j
    · subst k
      simp [EuclideanSpace.single_apply]
    · simp [EuclideanSpace.single_apply, Pi.single_apply, h, Ne.symm h]
  have hFun : (fun s => (F ∘ γ) s i) =
      (fun s => f (fun k => x.ofLp k + if k = j then s else 0)) :=
    funext (fun s => (hf (γ s)).trans (congrArg f (hLine s)))
  unfold «partial»
  rw [← hFun]
  exact (congrArg (fun v : Fibre => v i) hCurve.deriv).symm.trans
    (deriv_component hCurve.differentiableAt i)

theorem wave_first (p : WavePoly) (t : ℝ) (ht : 0 < t) (x : Plane)
    (i : Fin 12) (j : Fin 4) :
    slotD j (wave p t) x i =
      «partial» j (bundle 5 (fun m => p m i) (Real.sqrt t)) x.ofLp :=
  slot_component (wave p t) x ((wave_smooth p t ht).differentiable (by simp) x) i j
    (bundle 5 (fun m => p m i) (Real.sqrt t)) (fun z => wave_at p t z i)

theorem wave_second (p : WavePoly) (t : ℝ) (ht : 0 < t) (x : Plane)
    (i : Fin 12) (j k : Fin 4) :
    slotD j (slotD k (wave p t)) x i =
      «partial» j («partial» k (bundle 5 (fun m => p m i) (Real.sqrt t))) x.ofLp := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (wave p t)) x :=
    (wave_smooth p t ht).contDiffAt.fderiv_right (by simp)
  have hSlot : DifferentiableAt ℝ (slotD k (wave p t)) x := by
    change DifferentiableAt ℝ
      (fun z => fderiv ℝ (wave p t) z (EuclideanSpace.single k (1 : ℝ))) x
    exact (hD.clm_apply contDiffAt_const).differentiableAt (by simp)
  exact slot_component (slotD k (wave p t)) x hSlot i j
    («partial» k (bundle 5 (fun m => p m i) (Real.sqrt t)))
    (fun z => wave_first p t ht z i k)

#print axioms wave_smooth
#print axioms wave_time
#print axioms wave_deriv
#print axioms wave_first
#print axioms wave_second

end Knot036.Chart
end
