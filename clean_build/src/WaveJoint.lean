import WaveDerivatives

noncomputable section

open Set
open Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart
open Gaussian

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option debug.skipKernelTC false
set_option Elab.async false

private abbrev Args := ℝ × Plane × Plane
local notation "WaveDomain" U:arg => (Ioi (0 : ℝ) ×ˢ (U ×ˢ (univ : Set Plane)))
local notation "ScaleDomain" U:arg => (Ioi (0 : ℝ) ×ˢ (U ×ˢ (univ : Set Rect)))

private abbrev readPlane : Plane ≃L[ℝ] Rect :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

private abbrev assembleFibre : (Fin 12 → ℝ) ≃L[ℝ] Fibre :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 12 => ℝ)).symm

private theorem continuous_components {A : Type*} [TopologicalSpace A] {S : Set A}
    {F : A → Fibre} (h : ∀ i, ContinuousOn (fun a => F a i) S) : ContinuousOn F S := by
  have hLift : ContinuousOn (fun a => (F a).ofLp) S := continuousOn_pi.mpr h
  exact assembleFibre.continuous.comp_continuousOn hLift

private theorem smooth_components {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A → Fibre} (h : ∀ i, ContDiff ℝ ∞ (fun a => F a i)) : ContDiff ℝ ∞ F := by
  have hLift : ContDiff ℝ ∞ (fun a => (F a).ofLp) := contDiff_pi.mpr h
  exact assembleFibre.toContinuousLinearMap.contDiff.comp hLift

private def scaleCoordinates (q : Args) : ℝ × Plane × Rect :=
  (Real.sqrt q.1, q.2.1, q.2.2.ofLp)

private theorem scale_coordinates_continuous : Continuous scaleCoordinates :=
  (Real.continuous_sqrt.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (readPlane.continuous.comp (continuous_snd.comp continuous_snd)))

private theorem scale_coordinates_maps (U : Set Plane) :
    MapsTo scaleCoordinates (WaveDomain U) (ScaleDomain U) :=
  fun _ hq => ⟨Real.sqrt_pos.2 hq.1, hq.2.1, mem_univ _⟩

theorem wave_joint (U : Set Plane) (p : Plane → WavePoly)
    (hp : ∀ m i, ParamPoly U (fun y => p y m i)) :
    ContinuousOn (fun q : ℝ × Plane × Plane => wave (p q.2.1) q.1 q.2.2)
      (WaveDomain U) := by
  apply continuous_components
  intro i
  have h := (param_bundle_continuous U 5 (fun y m => p y m i) (fun m => hp m i)).comp
    scale_coordinates_continuous.continuousOn (scale_coordinates_maps U)
  exact h

theorem wave_first_joint (U : Set Plane) (p : Plane → WavePoly)
    (hp : ∀ m i, ParamPoly U (fun y => p y m i)) (j : Fin 4) :
    ContinuousOn (fun q : ℝ × Plane × Plane => slotD j (wave (p q.2.1) q.1) q.2.2)
      (WaveDomain U) := by
  apply continuous_components
  intro i
  have h := (param_bundle_partial_continuous U 5 (fun y m => p y m i) (fun m => hp m i) j).comp
    scale_coordinates_continuous.continuousOn (scale_coordinates_maps U)
  exact h.congr (fun q hq => wave_first (p q.2.1) q.1 hq.1 q.2.2 i j)

theorem wave_second_joint (U : Set Plane) (p : Plane → WavePoly)
    (hp : ∀ m i, ParamPoly U (fun y => p y m i)) (j k : Fin 4) :
    ContinuousOn (fun q : ℝ × Plane × Plane => slotD j (slotD k (wave (p q.2.1) q.1)) q.2.2)
      (WaveDomain U) := by
  apply continuous_components
  intro i
  have h := (param_bundle_second_continuous U 5 (fun y m => p y m i)
    (fun m => hp m i) j k).comp
      scale_coordinates_continuous.continuousOn (scale_coordinates_maps U)
  exact h.congr (fun q hq => wave_second (p q.2.1) q.1 hq.1 q.2.2 i j k)

private def radialPoly (m : ℕ) (p : Poly) : Poly :=
  ((m : ℝ) - 4) • p - ∑ j : Fin 4, MvPolynomial.X j * grad j p

private theorem packet_sub_read (r s : Poly) (z : Rect) :
    packet (r - s) z = packet r z - packet s z := by
  simp only [packet, map_sub, mul_sub]

private theorem radial_packet (m : ℕ) (p : Poly) (z : Rect) :
    packet (radialPoly m p) z =
      ((m : ℝ) - 4) * packet p z - ∑ j, z j * packet (grad j p) z := by
  simp only [radialPoly, packet_sub_read, packet_smul, packet_sum, packet_mul, MvPolynomial.eval_X]

private theorem radial_param {U : Set Plane} {p : Plane → Poly} (hp : ParamPoly U p) (m : ℕ) :
    ParamPoly U (fun y => radialPoly m (p y)) := by
  unfold radialPoly
  apply (hp.constant_smul ((m : ℝ) - 4)).sub
  refine ParamPoly.sum Finset.univ _ (fun j _ => ?_)
  exact (ParamPoly.const (U := U) (MvPolynomial.X j)).mul (hp.gradient j)

private theorem bundle_radial_deriv (p : ℕ → Poly) (h : ℝ) (x : Rect) (hh : 0 < h) :
    HasDerivAt (fun s => bundle 5 p s x)
      (bundle 5 (fun m => radialPoly m (p m)) h x / h) h := by
  unfold bundle
  rw [Finset.sum_div]
  refine HasDerivAt.fun_sum (fun m _ => ?_)
  convert scaled_hasDerivAt m (p m) h x hh using 1
  all_goals first | rfl | (simp only [scaled, radial_packet, div_eq_mul_inv]; ring)

private theorem velocity_component (p : WavePoly) (t : ℝ) (ht : 0 < t) (x : Plane) (i : Fin 12) :
    deriv (fun s => wave p s x) t i =
      (bundle 5 (fun m => radialPoly m (p m i)) (Real.sqrt t) x.ofLp / Real.sqrt t) *
        (1 / (2 * Real.sqrt t)) := by
  rw [wave_deriv p t ht x i]
  exact ((bundle_radial_deriv (fun m => p m i) (Real.sqrt t) x.ofLp (Real.sqrt_pos.2 ht)).comp
    t (Real.hasDerivAt_sqrt (ne_of_gt ht))).deriv

theorem wave_velocity_joint (U : Set Plane) (p : Plane → WavePoly)
    (hp : ∀ m i, ParamPoly U (fun y => p y m i)) :
    ContinuousOn (fun q : ℝ × Plane × Plane => deriv (fun s => wave (p q.2.1) s q.2.2) q.1)
      (WaveDomain U) := by
  apply continuous_components
  intro i
  have hRoot : ContinuousOn (fun q : Args => Real.sqrt q.1) (WaveDomain U) :=
    (Real.continuous_sqrt.comp continuous_fst).continuousOn
  have hNZ (q : Args) (hq : q ∈ WaveDomain U) : Real.sqrt q.1 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hq.1)
  have hFactor : ContinuousOn (fun q : Args => 1 / (2 * Real.sqrt q.1)) (WaveDomain U) :=
    continuousOn_const.div (continuousOn_const.mul hRoot)
      (fun q hq => mul_ne_zero (by norm_num) (hNZ q hq))
  have ht0 :=
    (param_bundle_continuous U 5 (fun y m => radialPoly m (p y m i))
      (fun m => radial_param (hp m i) m)).comp
        scale_coordinates_continuous.continuousOn (scale_coordinates_maps U)
  have hBundle : ContinuousOn (fun q : Args =>
      bundle 5 (fun m => radialPoly m (p q.2.1 m i)) (Real.sqrt q.1) q.2.2.ofLp) (WaveDomain U) := ht0
  apply ((hBundle.div hRoot hNZ).mul hFactor).congr
  exact
    (fun q hq => velocity_component (p q.2.1) q.1 hq.1 q.2.2 i)

theorem wave_velocity_smooth (p : WavePoly) (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x => deriv (fun s => wave p s x) t) := by
  apply smooth_components
  intro i
  let r (m : ℕ) := radialPoly m (p m i)
  have hMap : ContDiff ℝ ∞ (fun x : Plane => (Real.sqrt t, readPlane x)) :=
    contDiff_const.prodMk readPlane.toContinuousLinearMap.contDiff
  have hMaps : MapsTo (fun x : Plane => (Real.sqrt t, readPlane x))
      univ (Ioi 0 ×ˢ (univ : Set Rect)) :=
    fun _ _ => ⟨Real.sqrt_pos.2 ht, mem_univ _⟩
  have h0 := (bundle_joint_smooth 5 r).comp hMap.contDiffOn hMaps
  have hh := contDiffOn_univ.mp h0
  have hBundle : ContDiff ℝ ∞ (fun x : Plane => bundle 5 r (Real.sqrt t) x.ofLp) := hh
  have he : (fun x => deriv (fun s => wave p s x) t i) =
      (fun x => (bundle 5 r (Real.sqrt t) x.ofLp / Real.sqrt t) * (1 / (2 * Real.sqrt t))) :=
    funext (fun x => velocity_component p t ht x i)
  rw [he]
  exact (hBundle.div_const (Real.sqrt t)).mul contDiff_const

#print axioms wave_joint
#print axioms wave_first_joint
#print axioms wave_second_joint
#print axioms wave_velocity_joint
#print axioms wave_velocity_smooth

end Knot036.Chart
end
