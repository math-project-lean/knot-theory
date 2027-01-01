import SquareBound
import WaveFamily
import WaveCut
import K036PhysicalAlgebra

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open Set Filter Topology
open scoped ContDiff BigOperators Topology

namespace Knot036.Chart.Window

open Gaussian

variable {U : Set Plane} {R : Plane → Frame4} {b : Plane → ℝ} (d : Window U R b)

variable (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (c : ZeroMatrix)
  (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
  (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hc : ContDiffOn ℝ ∞ c U)

include hA hB ha hc in
theorem frozen_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ tsupport b, ∀ x ∈ d.slab, ∀ f : Plane → Fibre,
      ContDiff ℝ ∞ f → ∀ r : ℝ, 0 ≤ r → ‖f x‖ ≤ r → (∀ j, ‖slotD j f x‖ ≤ r) →
      ‖operate (changeA a (R y) y) (changeB c (R y) y) f x‖ ≤ M * r ∧
      ((∀ j k, ‖slotD j (slotD k f) x‖ ≤ r) →
        ‖operate (changeA A (R y) y) (changeB B (R y) y)
          (operate (changeA a (R y) y) (changeB c (R y) y) f) x‖ ≤ M * r) := by
  have hSub : tsupport b ×ˢ d.slab ⊆ d.V ×ˢ d.box :=
    fun _ h => ⟨d.inV h.1, d.slab_box h.2⟩
  exact square_bound (tsupport b) d.support d.box d.slab d.open_box d.compact_slab d.slab_box
    (fun y => changeA A (R y) y) (fun y => changeB B (R y) y)
    (fun y => changeA a (R y) y) (fun y => changeB c (R y) y)
    (fun y hy => d.change_first_at a ha y (d.inV hy))
    (fun y hy => d.change_zero_at c hc y (d.inV hy))
    (fun j => (d.change_first A hA j).continuousOn.mono hSub)
    ((d.change_zero B hB).continuousOn.mono hSub)
    (fun j => (d.change_first a ha j).continuousOn.mono hSub)
    ((d.change_zero c hc).continuousOn.mono hSub)
    (fun j k => (d.change_first_deriv a ha j k).mono hSub)
    (fun j => (d.change_zero_deriv c hc j).mono hSub)

private theorem operate_germ (A : FirstMatrix) (B : ZeroMatrix)
    {f g : Plane → Fibre} {x : Plane} (h : f =ᶠ[𝓝 x] g) :
    operate A B f =ᶠ[𝓝 x] operate A B g := by
  have hD : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  filter_upwards [h, hD] with z hVal hd
  change f z = g z at hVal
  change fderiv ℝ f z = fderiv ℝ g z at hd
  simp only [operate, hVal, hd]

include hA hB ha hc in
theorem cut_residual (p : Plane → WavePoly) (hp : ∀ m i, ParamPoly d.V (fun y => p y m i))
    (he : d.LocalError A B a c p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ tsupport b, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ d.slab,
      ‖d.η x • deriv (fun s => wave (p y) s x) t +
        operate (changeA A (R y) y) (changeB B (R y) y)
          (operate (changeA a (R y) y) (changeB c (R y) y) (cutWave d.η (p y) t)) x‖ ≤
        M * radial t x := by
  obtain ⟨E, hE, hError⟩ := he
  obtain ⟨L, hL, hFrozen⟩ := d.frozen_bound A B a c hA hB ha hc
  have hpK (m : ℕ) (i : Fin 12) : ParamPoly (tsupport b) (fun y => p y m i) :=
    (hp m i).mono d.inV
  obtain ⟨C, hC, hWave⟩ := wave_away (tsupport b) d.support p hpK d.a d.positive
  obtain ⟨D, hD, hCut⟩ := cut_away d.η d.smooth d.cutoff_compact
    (tsupport b) d.support p hpK d.a d.positive
  obtain ⟨Bη, hEta⟩ := d.compact_slab.exists_bound_of_continuousOn
    d.smooth.continuous.continuousOn
  let Cη := max Bη 0
  have hCη : 0 ≤ Cη := le_max_right _ _
  have hEtaBound (x : Plane) (hx : x ∈ d.slab) : ‖d.η x‖ ≤ Cη :=
    (hEta x hx).trans (le_max_left _ _)
  let M := E + Cη * (E + L * C) + L * D
  have hM : 0 ≤ M :=
    add_nonneg (add_nonneg hE (mul_nonneg hCη (add_nonneg hE (mul_nonneg hL hC))))
      (mul_nonneg hL hD)
  have heM : E ≤ M := by
    dsimp only [M]
    linarith only [mul_nonneg hCη (add_nonneg hE (mul_nonneg hL hC)), mul_nonneg hL hD]
  refine ⟨M, hM, ?_⟩
  intro y hy t ht x hx
  let v := wave (p y) t
  let w := cutWave d.η (p y) t
  let T := deriv (fun s => wave (p y) s x) t
  let Q (f : Plane → Fibre) := operate (changeA A (R y) y) (changeB B (R y) y)
    (operate (changeA a (R y) y) (changeB c (R y) y) f)
  have hRad : 0 ≤ radial t x := Real.exp_nonneg _
  have hErr : ‖T + Q v x‖ ≤ E * radial t x := hError y hy t ht x hx
  change ‖d.η x • T + Q w x‖ ≤ M * radial t x
  by_cases hNear : x ∈ Metric.ball (0 : Plane) d.a
  · have hGerm : w =ᶠ[𝓝 x] v := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hNear] with z hz
      change d.η z • v z = v z
      rw [d.one hz, one_smul]
    have hInner := operate_germ (changeA a (R y) y) (changeB c (R y) y) hGerm
    have hSquare : Q w x = Q v x :=
      (operate_germ (changeA A (R y) y) (changeB B (R y) y) hInner).eq_of_nhds
    rw [d.one hNear, one_smul, hSquare]
    exact hErr.trans (mul_le_mul_of_nonneg_right heM hRad)
  · have hNot : ¬ ‖x‖ < d.a := by
      simpa only [Metric.mem_ball, dist_zero_right] using hNear
    have hAway := le_of_not_gt hNot
    obtain ⟨hv0, hv1, hv2⟩ := hWave y hy t ht x hAway
    obtain ⟨hw0, hw1, hw2⟩ := hCut y hy t ht x hAway
    have hV : ‖Q v x‖ ≤ (L * C) * radial t x := by
      have h := (hFrozen y hy x hx v (wave_smooth (p y) t ht.1)
        (C * radial t x) (mul_nonneg hC hRad) hv0 hv1).2 hv2
      simpa only [mul_assoc] using h
    have hW : ‖Q w x‖ ≤ (L * D) * radial t x := by
      have h := (hFrozen y hy x hx w (cutWave_smooth d.η d.smooth (p y) t ht.1)
        (D * radial t x) (mul_nonneg hD hRad) hw0 hw1).2 hw2
      simpa only [mul_assoc] using h
    have hTime : ‖T‖ ≤ (E + L * C) * radial t x := by
      calc
        _ = ‖(T + Q v x) - Q v x‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖T + Q v x‖ + ‖Q v x‖ := norm_sub_le _ _
        _ ≤ E * radial t x + (L * C) * radial t x := add_le_add hErr hV
        _ = _ := by ring
    have hCutTime : ‖d.η x • T‖ ≤ (Cη * (E + L * C)) * radial t x := by
      rw [norm_smul]
      exact (mul_le_mul (hEtaBound x hx) hTime (norm_nonneg _) hCη).trans_eq (by ring)
    calc
      _ ≤ ‖d.η x • T‖ + ‖Q w x‖ := norm_add_le _ _
      _ ≤ (Cη * (E + L * C)) * radial t x + (L * D) * radial t x := add_le_add hCutTime hW
      _ ≤ M * radial t x := by dsimp only [M]; nlinarith only [mul_nonneg hE hRad]

#print axioms frozen_bound
#print axioms cut_residual

end Knot036.Chart.Window
