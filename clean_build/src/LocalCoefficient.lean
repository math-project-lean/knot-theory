import DiagonalBundle
import PulseWindow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1250000

open Set
open Filter
open Topology
open scoped BigOperators

namespace Knot036.Chart

private theorem origin_bundle_laurent (p : ℕ → Gaussian.Poly) (s : ℝ) (hs : 0 < s) :
    Gaussian.bundle 5 p s (0 : Rect) =
      (∑ j ∈ Finset.range 5, MvPolynomial.eval (0 : Rect) (p (4 - j)) / s ^ j) +
      s * MvPolynomial.eval (0 : Rect) (p 5) := by
  let P : ℕ → Gaussian.KernelMatrix Unit := fun m _ _ => p m
  have hBundle : Gaussian.diagonalBundle P s = Gaussian.bundle 5 p s (0 : Rect) := by
    simp only [Gaussian.diagonalBundle, Fintype.sum_unique, P]
  have hCoeff (m : ℕ) : Gaussian.diagonalCoeff P m = MvPolynomial.eval (0 : Rect) (p m) := by
    simp only [Gaussian.diagonalCoeff, Fintype.sum_unique, P]
  rw [← hBundle, Gaussian.diagonalBundle_expansion P s hs]
  simp only [hCoeff]

private theorem origin_pulse_read (R : Plane → Frame4) (b η : Plane → ℝ)
    (p : Plane → WavePoly) (hη : η 0 = 1) (s : ℝ) (hs : 0 < s) (y : Plane) (k : Fin 12) :
    pulse R b η p (s ^ 2) y y k =
      (b y * volumeFactor (R y)) * Gaussian.bundle 5 (fun m => p y m k) s (0 : Rect) := by
  have hP : pulse R b η p (s ^ 2) y y =
      (b y * volumeFactor (R y)) • wave (p y) (s ^ 2) 0 := by
    rw [pulse_at R b η p (s ^ 2) (pow_pos hs 2), sub_self, map_zero, hη, one_smul]
  rw [hP, PiLp.smul_apply, smul_eq_mul, wave_at, Real.sqrt_sq hs.le, WithLp.ofLp_zero]

theorem local_coefficient {U V : Set Plane} {R : Plane → Frame4} {b c : Plane → ℝ}
    (d : Window U R b) (e : Window V R c) (p q : Plane → WavePoly) (y : Plane)
    (hb : b y ≠ 0) (hc : c y ≠ 0) (k l : Fin 12)
    (h : Tendsto
      (fun t => b y * pulse R c e.η q t y y k - c y * pulse R b d.η p t y y l)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ m ≤ 4, MvPolynomial.eval (0 : Rect) (q y m k) = MvPolynomial.eval (0 : Rect) (p y m l) := by
  let N := 𝓝[>] (0 : ℝ)
  let B := b y * c y * volumeFactor (R y)
  let f : ℝ → ℝ := fun s => Gaussian.bundle 5 (fun m => q y m k) s (0 : Rect) -
    Gaussian.bundle 5 (fun m => p y m l) s (0 : Rect)
  let a : ℕ → ℝ := fun m => MvPolynomial.eval (0 : Rect) (q y m k) -
    MvPolynomial.eval (0 : Rect) (p y m l)
  let aLaurent : ℕ → ℝ := fun j => a (4 - j)
  have hPos : ∀ᶠ s in N, 0 < s := self_mem_nhdsWithin
  have hNe : ∀ᶠ s in N, s ≠ 0 := hPos.mono (fun _ hs => ne_of_gt hs)
  have hId : Tendsto (fun s : ℝ => s) N (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hSquare : Tendsto (fun s : ℝ => s ^ 2) N N :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using hId.pow 2, hPos.mono (fun _ hs => pow_pos hs 2)⟩
  have hDit : d.η 0 = 1 := d.one (Metric.mem_ball_self d.positive)
  have hEit : e.η 0 = 1 := e.one (Metric.mem_ball_self e.positive)
  have hVolume : 0 < volumeFactor (R y) :=
    inv_pos.mpr (abs_pos.mpr (R y).toLinearEquiv.isUnit_det'.ne_zero)
  have hB : B ≠ 0 := mul_ne_zero (mul_ne_zero hb hc) (ne_of_gt hVolume)
  have hFact (s : ℝ) (hs : 0 < s) :
      b y * pulse R c e.η q (s ^ 2) y y k - c y * pulse R b d.η p (s ^ 2) y y l = B * f s := by
    rw [origin_pulse_read R c e.η q hEit s hs y k, origin_pulse_read R b d.η p hDit s hs y l]
    dsimp only [B, f]
    ring
  have hLimit : Tendsto f N (𝓝 0) := by
    have hScaled := (h.comp hSquare).const_mul (B⁻¹)
    rw [mul_zero] at hScaled
    refine hScaled.congr' ?_
    filter_upwards [hPos] with s hs
    change B⁻¹ * (b y * pulse R c e.η q (s ^ 2) y y k -
      c y * pulse R b d.η p (s ^ 2) y y l) = f s
    rw [hFact s hs, ← mul_assoc, inv_mul_cancel₀ hB, one_mul]
  have hExpansion (s : ℝ) (hs : 0 < s) :
      f s = (∑ j ∈ Finset.range 5, aLaurent j / s ^ j) + s * a 5 := by
    dsimp only [f]
    rw [origin_bundle_laurent (fun m => q y m k) s hs, origin_bundle_laurent (fun m => p y m l) s hs]
    simp only [aLaurent, a, sub_div, Finset.sum_sub_distrib, mul_sub] <;> ring
  have hTail : Tendsto (fun s => s * a 5) N (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using hId.mul_const (a 5)
  have hRes : Tendsto (fun s => f s - ∑ j ∈ Finset.range 5, aLaurent j / s ^ j) N (𝓝 0) := by
    refine hTail.congr' ?_
    filter_upwards [hPos] with s hs
    rw [hExpansion s hs]
    ring
  obtain ⟨hConstant, hPoles⟩ :=
    Knot036.ShortIndex.finite_part (fun s : ℝ => s) hId hNe f hLimit aLaurent 4 hRes
  intro m hm
  have hAm : a m = 0 := by
    by_cases hm₄ : m = 4
    · subst m
      exact hConstant
    · have hj : 4 - m ∈ Icc (1 : ℕ) 4 := ⟨by omega, Nat.sub_le _ _⟩
      have hZero := hPoles (4 - m) hj
      change a (4 - (4 - m)) = 0 at hZero
      simpa only [show 4 - (4 - m) = m by omega] using hZero
  exact sub_eq_zero.mp hAm

#print axioms local_coefficient

end Knot036.Chart

end
