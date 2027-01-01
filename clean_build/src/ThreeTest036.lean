import PointDetect036
import SixVanish036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Knot036.Coh

open Knot036.Chart

private theorem detect_real {U : Set Plane} (hu : IsOpen U)
    (a : Plane → ℝ) (ha : ContinuousOn a U)
    (h : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y in U, φ y * a y) = 0) :
    ∀ z ∈ U, a z = 0 := by
  let e : Fibre := EuclideanSpace.single (0 : Fin 12) (1 : ℝ)
  have he : e ≠ 0 := by
    intro hZero
    have hEntry := congrArg (fun v : Fibre => v (0 : Fin 12)) hZero
    simp [e, EuclideanSpace.single_apply] at hEntry
  let g : Plane → Fibre := fun y => a y • e
  have hg : ContinuousOn g U := ha.smul continuousOn_const
  have hTest (f : Plane → Fibre) (hf : TestIn U f) :
      (∫ y in U, inner ℝ (g y) (f y)) = 0 := by
    let φ : Plane → ℝ := fun y => inner ℝ e (f y)
    have hφ : ContDiff ℝ ∞ φ := (innerSL ℝ e).contDiff.comp hf.1
    have hSupp : tsupport φ ⊆ tsupport f := by
      apply closure_minimal _ (isClosed_tsupport f)
      intro y hy
      by_contra hOff
      exact hy (by
        change inner ℝ e (f y) = 0
        rw [image_eq_zero_of_notMem_tsupport hOff, inner_zero_right])
    exact (by
      simpa only [g, φ, real_inner_smul_left, mul_comm] using
        h φ hφ (hf.2.1.of_isClosed_subset (isClosed_tsupport φ) hSupp) (hSupp.trans hf.2.2))
  intro z hz
  have hZero : a z • e = 0 := Knot036.Harmonic.detect_zero hu g hg hTest z hz
  exact (smul_eq_zero.mp hZero).resolve_right he

theorem detect_three (U : Set Plane) (hu : IsOpen U)
    (t : Plane → Plane [⋀^Fin 3]→L[ℝ] ℂ) (ht : ContDiffOn ℝ ∞ t U)
    (hr : ∀ z ∈ U, ∀ w, (t z w).im = 0)
    (h : ∀ k : Fin 4, ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
        (∫ z in U, (-1 : ℝ)^k.val * (φ z * (t z (Fin.removeNth k unit)).re)) = 0) :
    ∀ z ∈ U, t z = 0 := by
  intro z hz
  apply three_vanish
  intro k
  let w := Fin.removeNth k unit
  let J := Complex.reCLM.comp (ContinuousAlternatingMap.apply ℝ Plane ℂ w)
  let a : Plane → ℝ := fun y => (t y w).re
  have ha : ContinuousOn a U := J.continuous.comp_continuousOn ht.continuousOn
  have hzero : a z = 0 := by
    refine detect_real hu a ha ?_ z hz
    intro φ hφ hK hSupp
    have hSigned := h k φ hφ hK hSupp
    rw [integral_const_mul] at hSigned
    change (-1 : ℝ)^k.val * (∫ y in U, φ y * a y) = 0 at hSigned
    exact (mul_eq_zero.mp hSigned).resolve_left (pow_ne_zero _ (by norm_num))
  apply Complex.ext
  · exact hzero
  · exact hr z hz w

#print axioms detect_three

end Knot036.Coh

end
