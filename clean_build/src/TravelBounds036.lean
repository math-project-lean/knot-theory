import TriangleCurve036
import RayBounds036

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 250
set_option Elab.async false

open Set
open scoped ContDiff

namespace Knot036.Chart

private theorem left_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E →L[ℝ] E) {H : Plane → E} {W : Set Plane}
    (hh : ContDiffOn ℝ ∞ H W) : ContDiffOn ℝ ∞ (fun x => L (H x)) W :=
  L.contDiff.comp_contDiffOn hh

theorem travel_bounds (H : ZeroMatrix) (C : FibreConn) (K W : Set Plane)
    (hK : IsCompact K) (hw : IsOpen W) (hkw : K ⊆ W)
    (hh : ContDiffOn ℝ ∞ H W) (hc : ContDiffOn ℝ ∞ C W) (A : ℝ) (ha : 0 < A) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 < B ∧
      ∀ (y n m : Plane) (h : ℝ), 0 < h → h * ‖n‖ < δ → ray036 y n h ∈ K →
        ‖m - n‖ ≤ A * ‖n‖ →
        y ∈ W ∧ (triangleLaw H C y n m →
          let z := ray036 y n h
          let s := m - n
          let g := lineTrace H C s
          |deckTrace H z - deckTrace H y - h * g y| ≤ B * (1 + ‖n‖) ^ 2 * h ^ 2 ∧
          |g z - g y| ≤ B * (1 + ‖n‖) ^ 2 * h ∧
          |g y| ≤ B * (1 + ‖n‖) ^ 2) := by
  let left := ContinuousLinearMap.compL ℝ Fibre Fibre Fibre
  let form : Plane → Plane →L[ℝ] ℝ := fun x => flatTr.comp ((left (H x)).comp (C x))
  have hLeft : ContDiffOn ℝ ∞ (fun x => left (H x)) W := left_cont (E := FlatOp) left hh
  have hProduct : ContDiffOn ℝ ∞ (fun x => (left (H x)).comp (C x)) W :=
    hLeft.clm_comp hc
  have hTrace : ContDiffOn ℝ ∞ (fun _ : Plane => flatTr) W := contDiffOn_const
  have hForm : ContDiffOn ℝ ∞ form W := hTrace.clm_comp hProduct
  obtain ⟨δf, hδf, Bf, hBf, bf⟩ :=
    ray_taylor_bound (deckTrace H) K W hK hw hkw (deckTrace_smooth hh)
  obtain ⟨δg, hδg, Bg, hBg, bg⟩ := ray_form_bound form K W hK hw hkw hForm
  let B : ℝ := Bf + Bg * A
  have hB : 0 < B := add_pos hBf (mul_pos hBg ha)
  have hfLe : Bf ≤ B := le_add_of_nonneg_right (mul_nonneg hBg.le ha.le)
  have hgLe : Bg * A ≤ B := le_add_of_nonneg_left hBf.le
  refine ⟨min δf δg, lt_min hδf hδg, B, hB, ?_⟩
  intro y n m h ht hSmall hEnd hGap
  obtain ⟨hy, hFirst, _⟩ := bf y n h ht (hSmall.trans_le (min_le_left δf δg)) hEnd
  obtain ⟨hSecond, hThird⟩ :=
    (bg y n h ht (hSmall.trans_le (min_le_right δf δg)) hEnd).2 (m - n)
  refine ⟨hy, ?_⟩
  intro hTri
  dsimp only
  have hRead : fderiv ℝ (deckTrace H) y n = lineTrace H C (m - n) y :=
    (triangle_curve C H y n m (hc.contDiffAt (hw.mem_nhds hy))
      (hh.contDiffAt (hw.mem_nhds hy)) hTri).1
  rw [hRead] at hFirst
  have hn : 0 ≤ ‖n‖ := norm_nonneg n
  have hnSq : ‖n‖ ^ 2 ≤ (1 + ‖n‖) ^ 2 := by nlinarith only [hn]
  have hnLe : ‖n‖ ≤ (1 + ‖n‖) ^ 2 := by nlinarith only [hn, sq_nonneg ‖n‖]
  refine ⟨?_, ?_, ?_⟩
  · exact hFirst.trans (mul_le_mul_of_nonneg_right (mul_le_mul hfLe hnSq (sq_nonneg _) hB.le)
      (sq_nonneg _))
  · calc
      _ ≤ Bg * ‖n‖ * ‖m - n‖ * h := hSecond
      _ ≤ Bg * ‖n‖ * (A * ‖n‖) * h :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hGap (mul_nonneg hBg.le hn)) ht.le
      _ = (Bg * A) * ‖n‖ ^ 2 * h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hgLe hnSq (sq_nonneg _) hB.le) ht.le
  · calc
      _ ≤ Bg * ‖m - n‖ := hThird
      _ ≤ Bg * (A * ‖n‖) := mul_le_mul_of_nonneg_left hGap hBg.le
      _ = (Bg * A) * ‖n‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul hgLe hnLe hn hB.le

#print axioms travel_bounds

end Knot036.Chart
