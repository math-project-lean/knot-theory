import WholeColumns
import ColumnDifferentiation

noncomputable section

open Filter MeasureTheory Set

namespace Knot036.ShortIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {α H : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem frame_apply (μ : Measure α) (v : α → H) (hv : MemLp v 2 μ)
    (x : Lp ℝ 2 μ) : whole μ v hv x = ∫ p, x p • v p ∂μ := rfl

theorem frame_derivative (μ : Measure α) (v r l : ℝ → α → H)
    (V R L : ℝ → Lp ℝ 2 μ →L[ℝ] H)
    (hv : ∀ t : ℝ, 0 < t → MemLp (v t) 2 μ)
    (hr : ∀ t : ℝ, 0 < t → MemLp (r t) 2 μ)
    (hl : ∀ t : ℝ, 0 < t → MemLp (l t) 2 μ)
    (hV : ∀ (t : ℝ) (ht : 0 < t), V t = whole μ (v t) (hv t ht))
    (hR : ∀ (t : ℝ) (ht : 0 < t), R t = whole μ (r t) (hr t ht))
    (hL : ∀ (t : ℝ) (ht : 0 < t), L t = whole μ (l t) (hl t ht))
    (hd : ∀ᵐ p ∂μ, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => v s p) (r t p - l t p) t)
    (hb : ∀ t : ℝ, 0 < t → ∃ g : α → ℝ, MemLp g 2 μ ∧
      ∀ᵐ p ∂μ, ∀ s ∈ Ioo (t/2) (2*t), ‖r s p - l s p‖ ≤ g p)
    (t : ℝ) (ht : 0 < t) (x : Lp ℝ 2 μ) :
    HasDerivAt (fun s => V s x) (R t x - L t x) t := by
  let I := Ioo (t/2) (2*t)
  let E : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := LinearIsometry.id
  let w : ℝ → α → H := fun s p => r s p - l s p
  have htI : t ∈ I := ⟨half_lt_self ht, by rw [two_mul]; exact lt_add_of_pos_right t ht⟩
  have hPos : I ⊆ Ioi (0 : ℝ) := fun _ hs => (half_pos ht).trans hs.1
  have hRead (s : ℝ) (hs : s ∈ I) (y : Lp ℝ 2 μ) :
      V s y = ∫ p, (E y) p • v s p ∂μ :=
    (congrArg (fun A : Lp ℝ 2 μ →L[ℝ] H => A y) (hV s (hPos hs))).trans
      (frame_apply μ (v s) (hv s (hPos hs)) y)
  have hDiff : ∀ᵐ p ∂μ, ∀ s ∈ I, HasDerivAt (fun u => v u p) (w s p) s := by
    filter_upwards [hd] with p hp
    exact fun s hs => hp s (hPos hs)
  obtain ⟨g, hg, hBound⟩ := hb t ht
  have hw : MemLp (w t) 2 μ := (hr t ht).sub (hl t ht)
  have hDeriv := columnMap_hasDerivAt E v V htI hPos (fun s hs => hv s (hPos hs))
    hRead w hDiff g hg hBound hw x
  have hRValue : R t x = ∫ p, (E x) p • r t p ∂μ :=
    (congrArg (fun A : Lp ℝ 2 μ →L[ℝ] H => A x) (hR t ht)).trans
      (frame_apply μ (r t) (hr t ht) x)
  have hLValue : L t x = ∫ p, (E x) p • l t p ∂μ :=
    (congrArg (fun A : Lp ℝ 2 μ →L[ℝ] H => A x) (hL t ht)).trans
      (frame_apply μ (l t) (hl t ht) x)
  have hValue : columnMap E (w t) hw x = R t x - L t x := by
    calc
      _ = ∫ p, (E x) p • w t p ∂μ := columnMap_apply E (w t) hw x
      _ = (∫ p, (E x) p • r t p ∂μ) - ∫ p, (E x) p • l t p ∂μ := by
        simpa only [w, smul_sub] using
          integral_sub (columnMap_integrable E (hr t ht) x) (columnMap_integrable E (hl t ht) x)
      _ = R t x - L t x := congrArg₂ (fun a b : H => a - b) hRValue.symm hLValue.symm
  rwa [hValue] at hDeriv

theorem frame_continuous (μ : Measure α) (v : ℝ → α → H)
    (V : ℝ → Lp ℝ 2 μ →L[ℝ] H)
    (hv : ∀ t : ℝ, 0 < t → MemLp (v t) 2 μ)
    (hV : ∀ (t : ℝ) (ht : 0 < t), V t = whole μ (v t) (hv t ht))
    (hc : ∀ᵐ p ∂μ, ∀ t : ℝ, 0 < t → ContinuousAt (fun s => v s p) t)
    (hb : ∀ t : ℝ, 0 < t → ∃ g : α → ℝ, MemLp g 2 μ ∧
      ∀ᵐ p ∂μ, ∀ s ∈ Ioo (t/2) (2*t), ‖v s p‖ ≤ g p)
    (t : ℝ) (ht : 0 < t) (x : Lp ℝ 2 μ) :
    ContinuousAt (fun s => V s x) t := by
  let I := Ioo (t/2) (2*t)
  let E : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := LinearIsometry.id
  have htI : t ∈ I := ⟨half_lt_self ht, by rw [two_mul]; exact lt_add_of_pos_right t ht⟩
  have hPos : I ⊆ Ioi (0 : ℝ) := fun _ hs => (half_pos ht).trans hs.1
  have hRead (s : ℝ) (hs : s ∈ I) (y : Lp ℝ 2 μ) :
      V s y = ∫ p, (E y) p • v s p ∂μ :=
    (congrArg (fun A : Lp ℝ 2 μ →L[ℝ] H => A y) (hV s (hPos hs))).trans
      (frame_apply μ (v s) (hv s (hPos hs)) y)
  have hCont : ∀ᵐ p ∂μ, ContinuousAt (fun s => v s p) t := by
    filter_upwards [hc] with p hp
    exact hp t ht
  obtain ⟨g, hg, hBound⟩ := hb t ht
  exact columnMap_continuousAt E v V htI hPos (fun s hs => hv s (hPos hs))
    hRead hCont g hg hBound x

#print axioms frame_derivative
#print axioms frame_continuous

end Knot036.ShortIndex
end
