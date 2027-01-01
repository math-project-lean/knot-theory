import Phase036

noncomputable section

open Set
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem phaseSlot_smooth {U : Set Axis2} (hU : IsOpen U) {f : Axis2 → Axis2}
    (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} (ht : 0 < t) (v : Axis2) :
    ContDiffOn ℝ ∞ (phaseSlot f t v) U := by
  have hd : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U := by
    intro x hx
    have h : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).fderiv_right (by simp)
    exact (h.clm_apply contDiffAt_const).contDiffWithinAt
  have hF (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => f x i) U :=
    (EuclideanSpace.proj i : Axis2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf
  have hD (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v i) U :=
    (EuclideanSpace.proj i : Axis2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hd
  have hN : ContDiffOn ℝ ∞ (fun x => acw (f x) (fderiv ℝ f x v)) U :=
    ((hF 0).mul (hD 1)).sub ((hF 1).mul (hD 0))
  have hDen : ContDiffOn ℝ ∞ (fun x => t ^ 2 + normTwo (f x)) U :=
    contDiffOn_const.add (((hF 0).pow 2).add ((hF 1).pow 2))
  exact hN.div hDen (fun x _ => (normTwo_denom ht (f x)).ne')

private theorem phaseCoord_hasFDerivAt {f : Axis2 → Axis2} {x : Axis2}
    (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    HasFDerivAt (fun y => f y i)
      ((EuclideanSpace.proj i : Axis2 →L[ℝ] ℝ).comp (fderiv ℝ f x)) x := by
  let L : Axis2 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hL : HasFDerivAt (L : Axis2 → ℝ) L (f x) := L.hasFDerivAt
  exact hL.comp x hf.hasFDerivAt

private theorem acw_fderiv {f g : Axis2 → Axis2} {x : Axis2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (w : Axis2) :
    fderiv ℝ (fun y => acw (f y) (g y)) x w =
      acw (fderiv ℝ f x w) (g x) + acw (f x) (fderiv ℝ g x w) := by
  have h := ((phaseCoord_hasFDerivAt hf 0).mul (phaseCoord_hasFDerivAt hg 1)).sub
    ((phaseCoord_hasFDerivAt hf 1).mul (phaseCoord_hasFDerivAt hg 0))
  unfold acw
  refine (congrArg (fun D : Axis2 →L[ℝ] ℝ => D w) h.fderiv).trans ?_
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  change f x 0 * fderiv ℝ g x w 1 + g x 1 * fderiv ℝ f x w 0 -
    (f x 1 * fderiv ℝ g x w 0 + g x 0 * fderiv ℝ f x w 1) = _
  ring

private theorem phaseDen_fderiv {f : Axis2 → Axis2} {x : Axis2}
    (hf : DifferentiableAt ℝ f x) (t : ℝ) (w : Axis2) :
    fderiv ℝ (fun y => t ^ 2 + normTwo (f y)) x w =
      2 * (f x 0 * fderiv ℝ f x w 0 + f x 1 * fderiv ℝ f x w 1) := by
  have h₀ := phaseCoord_hasFDerivAt hf 0
  have h₁ := phaseCoord_hasFDerivAt hf 1
  have h := (hasFDerivAt_const_add_iff (t ^ 2)).2 ((h₀.mul h₀).add (h₁.mul h₁))
  have he : (fun y => t ^ 2 + normTwo (f y)) =
      fun y => t ^ 2 + (f y 0 * f y 0 + f y 1 * f y 1) := by
    funext y
    simp only [normTwo, pow_two]
  rw [he]
  refine (congrArg (fun D : Axis2 →L[ℝ] ℝ => D w) h.fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  change (f x 0 * fderiv ℝ f x w 0 + f x 0 * fderiv ℝ f x w 0) +
    (f x 1 * fderiv ℝ f x w 1 + f x 1 * fderiv ℝ f x w 1) = _
  ring

private theorem quotient_fderiv {f g : Axis2 → ℝ} {x : Axis2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hn : g x ≠ 0)
    (w : Axis2) :
    fderiv ℝ (fun y => f y / g y) x w =
      (fderiv ℝ f x w * g x - f x * fderiv ℝ g x w) / (g x) ^ 2 := by
  have hInv := (hasDerivAt_inv hn).comp_hasFDerivAt x hg.hasFDerivAt
  have h := hf.hasFDerivAt.mul hInv
  have he : (fun y => f y / g y) = f * ((fun z : ℝ => z⁻¹) ∘ g) :=
    funext (fun y => div_eq_mul_inv (f y) (g y))
  rw [he]
  refine (congrArg (fun D : Axis2 →L[ℝ] ℝ => D w) h.fderiv).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp [hn] <;> ring

private theorem phaseSlot_fderiv (f : Axis2 → Axis2) (x : Axis2)
    (hf : ContDiffAt ℝ ∞ f x) (t : ℝ) (ht : 0 < t) (v w : Axis2) :
    fderiv ℝ (phaseSlot f t v) x w =
      ((acw (fderiv ℝ f x w) (fderiv ℝ f x v) +
        acw (f x) (fderiv ℝ (fderiv ℝ f) x w v)) * (t ^ 2 + normTwo (f x)) -
        acw (f x) (fderiv ℝ f x v) *
          (2 * (f x 0 * fderiv ℝ f x w 0 + f x 1 * fderiv ℝ f x w 1))) /
        (t ^ 2 + normTwo (f x)) ^ 2 := by
  let g : Axis2 → Axis2 := fun y => fderiv ℝ f y v
  have hD : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ g x := h₂.clm_apply (differentiableAt_const v)
  have hG' : fderiv ℝ g x w = fderiv ℝ (fderiv ℝ f) x w v := by
    unfold g
    rw [fderiv_clm_apply h₂ (differentiableAt_const v)]
    simp
  have hF (i : Fin 2) : DifferentiableAt ℝ (fun y => f y i) x :=
    (phaseCoord_hasFDerivAt hD i).differentiableAt
  have hV (i : Fin 2) : DifferentiableAt ℝ (fun y => g y i) x :=
    (phaseCoord_hasFDerivAt hG i).differentiableAt
  have hN : DifferentiableAt ℝ (fun y => acw (f y) (g y)) x :=
    ((hF 0).mul (hV 1)).sub ((hF 1).mul (hV 0))
  have hDen : DifferentiableAt ℝ (fun y => t ^ 2 + normTwo (f y)) x :=
    (differentiableAt_const (t ^ 2)).add (((hF 0).pow 2).add ((hF 1).pow 2))
  change fderiv ℝ (fun y => acw (f y) (g y) / (t ^ 2 + normTwo (f y))) x w = _
  rw [quotient_fderiv hN hDen (normTwo_denom ht (f x)).ne' w,
    acw_fderiv hD hG w, hG', phaseDen_fderiv hD]

private theorem phase_algebra (t : ℝ) (ht : 0 < t) (u a b c : Axis2) :
    ((acw a b + acw u c) * (t ^ 2 + normTwo u) -
        acw u b * (2 * (u 0 * a 0 + u 1 * a 1))) / (t ^ 2 + normTwo u) ^ 2 -
      ((acw b a + acw u c) * (t ^ 2 + normTwo u) -
        acw u a * (2 * (u 0 * b 0 + u 1 * b 1))) / (t ^ 2 + normTwo u) ^ 2 =
      vortex t u * acw a b := by
  have hn := (normTwo_denom ht u).ne'
  change t ^ 2 + (u 0 ^ 2 + u 1 ^ 2) ≠ 0 at hn
  simp only [vortex, acw, normTwo]
  field_simp [hn] <;> ring

theorem phase_curl {U : Set Axis2} (hU : IsOpen U) {f : Axis2 → Axis2}
    (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} (ht : 0 < t) (x : Axis2) (hx : x ∈ U) :
    planarCurl (phaseSlot f t (axialBasis 0)) (phaseSlot f t (axialBasis 1)) x =
      vortex t (f x) * (fderiv ℝ f x).det := by
  have h : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hSym : fderiv ℝ (fderiv ℝ f) x (axialBasis 1) (axialBasis 0) =
      fderiv ℝ (fderiv ℝ f) x (axialBasis 0) (axialBasis 1) :=
    h.isSymmSndFDerivAt (by simp) (axialBasis 1) (axialBasis 0)
  unfold planarCurl
  rw [phaseSlot_fderiv f x h t ht, phaseSlot_fderiv f x h t ht,
    hSym, ← acw_det (fderiv ℝ f x)]
  exact phase_algebra t ht (f x) (fderiv ℝ f x (axialBasis 0))
    (fderiv ℝ f x (axialBasis 1)) (fderiv ℝ (fderiv ℝ f) x (axialBasis 0) (axialBasis 1))

#print axioms phaseSlot_smooth
#print axioms phase_curl

end Knot036.Chart
end
