import PhaseCurl036
import PhaseLimit036

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem boundary_integrable {U : Set Axis2} {b a d : Axis2 → ℝ} (hu : IsOpen U)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (ha : ContDiffOn ℝ ∞ a U) (hd : ContDiffOn ℝ ∞ d U) :
    Integrable (movingBoundary b a d) volume := by
  have hA := (sheet_parts hu hb hk hK ha (axialBasis 1)).2.1
  have hD := (sheet_parts hu hb hk hK hd (axialBasis 0)).2.1
  exact hA.sub hD

theorem phase_parts {U : Set Axis2} {b : Axis2 → ℝ} {f : Axis2 → Axis2} (hu : IsOpen U)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} (ht : 0 < t) :
    (∫ x, movingBoundary b (phaseSlot f t (axialBasis 0)) (phaseSlot f t (axialBasis 1)) x) =
      ∫ x, b x * (vortex t (f x) * (fderiv ℝ f x).det) := by
  let a := phaseSlot f t (axialBasis 0)
  let d := phaseSlot f t (axialBasis 1)
  have ha : ContDiffOn ℝ ∞ a U := phaseSlot_smooth hu hf ht (axialBasis 0)
  have hd : ContDiffOn ℝ ∞ d U := phaseSlot_smooth hu hf ht (axialBasis 1)
  calc
    (∫ x, movingBoundary b a d x) = ∫ x, b x * planarCurl a d x :=
      (sheet_stokes hu hb hk hK ha hd (axialBasis 0) (axialBasis 1)).symm
    _ = ∫ x, b x * (vortex t (f x) * (fderiv ℝ f x).det) := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ U
      · exact congrArg (fun r : ℝ => b x * r) (phase_curl hu hf ht x hx)
      · have hbx : b x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hK hx'))
        rw [hbx, zero_mul, zero_mul]

theorem attenuated_boundary_integrable {U : Set Axis2} {b a d : Axis2 → ℝ}
    {f : Axis2 → Axis2} (hu : IsOpen U) (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b)
    (hK : tsupport b ⊆ U) (ha : ContDiffOn ℝ ∞ a U) (hd : ContDiffOn ℝ ∞ d U)
    (hf : ContDiffOn ℝ ∞ f U) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => attenuation t (f x) * movingBoundary b a d x) volume := by
  have hCoord (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => f x i) U :=
    (EuclideanSpace.proj i : Axis2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf
  have hn : ContDiffOn ℝ ∞ (fun x => normTwo (f x)) U :=
    ((hCoord 0).pow 2).add ((hCoord 1).pow 2)
  have hDen : ContDiffOn ℝ ∞ (fun x => t ^ 2 + normTwo (f x)) U :=
    contDiffOn_const.add hn
  have hT : ContDiffOn ℝ ∞ (fun x => attenuation t (f x)) U :=
    hn.div hDen (fun x _ => (normTwo_denom ht (f x)).ne')
  have hI := boundary_integrable hu hb hk hK (hT.mul ha) (hT.mul hd)
  apply hI.congr
  filter_upwards [] with x
  simp only [movingBoundary]
  ring

theorem boundary_off {b : Axis2 → ℝ} (a d : Axis2 → ℝ) {x : Axis2}
    (h : x ∉ tsupport b) : movingBoundary b a d x = 0 := by
  have hD (v : Axis2) : fderiv ℝ b x v = 0 := by
    have hs : tsupport (fun y => fderiv ℝ b y v) ⊆ tsupport b :=
      tsupport_fderiv_apply_subset ℝ v
    have ht : x ∉ tsupport (fun y => fderiv ℝ b y v) := fun hx => h (hs hx)
    by_contra hh
    exact ht (subset_tsupport (fun y => fderiv ℝ b y v) (show x ∈ Function.support (fun y => fderiv ℝ b y v) from hh))
  simp only [movingBoundary, hD, zero_mul, sub_self]

#print axioms boundary_integrable
#print axioms phase_parts
#print axioms attenuated_boundary_integrable
#print axioms boundary_off

end Knot036.Chart
end
