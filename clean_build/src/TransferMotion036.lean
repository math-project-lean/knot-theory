import PairMotion036
import PhaseGauge036
import PhaseParts036

noncomputable section

open Set Filter MeasureTheory Topology

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem motion_transfer (U V O O' : Set Axis2) (b c a d e f u v : Axis2 → ℝ)
    (P : Axis2 → Axis2) (hO : IsOpen O) (hO' : IsOpen O') (hU : O ⊆ U)
    (hV : O' ⊆ V) (hb : tsupport b ⊆ U) (hc : tsupport c ⊆ V)
    (h1 : ∀ x ∈ U, u x ≠ 0 → x ∈ O) (h2 : ∀ y ∈ V, v y ≠ 0 → y ∈ O')
    (hv : ∀ y, 0 ≤ v y) (hdv : ∀ y ∈ V, DifferentiableAt ℝ v y)
    (hP : Set.BijOn P O O') (hdP : ∀ x ∈ O, DifferentiableAt ℝ P x)
    (hw : ∀ x ∈ O, b x = v (P x) ∧ u x = c (P x))
    (hg : ∀ x ∈ O, ∃ r : ℝ, r * (fderiv ℝ P x).det = |(fderiv ℝ P x).det| ∧
      ∀ z, pairRead a d x z = r * pairRead e f (P x) (fderiv ℝ P x z)) :
    (∫ x, u x * movingBoundary b a d x) = ∫ y, c y * movingBoundary v e f y := by
  let F : Axis2 → ℝ := fun x => u x * movingBoundary b a d x
  let G : Axis2 → ℝ := fun y => c y * movingBoundary v e f y
  have hF (x : Axis2) (hx : x ∉ O) : F x = 0 := by
    by_cases hxU : x ∈ U
    · have huz : u x = 0 := by
        by_contra hn
        exact hx (h1 x hxU hn)
      simp only [F, huz, zero_mul]
    · have hxb : x ∉ tsupport b := fun h => hxU (hb h)
      simp only [F, boundary_off a d hxb, mul_zero]
  have hG (y : Axis2) (hy : y ∉ O') : G y = 0 := by
    by_cases hyV : y ∈ V
    · have hvz : v y = 0 := by
        by_contra hn
        exact hy (h2 y hyV hn)
      have hMin : IsLocalMin v y :=
        Filter.Eventually.of_forall (fun q => by rw [hvz]; exact hv q)
      have hD : fderiv ℝ v y = 0 := hMin.fderiv_eq_zero
      simp [G, movingBoundary, hD]
    · have hyc : y ∉ tsupport c := fun h => hyV (hc h)
      have hcz : c y = 0 := image_eq_zero_of_notMem_tsupport hyc
      simp only [G, hcz, zero_mul]
  have hDeriv (x : Axis2) (hx : x ∈ O) (z : Axis2) :
      fderiv ℝ b x z = fderiv ℝ v (P x) (fderiv ℝ P x z) := by
    have hEq : b =ᶠ[𝓝 x] (v ∘ P) := (hO.eventually_mem hx).mono (fun q hq => (hw q hq).1)
    have hdV : DifferentiableAt ℝ v (P x) := hdv (P x) (hV (hP.mapsTo hx))
    rw [hEq.fderiv_eq (𝕜 := ℝ), fderiv_comp x hdV (hdP x hx)]
    rfl
  have hJac (x : Axis2) (hx : x ∈ O) :
      F x = |(fderiv ℝ P x).det| • G (P x) := by
    obtain ⟨r, hr, hRead⟩ := hg x hx
    have hMotion := motion_change a d e f b v x (P x) (fderiv ℝ P x) r hr
      (hDeriv x hx) hRead
    simp only [F, G, hMotion, (hw x hx).2, smul_eq_mul]
    ring
  have hWithin (x : Axis2) (hx : x ∈ O) :
      HasFDerivWithinAt P (fderiv ℝ P x) O x :=
    (hdP x hx).hasFDerivAt.hasFDerivWithinAt
  calc
    (∫ x, F x) = ∫ x in O, F x := (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
    _ = ∫ x in O, |(fderiv ℝ P x).det| • G (P x) :=
      setIntegral_congr_fun hO.measurableSet hJac
    _ = ∫ y in P '' O, G y :=
      (integral_image_eq_integral_abs_det_fderiv_smul volume hO.measurableSet hWithin hP.injOn G).symm
    _ = ∫ y in O', G y := by rw [hP.image_eq]
    _ = ∫ y, G y := setIntegral_eq_integral_of_forall_compl_eq_zero hG

#print axioms motion_transfer

end Knot036.Chart
end
