import PhaseParts036

noncomputable section

open Set Filter MeasureTheory Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem summed_motion {ι : Type*} [Fintype ι] (U : ι → Set Axis2)
    (b a d : ι → Axis2 → ℝ) (w : ι → ι → Axis2 → ℝ) (hU : ∀ i, IsOpen (U i))
    (hK : ∀ i, tsupport (b i) ⊆ U i) (hw : ∀ i j, DifferentiableOn ℝ (w i j) (U i))
    (hs : ∀ i, ∀ x ∈ U i, ∑ j, w i j x = 1)
    (hl : ∀ i j, Integrable (fun x => w i j x * movingBoundary (b i) (a i) (d i) x) volume)
    (hr : ∀ i j, Integrable (fun x => b i x * movingBoundary (w i j) (a i) (d i) x) volume)
    (he : ∀ i j, (∫ x, w i j x * movingBoundary (b i) (a i) (d i) x) =
      ∫ y, b j y * movingBoundary (w j i) (a j) (d j) y) :
    (∑ i, ∫ x, movingBoundary (b i) (a i) (d i) x) = 0 := by
  have hder (i : ι) (x : Axis2) (hx : x ∈ U i) (v : Axis2) :
      (∑ j, fderiv ℝ (w i j) x v) = 0 := by
    have hG : (fun y => ∑ j, w i j y) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      ((hU i).eventually_mem hx).mono (fun y hy => hs i y hy)
    have hD (j : ι) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (w i j) x :=
      (hw i j).differentiableAt ((hU i).mem_nhds hx)
    calc
      _ = fderiv ℝ (fun y => ∑ j, w i j y) x v := by
        rw [fderiv_fun_sum hD, ContinuousLinearMap.sum_apply]
      _ = 0 := by rw [hG.fderiv_eq (𝕜 := ℝ)]; simp
  have hleft (i : ι) (x : Axis2) :
      movingBoundary (b i) (a i) (d i) x =
        ∑ j, w i j x * movingBoundary (b i) (a i) (d i) x := by
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ U i
    · rw [hs i x hx, one_mul]
    · rw [boundary_off (a i) (d i) (fun h => hx (hK i h)), mul_zero]
  have hright (i : ι) (x : Axis2) :
      (∑ j, b i x * movingBoundary (w i j) (a i) (d i) x) = 0 := by
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ U i
    · simp only [movingBoundary, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hder i x hx, zero_mul, sub_self, mul_zero]
    · have hbx : b i x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hy => hx (hK i hy))
      rw [hbx, zero_mul]
  have hL (i : ι) :
      (∫ x, movingBoundary (b i) (a i) (d i) x) =
        ∑ j, ∫ x, w i j x * movingBoundary (b i) (a i) (d i) x := by
    calc
      _ = ∫ x, ∑ j, w i j x * movingBoundary (b i) (a i) (d i) x := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hleft i x
      _ = _ := integral_finsetSum Finset.univ (fun j _ => hl i j)
  have hR (i : ι) :
      (∑ j, ∫ x, b i x * movingBoundary (w i j) (a i) (d i) x) = 0 := by
    calc
      _ = ∫ x, ∑ j, b i x * movingBoundary (w i j) (a i) (d i) x :=
        (integral_finsetSum Finset.univ (fun j _ => hr i j)).symm
      _ = ∫ _ : Axis2, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact hright i x
      _ = 0 := by simp
  calc
    _ = ∑ i, ∑ j, ∫ x, w i j x * movingBoundary (b i) (a i) (d i) x :=
      Finset.sum_congr rfl (fun i _ => hL i)
    _ = ∑ i, ∑ j, ∫ y, b j y * movingBoundary (w j i) (a j) (d j) y :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => he i j))
    _ = ∑ j, ∑ i, ∫ y, b j y * movingBoundary (w j i) (a j) (d j) y :=
      Finset.sum_comm
    _ = 0 := by simp only [hR, Finset.sum_const_zero]

private theorem motion_supported_integrable {U K : Set Axis2} {F : Axis2 → ℝ}
    (hu : IsOpen U) (hKU : K ⊆ U) (hK : IsCompact K) (hc : IsClosed K)
    (hF : ContinuousOn F U) (hoff : ∀ x ∉ K, F x = 0) : Integrable F volume := by
  have hCont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ K
    · exact hF.continuousAt (hu.mem_nhds (hKU hx))
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hc.isOpen_compl.eventually_mem (show x ∈ Kᶜ from hx)] with y hy
      exact hoff y hy
  have hSupp : tsupport F ⊆ K := by
    apply closure_minimal _ hc
    intro x hx
    by_contra hn
    exact hx (hoff x hn)
  exact hCont.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport F) hSupp)

theorem motion_integrables {U : Set Axis2} {b a d w : Axis2 → ℝ} (hu : IsOpen U)
    (hb : ContDiff ℝ ∞ b) (hk : HasCompactSupport b) (hK : tsupport b ⊆ U)
    (ha : ContDiffOn ℝ ∞ a U) (hd : ContDiffOn ℝ ∞ d U) (hw : ContDiffOn ℝ ∞ w U) :
    Integrable (fun x => w x * movingBoundary b a d x) volume ∧
      Integrable (fun x => b x * movingBoundary w a d x) volume := by
  have hMove (q : Axis2 → ℝ) (hq : ContDiffOn ℝ ∞ q U) :
      ContinuousOn (movingBoundary q a d) U := by
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ q) U := hq.fderiv_of_isOpen hu (by simp)
    have hV (v : Axis2) : ContinuousOn (fun x => fderiv ℝ q x v) U :=
      hD.continuousOn.clm_apply continuousOn_const
    exact ((hV (axialBasis 1)).mul ha.continuousOn).sub ((hV (axialBasis 0)).mul hd.continuousOn)
  constructor
  · apply motion_supported_integrable hu hK hk (isClosed_tsupport b)
      (hw.continuousOn.mul (hMove b hb.contDiffOn))
    intro x hx
    rw [Pi.mul_apply, boundary_off a d hx, mul_zero]
  · apply motion_supported_integrable hu hK hk (isClosed_tsupport b)
      (hb.continuous.continuousOn.mul (hMove w hw))
    intro x hx
    rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]

#print axioms summed_motion
#print axioms motion_integrables

end Knot036.Chart
end
