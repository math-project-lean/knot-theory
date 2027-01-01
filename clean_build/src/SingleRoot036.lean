import PatchTransfer036
import VortexMass036
import PhaseLimit036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Knot036.Chart

theorem single_root {f : Axis2 → Axis2} {b : Axis2 → ℝ} {z : Axis2}
    {e : OpenPartialHomeomorph Axis2 Axis2} {r : ℝ}
    (hf : ContDiffOn ℝ ∞ f e.source) (hb : Continuous b) (hk : HasCompactSupport b)
    (hK : tsupport b ⊆ e.source) (hz : z ∈ e.source) (h0 : f z = 0)
    (he : ∀ x ∈ e.source, e x = f x)
    (hd : ∀ x ∈ e.source, (fderiv ℝ f x).det = r * |(fderiv ℝ f x).det|) :
    Tendsto (fun t => ∫ x, b x * (vortex t (f x) * (fderiv ℝ f x).det))
      (𝓝[>] (0 : ℝ)) (𝓝 (b z * r * (2 * Real.pi))) := by
  let B₀ (y : Axis2) : ℝ := b (e.symm y) * r
  let B : Axis2 → ℝ := e.target.indicator B₀
  have hKimg : IsCompact (e '' tsupport b) :=
    (show IsCompact (tsupport b) from hk).image_of_continuousOn (e.continuousOn.mono hK)
  have hZero (y : Axis2) (hy : y ∉ e '' tsupport b) : B y = 0 := by
    by_cases hyT : y ∈ e.target
    · have hyK : e.symm y ∉ tsupport b := fun h => hy ⟨e.symm y,h,e.right_inv hyT⟩
      simp [B, B₀, hyT, image_eq_zero_of_notMem_tsupport hyK]
    · simp [B, hyT]
  have hBC : Continuous B := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ e.target
    · have hB₀ : ContinuousOn B₀ e.target :=
        (hb.comp_continuousOn e.continuousOn_symm).mul continuousOn_const
      apply (hB₀.continuousAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq
      filter_upwards [e.open_target.eventually_mem hy] with p hp
      simp [B, hp]
    · have hyK : y ∉ e '' tsupport b := by
        rintro ⟨x,hx,rfl⟩
        exact hy (e.map_source (hK hx))
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      exact (hKimg.isClosed.isOpen_compl.eventually_mem hyK).mono hZero
  have hBK : HasCompactSupport B := by
    apply hKimg.of_isClosed_subset (isClosed_tsupport B)
    apply closure_minimal _ hKimg.isClosed
    intro y hy
    by_contra h
    exact hy (hZero y h)
  have hB0 : B 0 = b z * r := by
    have hz0 : e z = 0 := (he z hz).trans h0
    rw [← hz0]
    simp [B, B₀, e.map_source hz, e.left_inv hz]
  have hDeriv (x : Axis2) (hx : x ∈ e.source) :
      HasFDerivWithinAt f (fderiv ℝ f x) e.source x :=
    ((hf.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hInj : InjOn f e.source := fun x hx y hy hxy =>
    e.injOn hx hy ((he x hx).trans (hxy.trans (he y hy).symm))
  have hImage : f '' e.source = e.target := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← he x hx]
      exact e.map_source hx
    · intro hy
      refine ⟨e.symm y, e.map_target hy, ?_⟩
      rw [← he _ (e.map_target hy), e.right_inv hy]
  have hJac (t : ℝ) : (∫ x, b x * (vortex t (f x) * (fderiv ℝ f x).det)) =
      ∫ y, B y * vortex t y := by
    let W (x : Axis2) := b x * (vortex t (f x) * (fderiv ℝ f x).det)
    let G (y : Axis2) := B₀ y * vortex t y
    calc
      (∫ x, W x) = ∫ x in e.source, W x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          dsimp only [W]
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hK h)), zero_mul])).symm
      _ = ∫ x in e.source, |(fderiv ℝ f x).det| • G (f x) := by
        apply setIntegral_congr_fun e.open_source.measurableSet
        intro x hx
        have hInv : e.symm (f x) = x := (congrArg e.symm (he x hx)).symm.trans (e.left_inv hx)
        calc
          W x = b x * (vortex t (f x) * (r * |(fderiv ℝ f x).det|)) :=
            congrArg (fun a : ℝ => b x * (vortex t (f x) * a)) (hd x hx)
          _ = _ := by
            simp only [G, B₀, smul_eq_mul, hInv]
            ring
      _ = ∫ y in f '' e.source, G y :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume e.open_source.measurableSet
          hDeriv hInj G).symm
      _ = ∫ y in e.target, G y := by rw [hImage]
      _ = ∫ y, B y * vortex t y := by
        rw [← integral_indicator e.open_target.measurableSet]
        apply integral_congr_ae (Eventually.of_forall (fun y => ?_))
        by_cases hy : y ∈ e.target <;> simp [B, G, hy]
  have hLimit := scaled_vortex_limit vortex_mass.1 vortex_mass.2 hBC.continuousAt
    (hBK.exists_bound_of_continuous hBC) hBC.measurable
  rw [hB0] at hLimit
  refine hLimit.congr' ?_
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hPos] with t ht
  exact ((hJac t).trans (vortex_scale t ht B)).symm

#print axioms single_root

end Knot036.Chart
