import RetainedCone036
import PowerSlope036
import ConeAxes036

noncomputable section

open Set Filter Topology
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

namespace Knot036.Chart

open private normal_line_deriv from PowerSlope036

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

theorem cone_axis (n : ℕ) (u : Axis2) : coneModel n (axisBase u) = axisBase u := by
  have hZero : axisNorm (0 : Axis2) = 0 := map_zero inclNorm
  rw [coneModel, planeFirst_left, planeLast_base, cone_zero, hZero, add_zero]

theorem cone_cont (n : ℕ) (hn : 0 < n) : Continuous (coneModel n) := by
  have hFirst : Continuous (fun v : Plane => axisBase (planeFirst v)) :=
    axisBase_continuous.comp planeFirst.continuous
  have hLast : Continuous (fun v : Plane => axisNorm (coverMap n (planeLast v))) :=
    axisNorm_continuous.comp ((cone_continuous n hn).comp planeLast.continuous)
  exact hFirst.add hLast

theorem cone_last (n : ℕ) (v : Plane) : planeLast (coneModel n v) = coverMap n (planeLast v) := by
  rw [coneModel, map_add, planeLast_base, planeLast_right, zero_add]

theorem cone_ray (n : ℕ) (u z : Axis2) (t : ℝ) (ht : 0 < t) :
    coneModel n (axisBase u + t • axisNorm z) = axisBase u + t • axisNorm (coverMap n z) := by
  have hFirst : planeFirst (axisBase u + t • axisNorm z) = u := by
    rw [map_add, map_smul, planeFirst_left, planeFirst_norm, smul_zero, add_zero]
  have hLast : planeLast (axisBase u + t • axisNorm z) = t • z := by
    rw [map_add, map_smul, planeLast_base, planeLast_right, zero_add]
  have hSmul : axisNorm (t • coverMap n z) = t • axisNorm (coverMap n z) :=
    map_smul inclNorm t (coverMap n z)
  rw [coneModel, hFirst, hLast, cone_real n t ht, hSmul]

private theorem cone_slope_right (pow : Axis2 → Axis2) (hp : Continuous pow)
    (hs : ∀ (r : ℝ), 0 < r → ∀ z, pow (r • z) = r • pow z)
    (f g : ℝ → Axis2) (a b : Axis2) (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), pow (f t) = g t) : pow a = b := by
  let N : Filter ℝ := 𝓝[>] (0 : ℝ)
  haveI : N.NeBot := by
    dsimp only [N]
    infer_instance
  have hPos : ∀ᶠ t in N, 0 < t := self_mem_nhdsWithin
  have hF : Tendsto (fun t : ℝ => t⁻¹ • f t) N (𝓝 a) :=
    hf.tendsto_slope_zero_right.congr' (Eventually.of_forall (fun t => by
      change t⁻¹ • (f (0 + t) - f 0) = t⁻¹ • f t
      rw [zero_add, hf₀, sub_zero]))
  have hG : Tendsto (fun t : ℝ => t⁻¹ • g t) N (𝓝 b) :=
    hg.tendsto_slope_zero_right.congr' (Eventually.of_forall (fun t => by
      change t⁻¹ • (g (0 + t) - g 0) = t⁻¹ • g t
      rw [zero_add, hg₀, sub_zero]))
  have hpAt : ContinuousAt pow a := hp.continuousAt
  have hLeft : Tendsto (fun t : ℝ => pow (t⁻¹ • f t)) N (𝓝 (pow a)) :=
    hpAt.tendsto.comp hF
  have hEq : (fun t : ℝ => pow (t⁻¹ • f t)) =ᶠ[N] (fun t => t⁻¹ • g t) := by
    filter_upwards [hPos, he] with t ht hfg
    change pow (t⁻¹ • f t) = t⁻¹ • g t
    rw [hs (t⁻¹) (inv_pos.mpr ht), hfg]
  exact tendsto_nhds_unique (hLeft.congr' hEq) hG

theorem cone_linear (n : ℕ) (hn : 0 < n) (φ ψ : Plane → Plane) (P : Axis2 → Axis2) (u : Axis2)
    (hφ : DifferentiableAt ℝ φ (axisBase u)) (hψ : DifferentiableAt ℝ ψ (axisBase u))
    (hP : DifferentiableAt ℝ P u)
    (he : ∀ᶠ v in 𝓝 (axisBase u), coneModel n (φ v) = ψ (coneModel n v))
    (hp : ∀ᶠ z in 𝓝 u, φ (axisBase z) = axisBase (P z)) :
    (∀ z, coverMap n (planeLast (fderiv ℝ φ (axisBase u) (axisNorm z))) =
      planeLast (fderiv ℝ ψ (axisBase u) (axisNorm (coverMap n z)))) ∧
    (∀ z, fderiv ℝ ψ (axisBase u) (axisBase z) = axisBase (fderiv ℝ P u z)) := by
  have hAxial : Tendsto axisBase (𝓝 u) (𝓝 (axisBase u)) :=
    axisBase_continuous.continuousAt
  have hPsi : (fun z => ψ (axisBase z)) =ᶠ[𝓝 u] (fun z => axisBase (P z)) := by
    filter_upwards [hAxial.eventually he, hp] with z hz hzP
    calc
      ψ (axisBase z) = ψ (coneModel n (axisBase z)) :=
        congrArg ψ (cone_axis n z).symm
      _ = coneModel n (φ (axisBase z)) := hz.symm
      _ = axisBase (P z) := by rw [hzP, cone_axis]
  have hPhi : (fun z => φ (axisBase z)) =ᶠ[𝓝 u] (fun z => axisBase (P z)) := hp
  have hZeroPhi : planeLast (φ (axisBase u)) = 0 := by
    rw [show φ (axisBase u) = axisBase (P u) from hPhi.eq_of_nhds, planeLast_base]
  have hZeroPsi : planeLast (ψ (axisBase u)) = 0 := by
    rw [show ψ (axisBase u) = axisBase (P u) from hPsi.eq_of_nhds, planeLast_base]
  constructor
  · intro z
    let ray (t : ℝ) : Plane := axisBase u + t • axisNorm z
    have hCont : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
    have hZero : ray 0 = axisBase u := by simp only [ray, zero_smul, add_zero]
    have hRay : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 (axisBase u)) := by
      rw [← hZero]
      exact hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hLift : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        coverMap n (planeLast (φ (axisBase u + t • axisNorm z))) =
          planeLast (ψ (axisBase u + t • axisNorm (coverMap n z))) := by
      filter_upwards [hPos, hRay.eventually he] with t ht hEq
      change coneModel n (φ (axisBase u + t • axisNorm z)) =
        ψ (coneModel n (axisBase u + t • axisNorm z)) at hEq
      have hLast := congrArg (fun v : Plane => planeLast v) hEq
      change planeLast (coneModel n (φ (axisBase u + t • axisNorm z))) =
        planeLast (ψ (coneModel n (axisBase u + t • axisNorm z))) at hLast
      rw [cone_last, cone_ray n u z t ht] at hLast
      exact hLast
    refine cone_slope_right (coverMap n) (cone_continuous n hn) (cone_real n)
      (fun t => planeLast (φ (axisBase u + t • axisNorm z)))
      (fun t => planeLast (ψ (axisBase u + t • axisNorm (coverMap n z)))) _ _
      (normal_line_deriv φ (axisBase u) (axisNorm z) hφ)
      (normal_line_deriv ψ (axisBase u) (axisNorm (coverMap n z)) hψ) ?_ ?_ hLift
    · simpa only [zero_smul, add_zero] using hZeroPhi
    · simpa only [zero_smul, add_zero] using hZeroPsi
  · intro z
    have hIncl (p : Axis2) : HasFDerivAt axisBase inclAxis p := inclAxis.hasFDerivAt
    have hLeft : HasFDerivAt (fun p => ψ (axisBase p))
        ((fderiv ℝ ψ (axisBase u)).comp inclAxis) u :=
      hψ.hasFDerivAt.comp u (hIncl u)
    have hRight : HasFDerivAt (fun p => axisBase (P p)) (inclAxis.comp (fderiv ℝ P u)) u :=
      (hIncl (P u)).comp u hP.hasFDerivAt
    have hEq := hLeft.fderiv.symm.trans ((hPsi.fderiv_eq (𝕜 := ℝ)).trans hRight.fderiv)
    exact congrArg (fun L : Axis2 →L[ℝ] Plane => L z) hEq

#print axioms cone_axis
#print axioms cone_cont
#print axioms cone_last
#print axioms cone_ray
#print axioms cone_linear

end Knot036.Chart
end
