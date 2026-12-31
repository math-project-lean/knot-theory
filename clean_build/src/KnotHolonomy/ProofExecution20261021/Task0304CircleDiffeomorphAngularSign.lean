import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open scoped Manifold ContDiff
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign

private def expPullback
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) (r : ℝ) : ℂ :=
  (e (_root_.Circle.exp r) : ℂ)

private theorem expPullback_contDiff
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) :
    ContDiff ℝ ∞ (expPullback e) := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact (contMDiff_coe_sphere.comp
    (e.contMDiff.comp (contMDiff_circleExp (m := ∞)))).contDiff

private theorem expPullback_deriv_ne_zero
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) (r : ℝ) :
    deriv (expPullback e) r ≠ 0 := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let c : _root_.Circle → ℂ := Subtype.val
  have hC : MDifferentiable (𝓡 1) 𝓘(ℝ, ℂ) c :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
  have hP : MDifferentiable 𝓘(ℝ) (𝓡 1) _root_.Circle.exp :=
    (contMDiff_circleExp (m := ∞)).mdifferentiable (by simp)
  have hE : MDifferentiable (𝓡 1) (𝓡 1) e :=
    e.mdifferentiable (by simp)
  have hEP := hE.comp hP
  let u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm (1 : ℝ)
  have hG : mvfderiv 𝓘(ℝ) (expPullback e) r u =
      mvfderiv (𝓡 1) c (e (_root_.Circle.exp r))
        (mfderiv 𝓘(ℝ) (𝓡 1) (fun s => e (_root_.Circle.exp s)) r u) :=
    mvfderiv_comp_apply r (hC _) (hEP r) u
  have hGP : mvfderiv 𝓘(ℝ) (expPullback e) r u =
      deriv (expPullback e) r := by
    simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, u,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv]
    change (fderiv ℝ (expPullback e) r)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) r)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm 1)) =
          deriv (expPullback e) r
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact fderiv_apply_one_eq_deriv
  intro hz
  have hEPzero :
      mfderiv 𝓘(ℝ) (𝓡 1) (fun s => e (_root_.Circle.exp s)) r u = 0 := by
    apply injective_mvfderiv_subtypeVal_sphere (e (_root_.Circle.exp r))
    change mvfderiv (𝓡 1) c (e (_root_.Circle.exp r))
      (mfderiv 𝓘(ℝ) (𝓡 1) (fun s => e (_root_.Circle.exp s)) r u) =
        mvfderiv (𝓡 1) c (e (_root_.Circle.exp r)) 0
    exact (hG.symm.trans (hGP.trans hz)).trans
      (mvfderiv (𝓡 1) c (e (_root_.Circle.exp r))).map_zero.symm
  have hEchain := mfderiv_comp_apply r (hE (_root_.Circle.exp r)) (hP r) u
  have hEfun :
      (e.toHomeomorph.toOpenPartialHomeomorph : _root_.Circle → _root_.Circle) =
        (e : _root_.Circle → _root_.Circle) := by
    simp only [Homeomorph.toOpenPartialHomeomorph_apply, Diffeomorph.coe_toHomeomorph]
  have hEderiv : Function.Injective
      (mfderiv (𝓡 1) (𝓡 1) (e : _root_.Circle → _root_.Circle)
        (_root_.Circle.exp r)) := by
    rw [← hEfun]
    exact (e.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv_injective
      (x := _root_.Circle.exp r) (by simp)
  have hPzero : mfderiv 𝓘(ℝ) (𝓡 1) _root_.Circle.exp r u = 0 := by
    apply hEderiv
    simpa only [map_zero] using hEchain.symm.trans hEPzero
  have hPchain := mvfderiv_comp_apply r (hC (_root_.Circle.exp r)) (hP r) u
  have hPambient : deriv (fun s : ℝ => (_root_.Circle.exp s : ℂ)) r = 0 := by
    have hPvalue :
        mvfderiv 𝓘(ℝ) (fun s : ℝ => (_root_.Circle.exp s : ℂ)) r u = 0 := by
      calc
        _ = mvfderiv (𝓡 1) c (_root_.Circle.exp r)
            (mfderiv 𝓘(ℝ) (𝓡 1) _root_.Circle.exp r u) := hPchain
        _ = 0 := by
          rw [hPzero]
          exact (mvfderiv (𝓡 1) c (_root_.Circle.exp r)).map_zero
    rw [mvfderiv_eq_fderiv] at hPvalue
    change (fderiv ℝ (fun s : ℝ => (_root_.Circle.exp s : ℂ)) r)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) r)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) r).symm 1)) = 0 at hPvalue
    rw [ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] at hPvalue
    exact hPvalue
  have hExp : HasDerivAt (fun s : ℝ => (_root_.Circle.exp s : ℂ))
      ((_root_.Circle.exp r : ℂ) * Complex.I) r := by
    simpa only [_root_.Circle.coe_exp, id_eq, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id r).ofReal_comp).mul_const Complex.I).cexp
  exact (mul_ne_zero (_root_.Circle.coe_ne_zero _) Complex.I_ne_zero)
    (hExp.deriv.symm.trans hPambient)

private theorem expPullback_angular_ne_zero
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) (r : ℝ) :
    ((starRingEnd ℂ) (expPullback e r) * deriv (expPullback e) r).im ≠ 0 := by
  have hgdiff : Differentiable ℝ (expPullback e) :=
    (contDiff_infty_iff_deriv.mp (expPullback_contDiff e)).1
  have hnorm (s : ℝ) : ‖expPullback e s‖ ^ 2 = 1 := by
    simp only [expPullback, _root_.Circle.norm_coe, one_pow]
  have hnormDeriv := (hgdiff r).hasDerivAt.norm_sq
  have hnormConst : HasDerivAt (fun _ : ℝ => (1 : ℝ))
      (2 * inner ℝ (expPullback e r) (deriv (expPullback e) r)) r := by
    simpa only [hnorm] using hnormDeriv
  have hinner : inner ℝ (expPullback e r) (deriv (expPullback e) r) = 0 := by
    have hzero := hnormConst.unique (hasDerivAt_const r (1 : ℝ))
    linarith
  have hre : ((starRingEnd ℂ) (expPullback e r) * deriv (expPullback e) r).re = 0 := by
    simpa only [Complex.inner, mul_comm] using hinner
  intro him
  have hprod : (starRingEnd ℂ) (expPullback e r) * deriv (expPullback e) r = 0 := by
    exact Complex.ext hre him
  rcases mul_eq_zero.mp hprod with hc | hd
  · have hgzero : expPullback e r = 0 := by
      have hh := congrArg (starRingEnd ℂ) hc
      simpa only [map_zero, Complex.conj_conj] using hh
    exact (_root_.Circle.coe_ne_zero _) hgzero
  · exact expPullback_deriv_ne_zero e r hd

/-- The actual angular velocity of an arbitrary smooth circle diffeomorphism has
one strict global sign. No orientation-preserving hypothesis is imposed. -/
theorem circle_diffeomorph_global_angular_sign
    (e : _root_.Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ _root_.Circle) :
    let angularVelocity : _root_.Circle → ℝ := fun z =>
      ((starRingEnd ℂ) (e z : ℂ) *
        deriv (fun t : ℝ => (e (z * _root_.Circle.exp t) : ℂ)) 0).im
    (∀ z : _root_.Circle, 0 < angularVelocity z) ∨
      (∀ z : _root_.Circle, angularVelocity z < 0) := by
  let b : ℝ → ℝ := fun r =>
    ((starRingEnd ℂ) (expPullback e r) * deriv (expPullback e) r).im
  have hg := expPullback_contDiff e
  have hgdiff : Differentiable ℝ (expPullback e) :=
    (contDiff_infty_iff_deriv.mp hg).1
  have hb : Continuous b :=
    Complex.continuous_im.comp
      ((Complex.continuous_conj.comp hg.continuous).mul
        (contDiff_infty_iff_deriv.mp hg).2.continuous)
  have hbne (r : ℝ) : b r ≠ 0 := expPullback_angular_ne_zero e r
  have hshift (r : ℝ) :
      deriv (fun t : ℝ => (e (_root_.Circle.exp r * _root_.Circle.exp t) : ℂ)) 0 =
        deriv (expPullback e) r := by
    have h := (hgdiff r).hasDerivAt.scomp_of_eq 0
      ((hasDerivAt_id 0).const_add r) (by simp)
    simpa only [Function.comp_def, expPullback, _root_.Circle.exp_add, id_eq, one_smul]
      using h.deriv
  rcases lt_or_gt_of_ne (hbne 0) with hneg | hpos
  · right
    intro z
    obtain ⟨r, rfl⟩ := _root_.Circle.exp_surjective z
    change ((starRingEnd ℂ) (e (_root_.Circle.exp r) : ℂ) *
      deriv (fun t : ℝ => (e (_root_.Circle.exp r * _root_.Circle.exp t) : ℂ)) 0).im < 0
    rw [hshift]
    change b r < 0
    by_contra hn
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 r hb
      (show (0 : ℝ) ∈ Set.Icc (b 0) (b r) from ⟨hneg.le, le_of_not_gt hn⟩)
    exact hbne s hs
  · left
    intro z
    obtain ⟨r, rfl⟩ := _root_.Circle.exp_surjective z
    change 0 < ((starRingEnd ℂ) (e (_root_.Circle.exp r) : ℂ) *
      deriv (fun t : ℝ => (e (_root_.Circle.exp r * _root_.Circle.exp t) : ℂ)) 0).im
    rw [hshift]
    change 0 < b r
    by_contra hn
    obtain ⟨s, hs⟩ := intermediate_value_univ r 0 hb
      (show (0 : ℝ) ∈ Set.Icc (b r) (b 0) from ⟨le_of_not_gt hn, hpos.le⟩)
    exact hbne s hs

end KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign
