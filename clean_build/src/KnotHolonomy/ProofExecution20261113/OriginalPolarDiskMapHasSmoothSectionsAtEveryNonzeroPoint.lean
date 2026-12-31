import KnotHolonomy.Dots.SharedGeometry
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import KnotHolonomy.ProofExecution20261021.Task0304CircleDiffeomorphAngularSign

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
set_option maxRecDepth 8192
open scoped EuclideanSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus

namespace KnotHolonomy.ProofExecution20261113.OriginalPolarDiskMapHasSmoothSectionsAtEveryNonzeroPoint

theorem the_actual_positive_polar_map_of_the_ordered_disk_has_local_smooth_right_inverses_away_from_zero :
  ∀ p : E2, p ≠ 0 →
    let P := fun a : ℝ × ℝ => a.1 • circlePoint (Circle.exp a.2)
    ContDiff ℝ ∞ P ∧
    ∃ h : E2 → ℝ × ℝ, ContDiffAt ℝ ∞ h p ∧
      ∀ᶠ q in 𝓝 p, 0 < (h q).1 ∧ P (h q) = q := by
  intro p hp P
  let U : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let L : (ℝ × ℝ) ≃L[ℝ] E2 := Complex.equivRealProdCLM.symm.trans U
  have hP (a : ℝ × ℝ) : P a = L (polarCoord.symm a) := by
    change a.1 • U (Circle.exp a.2 : ℂ) = U (Complex.polarCoord.symm a)
    rw [← map_smul,Complex.real_smul,Circle.coe_exp,Complex.exp_mul_I,
      Complex.polarCoord_symm_apply,Complex.ofReal_cos,Complex.ofReal_sin]
  have hs : ContDiff ℝ ∞ polarCoord.symm := by
    change ContDiff ℝ ∞ (fun a : ℝ × ℝ => (a.1 * Real.cos a.2,a.1 * Real.sin a.2))
    exact (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
  constructor
  · rw [show P = L ∘ polarCoord.symm from funext hP]
    exact L.contDiff.comp hs
  let z := U.symm p
  have hz : z ≠ 0 := by
    intro he
    apply hp
    calc
      p = U z := (U.apply_symm_apply p).symm
      _ = 0 := by rw [he,map_zero]
  let a := (‖z‖,Complex.arg z)
  have ha : 0 < a.1 := norm_pos_iff.mpr hz
  have hap : P a = p := by
    change ‖z‖ • U (Circle.exp (Complex.arg z) : ℂ) = p
    rw [← map_smul,Complex.real_smul,Circle.coe_exp,Complex.norm_mul_exp_arg_mul_I]
    exact U.apply_symm_apply p
  have hcoord : L.symm p = polarCoord.symm a := by
    rw [← hap,hP,L.symm_apply_apply]
  have hd : (fderivPolarCoordSymm a).det ≠ 0 := by
    rw [det_fderivPolarCoordSymm]
    exact ha.ne'
  let D := (fderivPolarCoordSymm a).toContinuousLinearEquivOfDetNeZero hd
  have hD : HasFDerivAt polarCoord.symm (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a := by
    have he : (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderivPolarCoordSymm a :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hd
    rw [he]
    exact hasFDerivAt_polarCoord_symm a
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs' : ContDiffAt ℝ ∞ polarCoord.symm a := hs.contDiffAt
  let e := hs'.toOpenPartialHomeomorph polarCoord.symm hD hn
  have he : L.symm p ∈ e.target := by
    rw [hcoord]
    exact hs'.image_mem_toOpenPartialHomeomorph_target hD hn
  have hi : ContDiffAt ℝ ∞ e.symm (L.symm p) := by
    rw [hcoord]
    exact hs'.to_localInverse hD hn
  let h : E2 → ℝ × ℝ := e.symm ∘ L.symm
  have hh : ContDiffAt ℝ ∞ h p := hi.comp p L.symm.contDiff.contDiffAt
  have hhp : h p = a := by
    change e.symm (L.symm p) = a
    rw [hcoord]
    exact e.left_inv (hs'.mem_toOpenPartialHomeomorph_source hD hn)
  have hpos : 0 < (h p).1 := by rw [hhp]; exact ha
  refine ⟨h,hh,?_⟩
  filter_upwards [hh.continuousAt.fst.eventually (lt_mem_nhds hpos),
    L.symm.continuous.continuousAt.eventually (e.open_target.mem_nhds he)] with q hq hq'
  refine ⟨hq,?_⟩
  rw [hP]
  change L (e (e.symm (L.symm q))) = q
  rw [e.right_inv hq',L.apply_symm_apply]

end KnotHolonomy.ProofExecution20261113.OriginalPolarDiskMapHasSmoothSectionsAtEveryNonzeroPoint
