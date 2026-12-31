import KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)
open private integrate_log_lift from KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledInnerDirectionsHaveZeroAngularPeriod

private theorem filled_period (w : E2 → E2) (r : ℝ) (hr : 0 < r)
    (hw : ∀ u : E2, ‖u‖ ≤ r → ContDiffAt ℝ ∞ w u)
    (hn : ∀ u : E2, ‖u‖ ≤ r → w u ≠ 0) :
    let f := fun t : ℝ => Complex.orthonormalBasisOneI.repr.symm
      (w (r • circlePoint (Circle.exp t)))
    ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = 0 := by
  intro f
  let E := Complex.orthonormalBasisOneI.repr
  let S := Metric.closedBall (0 : E2) r
  let center : S := ⟨0,Metric.mem_closedBall_self hr.le⟩
  have hcv : Convex ℝ S := convex_closedBall _ _
  let : ContractibleSpace S := hcv.contractibleSpace ⟨center,center.property⟩
  let : LocallyPathConnectedSpace S := hcv.locallyPathConnectedSpace
  have bd (u : S) : ‖u.val‖ ≤ r := by
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp u.property
  have cw : Continuous (fun u : S => w u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hw _ (bd u)).continuousAt.comp continuous_subtype_val.continuousAt
  let g : C(S,ℂ) := ⟨fun u => E.symm (w u.val), E.symm.continuous.comp cw⟩
  have hg (u : S) : g u ≠ 0 := fun he =>
    hn _ (bd u) (E.symm.injective (he.trans (map_zero E.symm).symm))
  obtain ⟨L,⟨_,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
    (a₀ := center) (e₀ := Complex.log (g center)) (Complex.exp_log (hg center)) hg
  let x := fun t : ℝ => r • circlePoint (Circle.exp t)
  have hx : ContDiff ℝ ∞ x := by
    have hc : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ) * Complex.I) :=
      Complex.ofRealCLM.contDiff.mul contDiff_const
    exact (contDiff_const (c := r)).smul (E.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hc.cexp)
  have mem (t : ℝ) : x t ∈ S := by
    change r • E (Circle.exp t : ℂ) ∈ Metric.closedBall (0 : E2) r
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,E.norm_map,Circle.norm_coe,
      mul_one,Real.norm_of_nonneg hr.le]
  let q := fun t => (⟨x t,mem t⟩ : S)
  have smooth : ContDiff ℝ ∞ f := by
    have hf : ContDiff ℝ ∞ (w ∘ x) :=
      contDiff_iff_contDiffAt.mpr fun t => (hw _ (bd (q t))).comp t hx.contDiffAt
    exact E.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hf
  have hne (t : ℝ) : f t ≠ 0 := hg (q t)
  have loop : q (2 * Real.pi) = q 0 := Subtype.ext (by simp [q,x])
  refine ⟨smooth,hne,?_⟩
  rw [integrate_log_lift f (fun t => L (q t)) smooth hne
    (L.continuous.comp (hx.continuous.subtype_mk mem)) (fun a _ => congrFun hl (q a))]
  rw [loop,sub_self]

theorem the_same_filled_inner_directions_have_zero_angular_period :
  ∀ (w : E2 → E2) (r : ℝ), 0 < r →
    (∀ u : E2, ‖u‖ ≤ r → ContDiffAt ℝ ∞ w u) →
    (∀ u : E2, ‖u‖ ≤ r → w u ≠ 0) →
    let x := fun t : ℝ => r • circlePoint (Circle.exp t)
    let f := fun t => Complex.orthonormalBasisOneI.repr.symm (w (x t))
    ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = 0 ∧
    ∀ c : ℝ, 0 < c →
      let g := fun t => Complex.orthonormalBasisOneI.repr.symm (c • w (x t))
      ContDiff ℝ ∞ g ∧ (∀ t, g t ≠ 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate g t) = 0 := by
  intro w r hr hw hn x f
  obtain ⟨hs,hne,hp⟩ := filled_period w r hr hw hn
  refine ⟨hs,hne,hp,?_⟩
  intro c hc
  exact filled_period (fun u => c • w u) r hr
    (fun u hu => (contDiffAt_const (c := c)).smul (hw u hu))
    (fun u hu => smul_ne_zero hc.ne' (hn u hu))

private theorem checkedExpected :
  ∀ (w : E2 → E2) (r : ℝ), 0 < r →
    (∀ u : E2, ‖u‖ ≤ r → ContDiffAt ℝ ∞ w u) →
    (∀ u : E2, ‖u‖ ≤ r → w u ≠ 0) →
    let x := fun t : ℝ => r • circlePoint (Circle.exp t)
    let f := fun t => Complex.orthonormalBasisOneI.repr.symm (w (x t))
    ContDiff ℝ ∞ f ∧ (∀ t, f t ≠ 0) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate f t) = 0 ∧
    ∀ c : ℝ, 0 < c →
      let g := fun t => Complex.orthonormalBasisOneI.repr.symm (c • w (x t))
      ContDiff ℝ ∞ g ∧ (∀ t, g t ≠ 0) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate g t) = 0 := the_same_filled_inner_directions_have_zero_angular_period

end KnotHolonomy.ProofExecution20261113.OriginalFilledInnerDirectionsHaveZeroAngularPeriod
