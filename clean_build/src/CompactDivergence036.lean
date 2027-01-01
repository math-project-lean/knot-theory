import TwelvePrimal
import ChartDivergence036

noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart Knot036.Trivial Knot036.Forms OX07
open GG29Construction

universe v

open Knot036.Gaussian

variable {W : Set Plane} {R : Plane → Frame4} {Γ : TangentConn} {h : Plane → ℝ}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A compactly supported test function has zero derivative pairing with a
one-form whose covariant trace vanishes. -/
theorem compact_divergence (d : FrameFacts W R Γ h)
    (f : Plane → V) (s : Plane → Plane →L[ℝ] V)
    (hf : ContDiffOn ℝ ∞ f W) (hs : ContDiffOn ℝ ∞ s W)
    (hk : HasCompactSupport f) (hu : tsupport f ⊆ W)
    (he : ∀ z ∈ W, (∑ j, (fderiv ℝ s z (R z (unit j)) (R z (unit j)) -
      s z (Γ z (R z (unit j)) (R z (unit j))))) = 0) :
    (∫ z in W, h z ^ 2 * ∑ j, inner ℝ (fderiv ℝ f z (R z (unit j)))
      (s z (R z (unit j)))) = 0 := by
  let G (z : Plane) : ℝ := h z ^ 2 *
    ∑ j, inner ℝ (fderiv ℝ f z (R z (unit j))) (s z (R z (unit j)))
  change (∫ z in W, G z) = 0
  by_cases hG : IntegrableOn G W
  · let α := pairedOne f s
    have hα : ContDiffOn ℝ ∞ α W := pairedOne_smooth f s hf hs
    have hSub : tsupport α ⊆ tsupport f := by
      apply closure_mono
      intro z hz
      change f z ≠ 0
      intro hF
      have hZero : α z = 0 := by
        apply ContinuousLinearMap.ext
        intro u
        simp [α, pairedOne_read, hF]
      exact hz hZero
    have hCompact : HasCompactSupport α :=
      hk.of_isClosed_subset (isClosed_tsupport _) hSub
    have hA : IntegrableOn (fun _ : Plane ↦ (0 : ℝ)) W := integrable_zero _ _ _
    have hB : IntegrableOn (fun z ↦ -G z) W := hG.neg
    have hLeft (z : Plane) (_ : z ∈ W) :
        (0 : ℝ) = h z ^ 2 * ∑ j, inner ℝ
          (fderiv ℝ (fun _ : Plane ↦ (1 : ℝ)) z (R z (unit j))) (α z (R z (unit j))) := by
      simp
    have hRight (z : Plane) (hz : z ∈ W) :
        -G z = h z ^ 2 * inner ℝ (1 : ℝ)
          (-∑ j, (fderiv ℝ α z (R z (unit j)) (R z (unit j)) -
            α z (Γ z (R z (unit j)) (R z (unit j))))) := by
      let u (j : Fin 4) := R z (unit j)
      have hfd := (hf.contDiffAt (d.domain.mem_nhds hz)).differentiableAt (by simp)
      have hsd := (hs.contDiffAt (d.domain.mem_nhds hz)).differentiableAt (by simp)
      have hTerm (j : Fin 4) :
          fderiv ℝ α z (u j) (u j) - α z (Γ z (u j) (u j)) =
            inner ℝ (fderiv ℝ f z (u j)) (s z (u j)) +
              inner ℝ (f z) (fderiv ℝ s z (u j) (u j) - s z (Γ z (u j) (u j))) :=
        pairedOne_derivative f s z hfd hsd (u j) (u j) (Γ z (u j) (u j))
      have hTrace :
          (∑ j, (fderiv ℝ α z (u j) (u j) - α z (Γ z (u j) (u j)))) =
            ∑ j, inner ℝ (fderiv ℝ f z (u j)) (s z (u j)) := by
        simp_rw [hTerm, Finset.sum_add_distrib]
        rw [← inner_sum]
        have hTraceS : (∑ j, (fderiv ℝ s z (u j) (u j) - s z (Γ z (u j) (u j)))) = 0 :=
          he z hz
        rw [hTraceS, inner_zero_right, add_zero]
      change -(h z ^ 2 * ∑ j, inner ℝ (fderiv ℝ f z (u j)) (s z (u j))) =
        h z ^ 2 * inner ℝ (1 : ℝ) (-∑ j,
          (fderiv ℝ α z (u j) (u j) - α z (Γ z (u j) (u j))))
      rw [hTrace]
      simp only [Real.inner_apply, mul_one, one_mul, mul_neg]
    have hIdentity :=
      chart_divergence d (fun _ : Plane ↦ (1 : ℝ)) α contDiffOn_const hα
        hCompact (hSub.trans hu) (fun _ ↦ 0) (fun z ↦ -G z) hA hB hLeft hRight
    have hNeg : 0 = -(∫ z in W, G z) := by
      simpa only [integral_zero, integral_neg] using hIdentity
    exact neg_eq_zero.mp hNeg.symm
  · exact integral_undef hG

#print axioms compact_divergence

end Knot036.Coh
end
