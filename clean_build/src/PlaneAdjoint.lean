import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

open Set Filter Function Topology MeasureTheory
open scoped Topology ContDiff BigOperators RealInnerProductSpace InnerProductSpace

namespace Knot036.Chart

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "V" => EuclideanSpace ℝ (Fin 12)
local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)

def operate (A : Fin 4 → E → V →L[ℝ] V) (B : E → V →L[ℝ] V)
    (f : E → V) (z : E) : V :=
  B z (f z) + ∑ j, A j z (fderiv ℝ f z (e j))

def reverseOp (A : Fin 4 → E → V →L[ℝ] V) (B : E → V →L[ℝ] V)
    (g : E → V) (z : E) : V :=
  (B z).adjoint (g z) - ∑ j, fderiv ℝ (fun y => (A j y).adjoint (g y)) z (e j)

private theorem action_support (C : E → V →L[ℝ] V) (g : E → V) :
    tsupport (fun z => C z (g z)) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport g)
  intro z hz
  by_contra hn
  exact hz (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, map_zero])

private theorem action_smooth (C : E → V →L[ℝ] V) (g : E → V)
    (U : Set E) (hu : IsOpen U) (hC : ContDiffOn ℝ ∞ C U)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ U) :
    ContDiff ℝ ∞ (fun z => C z (g z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport g
  · exact (hC.contDiffAt (hu.mem_nhds (hs hz))).clm_apply hg.contDiffAt
  · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    change C y (g y) = 0
    rw [show g y = 0 from hy, map_zero]

private theorem adjoint_smooth_on (C : E → V →L[ℝ] V) (U : Set E)
    (hC : ContDiffOn ℝ ∞ C U) : ContDiffOn ℝ ∞ (fun z => (C z).adjoint) U := by
  let J : (V →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.adjoint
  exact J.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hC

private theorem direction_smooth (g : E → V) (hg : ContDiff ℝ ∞ g) (v : E) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ g z v) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

variable (A : Fin 4 → E → V →L[ℝ] V) (B : E → V →L[ℝ] V)

theorem operate_support (g : E → V) : tsupport (operate A B g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport g)
  intro z hz
  by_contra hn
  have h0 : g z = 0 := image_eq_zero_of_notMem_tsupport hn
  have hd : fderiv ℝ g z = 0 := fderiv_of_notMem_tsupport ℝ hn
  exact hz (by simp [operate, h0, hd])

theorem reverseOp_support (g : E → V) : tsupport (reverseOp A B g) ⊆ tsupport g := by
  apply closure_minimal _ (isClosed_tsupport g)
  intro z hz
  by_contra hn
  have h0 : g z = 0 := image_eq_zero_of_notMem_tsupport hn
  have hd (j : Fin 4) : fderiv ℝ (fun y => (A j y).adjoint (g y)) z = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => hn (action_support (fun y => (A j y).adjoint) g h))
  exact hz (by simp [reverseOp, h0, hd])

theorem operate_smooth (g : E → V) (U : Set E) (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ U) : ContDiff ℝ ∞ (operate A B g) := by
  refine (action_smooth B g U hu hB hg hs).add (ContDiff.sum fun j _ => ?_)
  exact action_smooth (A j) (fun z => fderiv ℝ g z (e j)) U hu (hA j)
    (direction_smooth g hg (e j)) ((tsupport_fderiv_apply_subset ℝ (e j)).trans hs)

theorem reverseOp_smooth (g : E → V) (U : Set E) (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ U) : ContDiff ℝ ∞ (reverseOp A B g) := by
  have h := action_smooth (fun z => (B z).adjoint) g U hu (adjoint_smooth_on B U hB) hg hs
  refine h.sub (ContDiff.sum fun j _ => ?_)
  exact direction_smooth _ (action_smooth (fun z => (A j z).adjoint) g U hu
    (adjoint_smooth_on (A j) U (hA j)) hg hs) (e j)

private theorem inner_integrable_supported (f w : E → V) (U : Set E) (hu : IsOpen U)
    (hf : ContinuousOn f U) (hw : Continuous w) (hk : HasCompactSupport w)
    (hs : tsupport w ⊆ U) : Integrable (fun z => inner ℝ (f z) (w z)) volume := by
  have hContinuous : Continuous (fun z => inner ℝ (f z) (w z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ tsupport w
    · exact (hf.continuousAt (hu.mem_nhds (hs hz))).inner hw.continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      change inner ℝ (f y) (w y) = 0
      rw [show w y = 0 from hy, inner_zero_right]
  refine hContinuous.integrable_of_hasCompactSupport (hk.mono' ?_)
  intro z hz
  by_contra hn
  exact hz (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, inner_zero_right])

theorem plane_adjoint (f g : E → V) (U : Set E) (hu : IsOpen U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hs : tsupport g ⊆ U) :
    (∫ z in U, inner ℝ (operate A B f z) (g z)) =
      ∫ z in U, inner ℝ (f z) (reverseOp A B g z) := by
  let G (j : Fin 4) (z : E) : V := (A j z).adjoint (g z)
  let G₀ (z : E) : V := (B z).adjoint (g z)
  let P (z : E) : ℝ := inner ℝ (f z) (G₀ z)
  let D (j : Fin 4) (z : E) : V := fderiv ℝ f z (e j)
  let H (j : Fin 4) (z : E) : V := fderiv ℝ (G j) z (e j)
  let L (j : Fin 4) (z : E) : ℝ := inner ℝ (D j z) (G j z)
  let R (j : Fin 4) (z : E) : ℝ := inner ℝ (f z) (H j z)
  have hGS (j : Fin 4) : tsupport (G j) ⊆ tsupport g :=
    action_support (fun z => (A j z).adjoint) g
  have hGC (j : Fin 4) : ContDiff ℝ ∞ (G j) :=
    action_smooth (fun z => (A j z).adjoint) g U hu (adjoint_smooth_on (A j) U (hA j)) hg hs
  have hGK (j : Fin 4) : HasCompactSupport (G j) :=
    hk.of_isClosed_subset (isClosed_tsupport _) (hGS j)
  have hG₀S : tsupport G₀ ⊆ tsupport g := action_support (fun z => (B z).adjoint) g
  have hG₀C : ContDiff ℝ ∞ G₀ :=
    action_smooth (fun z => (B z).adjoint) g U hu (adjoint_smooth_on B U hB) hg hs
  have hFDeriv : ContinuousOn (fderiv ℝ f) U := by
    intro z hz
    have h : ContDiffAt ℝ ∞ (fderiv ℝ f) z :=
      (hf.contDiffAt (hu.mem_nhds hz)).fderiv_right (by simp)
    exact h.continuousAt.continuousWithinAt
  have hHS (j : Fin 4) : tsupport (H j) ⊆ tsupport (G j) :=
    tsupport_fderiv_apply_subset ℝ (e j)
  have hP : Integrable P volume := inner_integrable_supported f G₀ U hu hf.continuousOn
    hG₀C.continuous (hk.of_isClosed_subset (isClosed_tsupport _) hG₀S) (hG₀S.trans hs)
  have hL (j : Fin 4) : Integrable (L j) volume :=
    inner_integrable_supported (D j) (G j) U hu (hFDeriv.clm_apply continuousOn_const)
      (hGC j).continuous (hGK j) ((hGS j).trans hs)
  have hR (j : Fin 4) : Integrable (R j) volume :=
    inner_integrable_supported f (H j) U hu hf.continuousOn
      (direction_smooth (G j) (hGC j) (e j)).continuous
      ((hGK j).of_isClosed_subset (isClosed_tsupport _) (hHS j)) ((hHS j).trans ((hGS j).trans hs))
  have hParts (j : Fin 4) : (∫ z, R j z) = -(∫ z, L j z) := by
    exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (μ := volume) (B := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)) (v := e j)
      (hL j) (hR j)
      (inner_integrable_supported f (G j) U hu hf.continuousOn
        (hGC j).continuous (hGK j) ((hGS j).trans hs))
      (fun z hz => (hf.contDiffAt (hu.mem_nhds (hs (hGS j hz)))).differentiableAt (by simp))
      (fun z _ => (hGC j).differentiable (by simp) z)
  have hSetL : (∫ z in U, inner ℝ (operate A B f z) (g z)) =
      ∫ z, inner ℝ (operate A B f z) (g z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), inner_zero_right])
  have hSetR : (∫ z in U, inner ℝ (f z) (reverseOp A B g z)) =
      ∫ z, inner ℝ (f z) (reverseOp A B g z) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs (reverseOp_support A B g h))), inner_zero_right])
  have hReadL : (fun z => inner ℝ (operate A B f z) (g z)) = fun z => P z + ∑ j, L j z := by
    funext z
    simp only [operate, inner_add_left, sum_inner, ← ContinuousLinearMap.adjoint_inner_right, P, L, D, G₀, G]
  have hReadR : (fun z => inner ℝ (f z) (reverseOp A B g z)) = fun z => P z - ∑ j, R j z := by
    funext z
    simp only [reverseOp, inner_sub_right, inner_sum, P, R, H, G₀, G]
  have hCombine : (∑ j, ∫ z, R j z) = -(∑ j, ∫ z, L j z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => hParts j)
  rw [hSetL, hSetR, hReadL, hReadR,
    integral_add hP (integrable_finsetSum Finset.univ fun j _ => hL j),
    integral_sub hP (integrable_finsetSum Finset.univ fun j _ => hR j),
    integral_finsetSum Finset.univ (fun j _ => hL j),
    integral_finsetSum Finset.univ (fun j _ => hR j), hCombine, sub_neg_eq_add]

#print axioms operate
#print axioms reverseOp
#print axioms operate_support
#print axioms reverseOp_support
#print axioms operate_smooth
#print axioms reverseOp_smooth
#print axioms plane_adjoint

end Knot036.Chart
end
