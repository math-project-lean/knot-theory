import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02OriginalOrientationOnX
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXOrientation
open Geometry.GP02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open Geometry.GP01
local notation "TopForm" => E4 [⋀^Fin 4]→L[ℝ] ℝ

theorem topForm_exists_positiveFrame (A : TopForm) (hA : A ≠ 0) : ∃ w : Fin 4 → E4, 0 < A w := by
  classical
  have h : ∃ w : Fin 4 → E4, A w ≠ 0 := by
    by_contra! hb
    apply hA
    ext w
    exact hb w
  obtain ⟨w,hw⟩ := h
  rcases lt_or_gt_of_ne hw with h | h
  · refine ⟨Function.update w 0 ((-1 : ℝ) • w 0),?_⟩
    change 0 < A.toAlternatingMap (Function.update w 0 ((-1 : ℝ) • w 0))
    rw [AlternatingMap.map_update_smul]
    simp only [Function.update_self,Function.update_eq_self,neg_one_smul,neg_pos]
    exact h
  · exact ⟨w,h⟩

theorem physicalCalibratedVolume_ne_zero (side : Bool) : physicalCalibratedVolume side ≠ 0 := by
  intro h
  let u : Fin 4 → E4 := fun i => EuclideanSpace.single i 1
  have hu : physicalFourVolume u = 1 := by
    rw [physicalFourVolume_apply]
    have H : (fun i j : Fin 4 => (u j).ofLp i) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j
      by_cases h : i = j
      · subst j; simp [u,Matrix.one_apply]
      · simp [u,Matrix.one_apply,EuclideanSpace.single_apply,h]
    rw [H,Matrix.det_one]
  have he := congrArg (fun A : TopForm => A u) h
  cases side <;>
    simp [physicalCalibratedVolume,ContinuousAlternatingMap.smul_apply,hu] at he

theorem transportedPositive_exists (L : E4 →L[ℝ] E4) (A : TopForm)
    (hA : A ≠ 0) : ∃ w, transportedPositive L A w := by
  obtain ⟨v,hv⟩ := topForm_exists_positiveFrame A hA
  exact ⟨fun i => L (v i), v, (fun _ => rfl), hv⟩

#print axioms transportedPositive_exists
#print axioms physicalCalibratedVolume_ne_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXOrientation
