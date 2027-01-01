import TriangleTrace036
import TravelAt036
import TraceAtAxis036
import FrameTwin036

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 420000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Topology
open scoped ContDiff BigOperators Matrix Kronecker

namespace Knot036.Chart

open Gaussian

def colourSix036 (K : Connection RGB) (R : Frame4) (y : Plane) (p : Fin 6) : Hue :=
  colourMatrix (connectionField K y (R (unit (diracPairFirst p))) (R (unit (diracPairSecond p))))

private theorem pull_curvature_origin (C : FibreConn) (R : Frame4) (y : Plane)
    (W : Set Plane) (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C W) (hy : y ∈ W) (v u : Plane) :
    connectionField (pullForm C R y) 0 v u = connectionField C y (R v) (R u) := by
  have hMap : ∀ x ∈ ({0} : Set Plane), y + R x ∈ W := by
    intro x hx
    have hx' : x = 0 := Set.mem_singleton_iff.mp hx
    simpa only [hx', map_zero, add_zero] using hy
  simpa only [map_zero, add_zero] using
    pullForm_curvature C R y W {0} hW hC hMap 0 (by simp) v u

private theorem abstract_centre_trace (C D : FibreConn)
    (H : FlatOp) (M : CurvatureArray) (F : Fin 6 → Hue) (L : Hue) (c s : ℝ)
    (hH : fibreMatrix H = rot c s ⊗ₖ L)
    (hSource : fibreMatrix (centreValue primary secondary C) =
      (baseSource M ⊗ₖ (1 : Hue)) - ∑ p, Gaussian.U p ⊗ₖ F p)
    (hTarget : fibreMatrix (centreValue secondary primary D) =
      reflectAction ((baseTarget M ⊗ₖ (1 : Hue)) + ∑ p, Gaussian.V p ⊗ₖ F p))
    (hSym : ∀ p q, M p q = M q p)
    (hBianchi : M 0 3 + M 1 4 + M 2 5 = 0) :
    flatTr (H * centreValue secondary primary D) - flatTr (H * centreValue primary secondary C) =
      2 * (1 - c) * (M 0 0 + M 0 3) * L.trace + (-4 * s) * Matrix.trace (L * F 0) := by
  rw [flatTr_apply,flatTr_apply,fibreMatrix_mul,fibreMatrix_mul,hH,hTarget,hSource,
    ← Matrix.trace_sub,← mul_sub]
  exact absolute_spin_trace M F L c s hSym hBianchi

theorem FrameFacts.centre_trace {W : Set Plane} {R : Plane → Frame4} {Γ : TangentConn}
    {h : Plane → ℝ} {K : Connection RGB} (d : FrameFacts W R Γ h)
    (hk : ContDiffOn ℝ ∞ K W) (y : Plane) (hy : y ∈ W) (H : FlatOp) (L : Hue)
    (c s : ℝ) (hH : fibreMatrix H = rot c s ⊗ₖ L) :
    let M := curvatureSix (spinRiemann (frameConn Γ R) (R y) y)
    let F := colourSix036 K (R y) y
    flatTr (H * centreValue secondary primary (pullForm (tgtConn R Γ h K) (R y) y)) -
      flatTr (H * centreValue primary secondary (pullForm (srcConn R Γ h K) (R y) y)) =
        2 * (1 - c) * (M 0 0 + M 0 3) * L.trace + (-4 * s) * Matrix.trace (L * F 0) := by
  let J := spinRiemann (frameConn Γ R) (R y) y
  let M := curvatureSix J
  let F := colourSix036 K (R y) y
  let C := pullForm (srcConn R Γ h K) (R y) y
  let D := pullForm (tgtConn R Γ h K) (R y) y
  let v (p : Fin 6) := unit (diracPairFirst p)
  let u (p : Fin 6) := unit (diracPairSecond p)
  let Es (p : Fin 6) : Band := fibreMatrix (connectionField C 0 (v p) (u p))
  let Et (p : Fin 6) : Band := fibreMatrix (connectionField D 0 (v p) (u p))
  have hHalf := logHalf_smooth h W d.domain d.half d.pos
  have hSrc : ContDiffOn ℝ ∞ (srcConn R Γ h K) W :=
    sumConn_smooth d.smooth hk hHalf
  have hTgt : ContDiffOn ℝ ∞ (tgtConn R Γ h K) W :=
    sumConn_smooth (targetConn_smooth _ W d.smooth) hk hHalf
  obtain ⟨hSkew, hSym, hBianchi⟩ := d.symmetry y hy
  have hEs (p : Fin 6) : Es p =
      (∑ q, M p q • Gaussian.P q) ⊗ₖ (1 : Hue) + (1 : Spin) ⊗ₖ F p := by
    dsimp only [Es, C]
    rw [pull_curvature_origin _ _ y W d.domain hSrc hy,
      d.source_field hk y hy, fibreMatrix_add, fibreMatrix_spinLift, fibreMatrix_spread]
    let j := J (diracPairFirst p) (diracPairSecond p)
    have hExp : j = ∑ q, M p q • Gaussian.P q :=
      skew_expand j (hSkew (diracPairFirst p) (diracPairSecond p))
    exact congrArg (fun N : Spin => (N ⊗ₖ (1 : Hue)) + (1 : Spin) ⊗ₖ F p) hExp
  have hEt (p : Fin 6) : Et p =
      (∑ q, M p q • Gaussian.T q) ⊗ₖ (1 : Hue) + (1 : Spin) ⊗ₖ F p := by
    dsimp only [Et, D]
    rw [pull_curvature_origin _ _ y W d.domain hTgt hy,
      d.target_field hk y hy, fibreMatrix_add, fibreMatrix_spinLift, fibreMatrix_spread,
      planeMatrix_spinRep] <;> rfl
  have hSource : fibreMatrix (centreValue primary secondary C) =
      (baseSource M ⊗ₖ (1 : Hue)) - ∑ p, Gaussian.U p ⊗ₖ F p := by
    rw [centreValue, fibreMatrix_sum]
    calc
      _ = ∑ p, fibreMatrix (secondary (diracPairFirst p) * primary (diracPairSecond p)) * Es p :=
        Finset.sum_congr rfl (fun p _ => fibreMatrix_mul _ _)
      _ = _ := source_potential_matrix Es M F hEs
  have hTarget : fibreMatrix (centreValue secondary primary D) =
      reflectAction ((baseTarget M ⊗ₖ (1 : Hue)) + ∑ p, Gaussian.V p ⊗ₖ F p) := by
    rw [centreValue, fibreMatrix_sum]
    calc
      _ = ∑ p, fibreMatrix (primary (diracPairFirst p) * secondary (diracPairSecond p)) * Et p :=
        Finset.sum_congr rfl (fun p _ => fibreMatrix_mul _ _)
      _ = _ := target_potential_matrix Et M F hEt
  k036_done abstract_centre_trace C D H M F L c s hH hSource hTarget hSym hBianchi

#print axioms colourSix036
#print axioms FrameFacts.centre_trace

end Knot036.Chart
