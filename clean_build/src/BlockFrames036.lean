import SpinTransition036
import AreaCurl036
import AxisBlocks036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


theorem last_frame (S : Frame4) (b : ℝ) (hb : axisFrame S b) (v : Plane) :
    planeLast (S v) = b • planeLast v := by
  calc
    _ = planeLast (S (axisBase (planeFirst v) + axisNorm (planeLast v))) :=
      congrArg (fun w => planeLast (S w)) (lastFirst_sum v).symm
    _ = _ := by
      rw [map_add, (frame_blocks S b hb _).1, (frame_blocks S b hb _).2, map_add,
        planeLast_base,planeLast_right,zero_add]

theorem frame_conjugation (R S : Frame4) (D M : TangentMat) (P : Axis2 →L[ℝ] Axis2)
    (a b : ℝ) (ha : axisFrame R a) (hb : axisFrame S b)
    (he : ∀ v, S (M v) = D (R v)) (hP : ∀ v, D (axisBase v) = axisBase (P v)) :
    (∀ v, M (axisBase v) = axisBase (firstBlock M v)) ∧
    (firstBlock S.toContinuousLinearMap).comp (firstBlock M) =
      P.comp (firstBlock R.toContinuousLinearMap) := by
  have h (v : Axis2) : S (M (axisBase v)) = axisBase (P (firstBlock R.toContinuousLinearMap v)) := by
    rw [he,(frame_blocks R a ha _).1,hP]
  have ht (v : Axis2) : M (axisBase v) = axisBase (firstBlock M v) := by
    have hz := congrArg planeLast (h v)
    rw [last_frame S b hb,planeLast_base] at hz
    have hn := (smul_eq_zero.mp hz).resolve_left hb.1.ne'
    have hv := (lastFirst_sum (M (axisBase v))).symm
    rw [hn,show axisNorm 0 = 0 from map_zero inclNorm,add_zero] at hv
    exact hv
  refine ⟨ht,?_⟩
  ext v : 1
  have hv := h v
  rw [ht,(frame_blocks S b hb _).1] at hv
  apply_fun planeFirst at hv
  rw [planeFirst_left,planeFirst_left] at hv
  exact hv

theorem frame_ortho (R S : Frame4) (D M : TangentMat)
    (G H : Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (he : ∀ v, S (M v) = D (R v))
    (hR : ∀ v w, G (R v) (R w) = inner ℝ v w)
    (hS : ∀ v w, H (S v) (S w) = inner ℝ v w)
    (hD : ∀ v w, H (D v) (D w) = G v w)
    (r : 0 < R.toLinearMap.det) (s : 0 < S.toLinearMap.det) (d : 0 < D.det) :
    (∀ v w, inner ℝ (M v) (M w) = inner ℝ v w) ∧ 0 < M.det := by
  constructor
  · intro v w
    rw [← hS,he,he,hD,hR]
  · have heq : S.toLinearMap.comp M.toLinearMap = D.toLinearMap.comp R.toLinearMap :=
      LinearMap.ext he
    have h := congrArg LinearMap.det heq
    rw [LinearMap.det_comp, LinearMap.det_comp] at h
    have h₀ : 0 < S.toLinearMap.det * M.toLinearMap.det := h.symm ▸ mul_pos d r
    exact pos_of_mul_pos_right h₀ s.le

theorem sign_block (R S : Frame4) (M : TangentMat) (P : Axis2 →L[ℝ] Axis2)
    (hR : 0 < axisDet R) (hS : 0 < axisDet S)
    (hA : (firstBlock S.toContinuousLinearMap).comp (firstBlock M) =
      P.comp (firstBlock R.toContinuousLinearMap))
    (hi : (firstBlock M).det * (firstBlock M).det = 1) :
    P.det ≠ 0 ∧ (firstBlock M).det * P.det = |P.det| := by
  have h₀ := congrArg (fun L : Axis2 →L[ℝ] Axis2 => L.toLinearMap.det) hA
  have hl : (firstBlock S.toContinuousLinearMap).det * (firstBlock M).det =
      P.det * (firstBlock R.toContinuousLinearMap).det :=
    (LinearMap.det_comp _ _).symm.trans (h₀.trans (LinearMap.det_comp _ _))
  rw [frame_first_det,frame_first_det] at hl
  have hp : 0 < (firstBlock M).det * P.det := by
    apply pos_of_mul_pos_left _ hR.le
    rw [mul_assoc,←hl,mul_left_comm,hi,mul_one]
    exact hS
  have hs : |(firstBlock M).det| = 1 := by
    have hsq : |(firstBlock M).det| ^ 2 = 1 := by rw [sq_abs,pow_two,hi]
    nlinarith [abs_nonneg ((firstBlock M).det)]
  exact ⟨(mul_ne_zero_iff.mp hp.ne').2,by
    calc
      _ = |(firstBlock M).det * P.det| := (abs_of_pos hp).symm
      _ = _ := by rw [abs_mul,hs,one_mul]⟩
#print axioms last_frame
#print axioms frame_conjugation
#print axioms frame_ortho
#print axioms sign_block
end Knot036.Chart
end
