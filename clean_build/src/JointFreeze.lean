import FreezeChart
import MatrixSquare

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1750000

open Set
open Topology
open scoped ContDiff BigOperators

namespace Knot036.Chart

local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)
local notation "d" l:arg => EuclideanSpace.single l (1 : ℝ)

private theorem affine_frame_smooth (V W : Set Plane) (R : Plane → Frame4)
    (hR : ContDiffOn ℝ ∞ (fun y => (R y).toContinuousLinearMap) V) :
    ContDiffOn ℝ ∞ (fun p : Plane × Plane => p.1 + R p.1 p.2) (V ×ˢ W) := by
  have hField : ContDiffOn ℝ ∞ (fun p : Plane × Plane => (R p.1).toContinuousLinearMap)
      (V ×ˢ W) := hR.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact contDiff_fst.contDiffOn.add (hField.clm_apply contDiff_snd.contDiffOn)

theorem changeA_joint_smooth (U V W : Set Plane) (R : Plane → Frame4) (A : FirstMatrix)
    (hR : ContDiffOn ℝ ∞ (fun y => (R y).toContinuousLinearMap) V)
    (hr : ContDiffOn ℝ ∞ (fun y => (R y).symm.toContinuousLinearMap) V)
    (hmap : ∀ y ∈ V, ∀ x ∈ W, y + R y x ∈ U)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Plane × Plane => changeA A (R p.1) p.1 j p.2) (V ×ˢ W) := by
  have hMove := affine_frame_smooth V W R hR
  have hInverse : ContDiffOn ℝ ∞ (fun p : Plane × Plane => (R p.1).symm.toContinuousLinearMap)
      (V ×ˢ W) := hr.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  unfold changeA
  refine ContDiffOn.sum (fun i _ => ?_)
  have hCoord : ContDiffOn ℝ ∞ (fun p : Plane × Plane => (R p.1).symm (e i) j) (V ×ˢ W) :=
    (EuclideanSpace.proj j : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hInverse.clm_apply contDiffOn_const)
  have hAt : ContDiffOn ℝ ∞ (fun p : Plane × Plane => A i (p.1 + R p.1 p.2)) (V ×ˢ W) :=
    (hA i).comp hMove (fun p hp => hmap p.1 hp.1 p.2 hp.2)
  exact hCoord.smul hAt

theorem changeB_joint_smooth (U V W : Set Plane) (R : Plane → Frame4) (B : ZeroMatrix)
    (hR : ContDiffOn ℝ ∞ (fun y => (R y).toContinuousLinearMap) V)
    (hmap : ∀ y ∈ V, ∀ x ∈ W, y + R y x ∈ U)
    (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun p : Plane × Plane => changeB B (R p.1) p.1 p.2) (V ×ˢ W) :=
  hB.comp (affine_frame_smooth V W R hR) (fun p hp => hmap p.1 hp.1 p.2 hp.2)

private theorem spatial_fderiv_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (V W : Set Plane) (hv : IsOpen V) (hw : IsOpen W) (f : Plane → Plane → Z)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (V ×ˢ W)) (u : Plane) :
    ContDiffOn ℝ ∞ (fun p : Plane × Plane => fderiv ℝ (f p.1) p.2 u) (V ×ˢ W) := by
  let J : Plane →L[ℝ] Plane × Plane := ContinuousLinearMap.inr ℝ Plane Plane
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry f)) (V ×ˢ W) := by
    intro p hp
    exact ((hf.contDiffAt ((hv.prod hw).mem_nhds hp)).fderiv_right (by simp)).contDiffWithinAt
  apply (hD.clm_apply (contDiffOn_const (c := J u))).congr
  intro p hp
  have hIncl : HasFDerivAt (fun x : Plane => (p.1, x)) J p.2 :=
    hasFDerivAt_prodMk_right p.1 p.2
  have hAt := (hf.contDiffAt ((hv.prod hw).mem_nhds hp)).differentiableAt (by simp)
  have hSlice : HasFDerivAt (f p.1)
      ((fderiv ℝ (Function.uncurry f) p).comp J) p.2 :=
    by
      have hh := HasFDerivAt.comp p.2 (show HasFDerivAt (Function.uncurry f) _ ((fun x : Plane => (p.1,x)) p.2) from hAt.hasFDerivAt) hIncl
      exact hh
  exact congrArg (fun D : Plane →L[ℝ] Z => D u) hSlice.fderiv

private theorem fibre_coordinate_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T : Set P} {f : P → Fibre} (hf : ContDiffOn ℝ ∞ f T) (i : Fin 12) :
    ContDiffOn ℝ ∞ (fun p => f p i) T :=
  (EuclideanSpace.proj i : Fibre →L[ℝ] ℝ).contDiff.comp_contDiffOn hf


theorem joint_freeze (U V : Set Plane) (W : Set Rect) (R : Plane → Frame4)
    (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (hu : IsOpen U) (hv : IsOpen V) (hw : IsOpen W)
    (hR : ContDiffOn ℝ ∞ (fun y => (R y).toContinuousLinearMap) V)
    (hr : ContDiffOn ℝ ∞ (fun y => (R y).symm.toContinuousLinearMap) V)
    (hmap : ∀ y ∈ V, ∀ x ∈ W, y + R y (WithLp.toLp 2 x) ∈ U)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (hB : ContDiffOn ℝ ∞ B U)
    (ha : ∀ j, ContDiffOn ℝ ∞ (a j) U) (hb : ContDiffOn ℝ ∞ b U) :
    let AN := fun y => changeA A (R y) y
    let BN := fun y => changeB B (R y) y
    let an := fun y => changeA a (R y) y
    let bn := fun y => changeB b (R y) y
    (∀ i l j k, ContDiffOn ℝ ∞
      (fun p : Plane × Rect => sqTwo (AN p.1) (an p.1) i l j k (WithLp.toLp 2 p.2)) (V ×ˢ W)) ∧
    (∀ i l k, ContDiffOn ℝ ∞
      (fun p : Plane × Rect => sqOne (AN p.1) (BN p.1) (an p.1) (bn p.1) i l k
        (WithLp.toLp 2 p.2)) (V ×ˢ W)) ∧
    (∀ i l, ContDiffOn ℝ ∞
      (fun p : Plane × Rect => sqZero (AN p.1) (BN p.1) (bn p.1) i l (WithLp.toLp 2 p.2)) (V ×ˢ W)) := by
  dsimp only
  let C : Plane ≃L[ℝ] Rect := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let Wp : Set Plane := C ⁻¹' W
  let AN := fun y => changeA A (R y) y
  let BN := fun y => changeB B (R y) y
  let an := fun y => changeA a (R y) y
  let bn := fun y => changeB b (R y) y
  have hWp : IsOpen Wp := hw.preimage C.continuous
  have hPlaneMap (y : Plane) (hy : y ∈ V) (x : Plane) (hx : x ∈ Wp) : y + R y x ∈ U := by
    have h := hmap y hy (C x) hx
    have hRound : (WithLp.toLp 2 (C x) : Plane) = x := C.symm_apply_apply x
    rwa [hRound] at h
  have hAN (j : Fin 4) :
      ContDiffOn ℝ ∞ (fun p : Plane × Plane => AN p.1 j p.2) (V ×ˢ Wp) :=
    changeA_joint_smooth U V Wp R A hR hr hPlaneMap hA j
  have hBN : ContDiffOn ℝ ∞ (fun p : Plane × Plane => BN p.1 p.2) (V ×ˢ Wp) :=
    changeB_joint_smooth U V Wp R B hR hPlaneMap hB
  have han (j : Fin 4) :
      ContDiffOn ℝ ∞ (fun p : Plane × Plane => an p.1 j p.2) (V ×ˢ Wp) :=
    changeA_joint_smooth U V Wp R a hR hr hPlaneMap ha j
  have hbn : ContDiffOn ℝ ∞ (fun p : Plane × Plane => bn p.1 p.2) (V ×ˢ Wp) :=
    changeB_joint_smooth U V Wp R b hR hPlaneMap hb
  have hda (k j : Fin 4) :
      ContDiffOn ℝ ∞ (fun p : Plane × Plane => fderiv ℝ (an p.1 k) p.2 (e j)) (V ×ˢ Wp) :=
    spatial_fderiv_smooth V Wp hv hWp (fun y x => an y k x) (han k) (e j)
  have hdb (j : Fin 4) :
      ContDiffOn ℝ ∞ (fun p : Plane × Plane => fderiv ℝ (bn p.1) p.2 (e j)) (V ×ˢ Wp) :=
    spatial_fderiv_smooth V Wp hv hWp bn hbn (e j)
  have hTwo (i l : Fin 12) (j k : Fin 4) :
      ContDiffOn ℝ ∞ (fun p : Plane × Plane => sqTwo (AN p.1) (an p.1) i l j k p.2) (V ×ˢ Wp) := by
    have hTerm (r s : Fin 4) : ContDiffOn ℝ ∞
        (fun p : Plane × Plane => (AN p.1 r p.2 (an p.1 s p.2 (d l))) i) (V ×ˢ Wp) :=
      fibre_coordinate_smooth ((hAN r).clm_apply ((han s).clm_apply contDiffOn_const)) i
    exact (((hTerm j k).add (hTerm k j)).neg.div_const 2).sub contDiffOn_const
  have hOne (i l : Fin 12) (k : Fin 4) :
      ContDiffOn ℝ ∞ (fun p : Plane × Plane => sqOne (AN p.1) (BN p.1) (an p.1) (bn p.1) i l k p.2)
        (V ×ˢ Wp) := by
    unfold sqOne
    apply fibre_coordinate_smooth _ i
    refine ((hBN.clm_apply ((han k).clm_apply contDiffOn_const)).add
      ((hAN k).clm_apply (hbn.clm_apply contDiffOn_const))).add (ContDiffOn.sum (fun j _ => ?_))
    exact (hAN j).clm_apply ((hda k j).clm_apply contDiffOn_const)
  have hZero (i l : Fin 12) :
      ContDiffOn ℝ ∞ (fun p : Plane × Plane => sqZero (AN p.1) (BN p.1) (bn p.1) i l p.2)
        (V ×ˢ Wp) := by
    unfold sqZero
    apply fibre_coordinate_smooth _ i
    refine (hBN.clm_apply (hbn.clm_apply contDiffOn_const)).add (ContDiffOn.sum (fun j _ => ?_))
    exact (hAN j).clm_apply ((hdb j).clm_apply contDiffOn_const)
  let χ := fun p : Plane × Rect => (p.1, C.symm p.2)
  have hχ : ContDiff ℝ ∞ χ :=
    contDiff_fst.prodMk (C.symm.toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hMaps : MapsTo χ (V ×ˢ W) (V ×ˢ Wp) := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    change C (C.symm p.2) ∈ W
    rw [C.apply_symm_apply]
    exact hp.2
  have hTransfer (f : Plane × Plane → ℝ) (hf : ContDiffOn ℝ ∞ f (V ×ˢ Wp)) :
      ContDiffOn ℝ ∞ (fun p : Plane × Rect => f (p.1,WithLp.toLp 2 p.2)) (V ×ˢ W) := by
    have hh := hf.comp hχ.contDiffOn hMaps
    exact hh
  refine ⟨?_,?_,?_⟩
  · intro i l j k
    have hh := hTransfer _ (hTwo i l j k)
    exact hh
  · intro i l k
    have hh := hTransfer _ (hOne i l k)
    exact hh
  · intro i l
    have hh := hTransfer _ (hZero i l)
    exact hh

#print axioms changeA_joint_smooth
#print axioms changeB_joint_smooth
#print axioms joint_freeze

end Knot036.Chart
end
