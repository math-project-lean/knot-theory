import SheetOneForm036
import AxialDet036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open scoped BigOperators

namespace Knot036.Chart

open private planeFirst_apply from AxialDet036

def planeLast : Plane →L[ℝ] Axis2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 2 =>
      (EuclideanSpace.proj (Fin.natAdd 2 i) : Plane →L[ℝ] ℝ)))

theorem planeLast_apply (v : Plane) (i : Fin 2) :
    planeLast v i = v (Fin.natAdd 2 i) := rfl

theorem planeLast_right (u : Axis2) : planeLast (axisNorm u) = u := by
  apply PiLp.ext
  intro i
  change planeLast (axisNorm u) i = u i
  rw [planeLast_apply, axisNorm, join2_right]

theorem planeLast_base (u : Axis2) : planeLast (axisBase u) = 0 := by
  apply PiLp.ext
  intro i
  change planeLast (axisBase u) i = (0 : Axis2) i
  rw [planeLast_apply, axisBase, join2_right]

theorem planeFirst_norm (u : Axis2) : planeFirst (axisNorm u) = 0 := by
  apply PiLp.ext
  intro i
  change planeFirst (axisNorm u) i = (0 : Axis2) i
  rw [planeFirst_apply, axisNorm, join2_left]

def inclNorm : Axis2 →L[ℝ] Plane where
  toFun := axisNorm
  map_add' x y := by
    apply PiLp.ext
    intro i
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
    · intro j
      change join2 0 (x + y) (Fin.castAdd 2 j) = (join2 0 x + join2 0 y) (Fin.castAdd 2 j)
      simp only [PiLp.add_apply, join2_left, PiLp.zero_apply, add_zero]
    · intro j
      change join2 0 (x + y) (Fin.natAdd 2 j) = (join2 0 x + join2 0 y) (Fin.natAdd 2 j)
      simp only [PiLp.add_apply, join2_right]
  map_smul' a x := by
    apply PiLp.ext
    intro i
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
    · intro j
      change join2 0 (a • x) (Fin.castAdd 2 j) = (a • join2 0 x) (Fin.castAdd 2 j)
      simp only [PiLp.smul_apply, join2_left, PiLp.zero_apply, smul_zero]
    · intro j
      change join2 0 (a • x) (Fin.natAdd 2 j) = (a • join2 0 x) (Fin.natAdd 2 j)
      simp only [PiLp.smul_apply, join2_right]
  cont := axisNorm_continuous

theorem inclNorm_unit (k : Fin 2) :
    inclNorm ((EuclideanSpace.basisFun (Fin 2) ℝ) k) = unit (Fin.natAdd 2 k) := by
  apply PiLp.ext
  intro i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    change join2 0 ((EuclideanSpace.basisFun (Fin 2) ℝ) k) (Fin.castAdd 2 j) =
      EuclideanSpace.single (Fin.natAdd 2 k) (1 : ℝ) (Fin.castAdd 2 j)
    have hne : Fin.castAdd 2 j ≠ Fin.natAdd 2 k := by
      intro h
      have hv : j.val = 2 + k.val := congrArg (fun i : Fin 4 => i.val) h
      omega
    rw [join2_left, PiLp.zero_apply, EuclideanSpace.single_apply, if_neg hne]
  · intro j
    change join2 0 ((EuclideanSpace.basisFun (Fin 2) ℝ) k) (Fin.natAdd 2 j) =
      EuclideanSpace.single (Fin.natAdd 2 k) (1 : ℝ) (Fin.natAdd 2 j)
    rw [join2_right, EuclideanSpace.basisFun_apply]
    rw [EuclideanSpace.single_apply k (1 : ℝ) j,
      EuclideanSpace.single_apply (Fin.natAdd 2 k) (1 : ℝ) (Fin.natAdd 2 j)]
    by_cases hj : j = k
    · subst j
      rw [if_pos rfl, if_pos rfl]
    · have hne : Fin.natAdd 2 j ≠ Fin.natAdd 2 k := by
        intro h
        have hv : 2 + j.val = 2 + k.val := congrArg (fun i : Fin 4 => i.val) h
        exact hj (Fin.ext (by omega))
      rw [if_neg hj, if_neg hne]

theorem lastFirst_sum (v : Plane) : axisBase (planeFirst v) + axisNorm (planeLast v) = v := by
  apply PiLp.ext
  intro i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i
  · intro j
    change (axisBase (planeFirst v) + axisNorm (planeLast v)) (Fin.castAdd 2 j) =
      v (Fin.castAdd 2 j)
    simp only [axisBase, axisNorm, PiLp.add_apply, join2_left, PiLp.zero_apply,
      add_zero, planeFirst_apply]
  · intro j
    change (axisBase (planeFirst v) + axisNorm (planeLast v)) (Fin.natAdd 2 j) =
      v (Fin.natAdd 2 j)
    simp only [axisBase, axisNorm, PiLp.add_apply, join2_right, PiLp.zero_apply,
      zero_add, planeLast_apply]

def firstBlock (M : TangentMat) : Axis2 →L[ℝ] Axis2 := planeFirst.comp (M.comp inclAxis)

def lastBlock (M : TangentMat) : Axis2 →L[ℝ] Axis2 := planeLast.comp (M.comp inclNorm)

theorem frame_blocks (R : Frame4) (a : ℝ) (h : axisFrame R a) (v : Axis2) :
    R (axisBase v) = axisBase (firstBlock R.toContinuousLinearMap v) ∧
      R (axisNorm v) = axisNorm (a • v) := by
  obtain ⟨_, h₂, h₃, h₀₂, h₀₃, h₁₂, h₁₃⟩ := h
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hSum : (∑ j : Fin 2, v j • e j) = v := by
    simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr v
  let L := planeLast.comp (R.toContinuousLinearMap.comp inclAxis)
  have hL (j : Fin 2) : L (e j) = 0 := by
    change planeLast (R (inclAxis (e j))) = 0
    rw [inclAxis_unit]
    apply PiLp.ext
    intro k
    change planeLast (R (unit (Fin.castAdd 2 j))) k = (0 : Axis2) k
    rw [planeLast_apply, PiLp.zero_apply]
    fin_cases j <;> fin_cases k
    · exact h₀₂
    · exact h₀₃
    · exact h₁₂
    · exact h₁₃
  have hTang : planeLast (R (axisBase v)) = 0 := by
    change L v = 0
    rw [← hSum]
    simp only [map_sum, map_smul, hL, smul_zero, Finset.sum_const_zero]
  constructor
  · have hz : axisNorm (0 : Axis2) = 0 := map_zero inclNorm
    have hv := (lastFirst_sum (R (axisBase v))).symm
    rw [hTang, hz, add_zero] at hv
    exact hv
  · let N := R.toContinuousLinearMap.comp inclNorm
    have hN (j : Fin 2) : N (e j) = (a • inclNorm) (e j) := by
      change R (inclNorm (e j)) = a • inclNorm (e j)
      rw [inclNorm_unit]
      fin_cases j
      · exact h₂
      · exact h₃
    change N v = inclNorm (a • v)
    rw [map_smul]
    change N v = (a • inclNorm) v
    rw [← hSum]
    simp only [map_sum, map_smul, hN]

theorem frame_first_det (R : Frame4) :
    (firstBlock R.toContinuousLinearMap).det = axisDet R := by
  rw [firstBlock, planeFirst_det]
  simp only [ContinuousLinearMap.comp_apply, inclAxis_unit] <;> rfl

#print axioms planeLast
#print axioms planeLast_apply
#print axioms planeLast_right
#print axioms planeLast_base
#print axioms planeFirst_norm
#print axioms inclNorm
#print axioms inclNorm_unit
#print axioms lastFirst_sum
#print axioms firstBlock
#print axioms lastBlock
#print axioms frame_blocks
#print axioms frame_first_det

end Knot036.Chart
