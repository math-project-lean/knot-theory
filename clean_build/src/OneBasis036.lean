import FormFace036
import CapFrames036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Knot036.Chart
open Set
open scoped ContDiff BigOperators Matrix RealInnerProductSpace

/-- A one-form is determined by its values on the vectors of an invertible frame. -/
theorem one_basis_zero (R : Frame4) (a : PE 1)
    (h : ∀ i, a ![frameVector R i] = 0) : a = 0 := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map R.toLinearEquiv
  have hFrame (i : Fin 4) : e i = frameVector R i := by
    simp only [e, frameVector, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, unit, ContinuousLinearEquiv.coe_toLinearEquiv]
  let equiv := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane)
    (F := ℂ) (0 : Fin 1)
  let linear := equiv.symm a
  have hRead (v : Plane) : linear v = a ![v] :=
    congrArg (fun Q : PE 1 ↦ Q ![v]) (equiv.apply_symm_apply a)
  have hLinear : linear = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change linear v = 0
    calc
      linear v = linear (∑ i, e.repr v i • e i) :=
        congrArg linear (e.sum_repr v).symm
      _ = 0 := by simp only [map_sum, map_smul]; simp [hRead,hFrame,h]
  calc
    a = equiv linear := (equiv.apply_symm_apply a).symm
    _ = 0 := by rw [hLinear, map_zero]

/-- An invertible frame detects a zero one-form through the sum of its squared values. -/
theorem one_sq_zero (R : Frame4) (a : PE 1)
    (h : (∑ i, ‖a ![frameVector R i]‖ ^ 2) = 0) : a = 0 := by
  apply one_basis_zero R a
  intro i
  have hi : ‖a ![frameVector R i]‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp h i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

/-- The pairing of one-form coefficients in a moving smooth frame is continuous. -/
theorem one_sq_cont {U : Set Plane} (R : Plane → Frame4)
    (hR : ContDiffOn ℝ ∞ (frameMap R) U) (a b : Plane → PE 1)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContinuousOn (fun z ↦ ∑ i,
      inner ℝ (a z ![frameVector (R z) i]) (b z ![frameVector (R z) i])) U := by
  let equiv := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Plane)
    (F := ℂ) (0 : Fin 1)
  let L : PE 1 →L[ℝ] (Plane →L[ℝ] ℂ) :=
    equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hFrame (i : Fin 4) : ContinuousOn (fun z ↦ frameVector (R z) i) U := by
    change ContinuousOn (fun z ↦ frameMap R z (unit i)) U
    exact hR.continuousOn.eval_const _
  have hValue (c : Plane → PE 1) (hc : ContDiffOn ℝ ∞ c U) (i : Fin 4) :
      ContinuousOn (fun z ↦ c z ![frameVector (R z) i]) U := by
    have hLinear : ContinuousOn (fun z ↦ L (c z)) U :=
      L.continuous.comp_continuousOn hc.continuousOn
    refine (hLinear.clm_apply (hFrame i)).congr (fun z _ ↦ ?_)
    exact (congrArg (fun Q : PE 1 ↦ Q ![frameVector (R z) i])
      (equiv.apply_symm_apply (c z))).symm
  exact continuousOn_finsetSum _ (fun i _ ↦ (hValue a ha i).inner (𝕜 := ℝ) (hValue b hb i))

#print axioms one_basis_zero
#print axioms one_sq_zero
#print axioms one_sq_cont

end Knot036.Tail
