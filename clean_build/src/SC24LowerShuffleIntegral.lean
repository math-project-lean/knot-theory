import SC24LowerShufflePaths
import SC24ShuffleAllIntegral

/-! Exact original lower wedge coefficients and all nine lower product
integrals. The finite determinant computations retain every shuffle sign. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
open Set MeasureTheory
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
open Universal SC22R1

theorem coordinate_comp_evaluateDim (m k : ℕ)
    (a : (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (L : IF01.Coordinates m →L[ℝ] IF01.Coordinates k)
    (v : Fin k → IF01.Coordinates m) :
    (a.compContinuousLinearMap L) v =
      (Matrix.det (fun i j => L (v i) j)) • a (Pi.basisFun ℝ (Fin k)) := by
  change a.toAlternatingMap (fun i => L (v i)) = _
  rw [IF02.complex_top_form_evaluation k (Pi.basisFun ℝ (Fin k)), Pi.basisFun_det]
  rfl

theorem zeroScalar_comp_evaluateDim (m : ℕ)
    (a : (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ)
    (L : IF01.Coordinates m →L[ℝ] IF01.Coordinates 0) :
    SC03.nativeZeroScalar (a.compContinuousLinearMap L) = a (Pi.basisFun ℝ (Fin 0)) := by
  change a (fun i => L ((fun j : Fin 0 => Fin.elim0 j) i)) = _
  exact congrArg a (Subsingleton.elim _ _)

theorem lower_path_wedge_coefficient (s : LowerSplit) (i : Fin (2^s.degree))
    (hp : (lowerSteps s i).length = s.left)
    (a : (IF01.Coordinates s.left) [⋀^Fin s.left]→L[ℝ] ℂ)
    (b : (IF01.Coordinates s.right) [⋀^Fin s.right]→L[ℝ] ℂ) :
    lowerWedge s
      (a.compContinuousLinearMap (pathLeftDim s.degree s.left (lowerSteps s i)))
      (b.compContinuousLinearMap (pathRightDim s.degree s.right (lowerSteps s i)))
      (Pi.basisFun ℝ (Fin s.degree)) =
      shuffleSign (lowerSteps s i) •
        (a (Pi.basisFun ℝ (Fin s.left)) * b (Pi.basisFun ℝ (Fin s.right))) := by
  cases s
  · change (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ at a
    change (IF01.Coordinates 1) [⋀^Fin 1]→L[ℝ] ℂ at b
    change SC03.nativeZeroScalar (a.compContinuousLinearMap (pathLeftDim 1 0 (lowerSteps .s01 i))) * (b.compContinuousLinearMap (pathRightDim 1 1 (lowerSteps .s01 i))) (Pi.basisFun ℝ (Fin 1)) = shuffleSign (lowerSteps .s01 i) • (a (Pi.basisFun ℝ (Fin 0)) * b (Pi.basisFun ℝ (Fin 1)))
    rw [zeroScalar_comp_evaluateDim, coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · change (IF01.Coordinates 1) [⋀^Fin 1]→L[ℝ] ℂ at a
    change (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ at b
    change SC03.nativeZeroScalar (b.compContinuousLinearMap (pathRightDim 1 0 (lowerSteps .s10 i))) * (a.compContinuousLinearMap (pathLeftDim 1 1 (lowerSteps .s10 i))) (Pi.basisFun ℝ (Fin 1)) = shuffleSign (lowerSteps .s10 i) • (a (Pi.basisFun ℝ (Fin 1)) * b (Pi.basisFun ℝ (Fin 0)))
    rw [zeroScalar_comp_evaluateDim, coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · change (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ at a
    change (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ at b
    change SC03.nativeZeroScalar (a.compContinuousLinearMap (pathLeftDim 2 0 (lowerSteps .s02 i))) * (b.compContinuousLinearMap (pathRightDim 2 2 (lowerSteps .s02 i))) (Pi.basisFun ℝ (Fin 2)) = shuffleSign (lowerSteps .s02 i) • (a (Pi.basisFun ℝ (Fin 0)) * b (Pi.basisFun ℝ (Fin 2)))
    rw [zeroScalar_comp_evaluateDim, coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · change (IF01.Coordinates 1) [⋀^Fin 1]→L[ℝ] ℂ at a
    change (IF01.Coordinates 1) [⋀^Fin 1]→L[ℝ] ℂ at b
    change SC03.complexWedge₁ 1 (a.compContinuousLinearMap (pathLeftDim 2 1 (lowerSteps .s11 i))) (b.compContinuousLinearMap (pathRightDim 2 1 (lowerSteps .s11 i))) (Pi.basisFun ℝ (Fin 2)) = shuffleSign (lowerSteps .s11 i) • (a (Pi.basisFun ℝ (Fin 1)) * b (Pi.basisFun ℝ (Fin 1)))
    rw [SC03.complexWedge₁_apply]
    simp_rw [coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · change (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ at a
    change (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ at b
    change SC03.nativeZeroScalar (b.compContinuousLinearMap (pathRightDim 2 0 (lowerSteps .s20 i))) * (a.compContinuousLinearMap (pathLeftDim 2 2 (lowerSteps .s20 i))) (Pi.basisFun ℝ (Fin 2)) = shuffleSign (lowerSteps .s20 i) • (a (Pi.basisFun ℝ (Fin 2)) * b (Pi.basisFun ℝ (Fin 0)))
    rw [zeroScalar_comp_evaluateDim, coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · change (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ at a
    change (IF01.Coordinates 3) [⋀^Fin 3]→L[ℝ] ℂ at b
    change SC03.nativeZeroScalar (a.compContinuousLinearMap (pathLeftDim 3 0 (lowerSteps .s03 i))) * (b.compContinuousLinearMap (pathRightDim 3 3 (lowerSteps .s03 i))) (Pi.basisFun ℝ (Fin 3)) = shuffleSign (lowerSteps .s03 i) • (a (Pi.basisFun ℝ (Fin 0)) * b (Pi.basisFun ℝ (Fin 3)))
    rw [zeroScalar_comp_evaluateDim, coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · change (IF01.Coordinates 1) [⋀^Fin 1]→L[ℝ] ℂ at a
    change (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ at b
    change SC03.complexWedge₁ 2 (a.compContinuousLinearMap (pathLeftDim 3 1 (lowerSteps .s12 i))) (b.compContinuousLinearMap (pathRightDim 3 2 (lowerSteps .s12 i))) (Pi.basisFun ℝ (Fin 3)) = shuffleSign (lowerSteps .s12 i) • (a (Pi.basisFun ℝ (Fin 1)) * b (Pi.basisFun ℝ (Fin 2)))
    rw [SC03.complexWedge₁_apply]
    simp_rw [coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · change (IF01.Coordinates 2) [⋀^Fin 2]→L[ℝ] ℂ at a
    change (IF01.Coordinates 1) [⋀^Fin 1]→L[ℝ] ℂ at b
    change SC03.complexWedge₁ 2 (b.compContinuousLinearMap (pathRightDim 3 1 (lowerSteps .s21 i))) (a.compContinuousLinearMap (pathLeftDim 3 2 (lowerSteps .s21 i))) (Pi.basisFun ℝ (Fin 3)) = shuffleSign (lowerSteps .s21 i) • (a (Pi.basisFun ℝ (Fin 2)) * b (Pi.basisFun ℝ (Fin 1)))
    rw [SC03.complexWedge₁_apply]
    simp_rw [coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · change (IF01.Coordinates 3) [⋀^Fin 3]→L[ℝ] ℂ at a
    change (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ at b
    change SC03.nativeZeroScalar (b.compContinuousLinearMap (pathRightDim 3 0 (lowerSteps .s30 i))) * (a.compContinuousLinearMap (pathLeftDim 3 3 (lowerSteps .s30 i))) (Pi.basisFun ℝ (Fin 3)) = shuffleSign (lowerSteps .s30 i) • (a (Pi.basisFun ℝ (Fin 3)) * b (Pi.basisFun ℝ (Fin 0)))
    rw [zeroScalar_comp_evaluateDim, coordinate_comp_evaluateDim]
    fin_cases i <;> norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left] at hp
    all_goals
      norm_num [pathLeftDim,pathRightDim,pathLeftDimLinear,pathRightDimLinear,
        lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,LowerSplit.left,LowerSplit.right,
        LowerSplit.degree,LowerSplit.pred,horizontalBefore,shuffleSign,
        Matrix.det_fin_one,Matrix.det_fin_two,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring

theorem lower_path_form_signed_integral (s : LowerSplit) (i : Fin (2^s.degree))
    (hp : (lowerSteps s i).length = s.left)
    (a : IF01.Coordinates s.left → (IF01.Coordinates s.left) [⋀^Fin s.left]→L[ℝ] ℂ)
    (b : IF01.Coordinates s.right → (IF01.Coordinates s.right) [⋀^Fin s.right]→L[ℝ] ℂ) :
    shuffleSign (lowerSteps s i) • coefficientIntegral s.degree (pathLowForm s a b (lowerSteps s i)) =
      ∫ z in IF01.coordinateSimplex s.degree,
        a (pathLeftDim s.degree s.left (lowerSteps s i) z) (Pi.basisFun ℝ (Fin s.left)) *
          b (pathRightDim s.degree s.right (lowerSteps s i) z) (Pi.basisFun ℝ (Fin s.right)) := by
  unfold coefficientIntegral
  simp only [zsmul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  change _ * lowerWedge s _ _ _ = _
  rw [lower_path_wedge_coefficient s i hp]
  cases s <;> fin_cases i <;>
    norm_num [lowerSteps,lowerSteps1,lowerSteps2,lowerSteps3,shuffleSign,zsmul_eq_mul]

/-- Exact filtered original subsets and the exact native lower wedge,
for all nine positive lower-total degree splits. -/
theorem original_subset_forms_shuffle_integral_lower (s : LowerSplit)
    (a : IF01.Coordinates s.left → (IF01.Coordinates s.left) [⋀^Fin s.left]→L[ℝ] ℂ)
    (b : IF01.Coordinates s.right → (IF01.Coordinates s.right) [⋀^Fin s.right]→L[ℝ] ℂ)
    (ha : ContinuousOn a (IF01.coordinateSimplex s.left))
    (hb : ContinuousOn b (IF01.coordinateSimplex s.right)) :
    (((subsets s.degree).filter (fun A => A.length = s.left)).map (fun A =>
      shuffleSign A • coefficientIntegral s.degree (pathLowForm s a b A))).sum =
      coefficientIntegral s.left a * coefficientIntegral s.right b := by
  calc
    _ = ∑ i ∈ lowerSelected s,
        shuffleSign (lowerSteps s i) • coefficientIntegral s.degree (pathLowForm s a b (lowerSteps s i)) := by
      rw [lowerSteps_list, list_filtered_sum, List.map_ofFn, List.sum_ofFn]
      rw [lowerSelected, Finset.sum_filter]
      rfl
    _ = ∑ i ∈ lowerSelected s, ∫ z in IF01.coordinateSimplex s.degree,
        a (pathLeftDim s.degree s.left (lowerSteps s i) z) (Pi.basisFun ℝ (Fin s.left)) *
          b (pathRightDim s.degree s.right (lowerSteps s i) z) (Pi.basisFun ℝ (Fin s.right)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact lower_path_form_signed_integral s i (Finset.mem_filter.mp hi).2 a b
    _ = _ := lower_path_scalar_integral_on s _ _ (ha.eval_const _) (hb.eval_const _)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
