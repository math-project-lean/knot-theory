import SC24ShuffleAllPaths

/-! Literal top-form coefficients on all sixteen monotone product paths.
The original top wedge has its existing 0/1/2/3/4 definitions and signs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
open Set
open scoped BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
open Universal SC22R1

theorem coordinate_comp_evaluate (k : ℕ)
    (a : (IF01.Coordinates k) [⋀^Fin k]→L[ℝ] ℂ)
    (L : IF01.Coordinates 4 →L[ℝ] IF01.Coordinates k)
    (v : Fin k → IF01.Coordinates 4) :
    (a.compContinuousLinearMap L) v =
      (Matrix.det (fun i j => L (v i) j)) • a (Pi.basisFun ℝ (Fin k)) := by
  change a.toAlternatingMap (fun i => L (v i)) = _
  rw [IF02.complex_top_form_evaluation k (Pi.basisFun ℝ (Fin k)), Pi.basisFun_det]
  rfl

theorem zeroScalar_comp_evaluate
    (a : (IF01.Coordinates 0) [⋀^Fin 0]→L[ℝ] ℂ)
    (L : IF01.Coordinates 4 →L[ℝ] IF01.Coordinates 0) :
    SC03.nativeZeroScalar (a.compContinuousLinearMap L) = a (Pi.basisFun ℝ (Fin 0)) := by
  change a (fun i => L ((fun j : Fin 0 => Fin.elim0 j) i)) = _
  exact congrArg a (Subsingleton.elim _ _)

theorem pathRightN_empty : pathRightN 4 [] = ContinuousLinearMap.id ℝ (IF01.Coordinates 4) := by
  ext z i
  fin_cases i <;> norm_num [pathRightN,pathRightNLinear,horizontalBefore,Fin.sum_univ_succ]

theorem pathLeftN_full : pathLeftN 4 [0,1,2,3] = ContinuousLinearMap.id ℝ (IF01.Coordinates 4) := by
  ext z i
  fin_cases i <;> norm_num [pathLeftN,pathLeftNLinear,horizontalBefore,Fin.sum_univ_succ]

/-- Each path's original wedge coefficient is its literal shuffle sign
multiplying the product of the two original coordinate coefficients. -/
theorem all_path_wedge_coefficient (p : Fin 5) (i : Fin 16)
    (hp : (allSteps i).length = p.val)
    (a : (IF01.Coordinates p.val) [⋀^Fin p.val]→L[ℝ] ℂ)
    (b : (IF01.Coordinates (4-p.val)) [⋀^Fin (4-p.val)]→L[ℝ] ℂ) :
    topWedge p (a.compContinuousLinearMap (pathLeftN p.val (allSteps i)))
      (b.compContinuousLinearMap (pathRightN (4-p.val) (allSteps i)))
      (Pi.basisFun ℝ (Fin 4)) =
        shuffleSign (allSteps i) •
          (a (Pi.basisFun ℝ (Fin p.val)) * b (Pi.basisFun ℝ (Fin (4-p.val)))) := by
  fin_cases p
  · fin_cases i <;> norm_num [allSteps] at hp
    change SC03.complexWedge₀ 4 (a.compContinuousLinearMap (pathLeftN 0 []))
      (b.compContinuousLinearMap (pathRightN 4 [])) (Pi.basisFun ℝ (Fin 4)) = _
    rw [pathRightN_empty]
    change SC03.nativeZeroScalar (a.compContinuousLinearMap (pathLeftN 0 [])) *
      b (Pi.basisFun ℝ (Fin 4)) = _
    rw [zeroScalar_comp_evaluate]
    change a (Pi.basisFun ℝ (Fin 0)) * b (Pi.basisFun ℝ (Fin 4)) =
      shuffleSign [] • (a (Pi.basisFun ℝ (Fin 0)) * b (Pi.basisFun ℝ (Fin 4)))
    norm_num [shuffleSign]
  · change (IF01.Coordinates 3) [⋀^Fin 3]→L[ℝ] ℂ at b
    change SC03.complexWedge₁ 3
      (a.compContinuousLinearMap (pathLeftN 1 (allSteps i)))
      (b.compContinuousLinearMap (pathRightN 3 (allSteps i))) (Pi.basisFun ℝ (Fin 4)) =
        shuffleSign (allSteps i) • (a (Pi.basisFun ℝ (Fin 1)) * b (Pi.basisFun ℝ (Fin 3)))
    rw [SC03.complexWedge₁_apply]
    simp_rw [coordinate_comp_evaluate]
    fin_cases i <;> norm_num [allSteps] at hp
    all_goals
      norm_num [pathLeftN,pathRightN,pathLeftNLinear,pathRightNLinear,allSteps,
        horizontalBefore,shuffleSign,Matrix.det_fin_one,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · fin_cases i <;> norm_num [allSteps] at hp
    all_goals first
      | exact path_wedge_coefficient 0 a b
      | exact path_wedge_coefficient 1 a b
      | exact path_wedge_coefficient 2 a b
      | exact path_wedge_coefficient 3 a b
      | exact path_wedge_coefficient 4 a b
      | exact path_wedge_coefficient 5 a b
  · change (IF01.Coordinates 1) [⋀^Fin 1]→L[ℝ] ℂ at b
    change -SC03.complexWedge₁ 3
      (b.compContinuousLinearMap (pathRightN 1 (allSteps i)))
      (a.compContinuousLinearMap (pathLeftN 3 (allSteps i))) (Pi.basisFun ℝ (Fin 4)) =
        shuffleSign (allSteps i) • (a (Pi.basisFun ℝ (Fin 3)) * b (Pi.basisFun ℝ (Fin 1)))
    rw [SC03.complexWedge₁_apply]
    simp_rw [coordinate_comp_evaluate]
    fin_cases i <;> norm_num [allSteps] at hp
    all_goals
      norm_num [pathLeftN,pathRightN,pathLeftNLinear,pathRightNLinear,allSteps,
        horizontalBefore,shuffleSign,Matrix.det_fin_one,Matrix.det_fin_three,
        Fin.sum_univ_succ,Pi.basisFun_apply,Pi.single_apply,Fin.removeNth,Fin.succAbove,
        Complex.real_smul,zsmul_eq_mul] <;> ring
  · fin_cases i <;> norm_num [allSteps] at hp
    change SC03.complexWedge₀ 4 (b.compContinuousLinearMap (pathRightN 0 [0,1,2,3]))
      (a.compContinuousLinearMap (pathLeftN 4 [0,1,2,3])) (Pi.basisFun ℝ (Fin 4)) = _
    rw [pathLeftN_full]
    change SC03.nativeZeroScalar (b.compContinuousLinearMap (pathRightN 0 [0,1,2,3])) *
      a (Pi.basisFun ℝ (Fin 4)) = _
    rw [zeroScalar_comp_evaluate]
    change b (Pi.basisFun ℝ (Fin 0)) * a (Pi.basisFun ℝ (Fin 4)) =
      shuffleSign [0,1,2,3] • (a (Pi.basisFun ℝ (Fin 4)) * b (Pi.basisFun ℝ (Fin 0)))
    norm_num [shuffleSign]
    ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Euclidean
