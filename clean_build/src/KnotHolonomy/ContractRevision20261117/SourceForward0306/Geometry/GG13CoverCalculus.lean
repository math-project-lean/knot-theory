import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13

/-- Internal calculus leaf; hB and hf are supplied by the SAME original
selected coefficient and actual local lift, not added SOURCE assumptions. -/
theorem actualCoverDirection_derivative
    (B : ActualCoverCoefficients) (f : Model 4 → AdjointModel)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U)
    (z : Model 4) (hz : z∈U) (v w : Model 4) :
    fderiv ℝ (actualCoverDirection B f w) z v =
      fderiv ℝ (fderiv ℝ f) z v w +
      fderiv ℝ B z v w (f z) + B z w (fderiv ℝ f z v) := by
  have hdfSmooth : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hdfSmooth.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hfv : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hBv : DifferentiableAt ℝ B z :=
    (hB.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hfirst := hdf.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  have hBw := hBv.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  have hprod := hBw.clm_apply hfv.hasFDerivAt
  have hsum := hfirst.add hprod
  have hfun : ((fun y => fderiv ℝ f y w) + (fun y => B y w (f y))) =
      actualCoverDirection B f w := by
    funext y
    rfl
  rw [hfun] at hsum
  rw [hsum.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.flip_apply,map_zero,zero_add,add_zero]
  abel

theorem actualCoverDirection_commutator
    (B : ActualCoverCoefficients) (f : Model 4 → AdjointModel)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U)
    (z : Model 4) (hz : z∈U) (v w : Model 4) :
    actualCoverDirection B (actualCoverDirection B f w) v z -
      actualCoverDirection B (actualCoverDirection B f v) w z =
      actualCoverCurvatureOperator B z v w (f z) := by
  change fderiv ℝ (actualCoverDirection B f w) z v +
      B z v (actualCoverDirection B f w z) -
      (fderiv ℝ (actualCoverDirection B f v) z w +
      B z w (actualCoverDirection B f v z)) = _
  rw [actualCoverDirection_derivative B f U hU hB hf z hz v w,
    actualCoverDirection_derivative B f U hU hB hf z hz w v,
    actualCoverCurvatureOperator_apply]
  have hsym := ((hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp)) v w
  simp only [actualCoverDirection,map_add,map_sub,ContinuousLinearMap.comp_apply]
  rw [hsym]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, neg_one_smul]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder.actualCoverDirection_derivative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13CoverFirstOrder.actualCoverDirection_commutator
