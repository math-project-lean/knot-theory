import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13

open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixCurvature
abbrev FundamentalCoefficients := Model 4 → Model 4 →L[ℝ] (SU2Model →L[ℝ] SU2Model)
def actualFundamentalDirection (B : FundamentalCoefficients) (f : Model 4 → SU2Model)
    (v : Model 4) (z : Model 4) : SU2Model := fderiv ℝ f z v + B z v (f z)

/-- Internal calculus leaf; hB and hf are supplied by the SAME original
selected coefficient and actual local lift, not added SOURCE assumptions. -/
theorem actualFundamentalDirection_derivative
    (B : FundamentalCoefficients) (f : Model 4 → SU2Model)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U)
    (z : Model 4) (hz : z∈U) (v w : Model 4) :
    fderiv ℝ (actualFundamentalDirection B f w) z v =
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
      actualFundamentalDirection B f w := by
    funext y
    rfl
  rw [hfun] at hsum
  rw [hsum.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, ContinuousLinearMap.flip_apply,map_zero,zero_add,add_zero]
  abel

theorem actualFundamentalDirection_commutator
    (B : FundamentalCoefficients) (f : Model 4 → SU2Model)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U)
    (z : Model 4) (hz : z∈U) (v w : Model 4) :
    actualFundamentalDirection B (actualFundamentalDirection B f w) v z -
      actualFundamentalDirection B (actualFundamentalDirection B f v) w z =
      fundamentalOperatorCurvature B z v w (f z) := by
  change fderiv ℝ (actualFundamentalDirection B f w) z v +
      B z v (actualFundamentalDirection B f w z) -
      (fderiv ℝ (actualFundamentalDirection B f v) z w +
      B z w (actualFundamentalDirection B f v z)) = _
  rw [actualFundamentalDirection_derivative B f U hU hB hf z hz v w,
    actualFundamentalDirection_derivative B f U hU hB hf z hz w v]
  unfold fundamentalOperatorCurvature
  have hsym := ((hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp)) v w
  simp only [actualFundamentalDirection,map_add,map_sub,ContinuousLinearMap.comp_apply]
  rw [hsym]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, neg_one_smul]
  abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus.actualFundamentalDirection_derivative
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13FundamentalCalculus.actualFundamentalDirection_commutator
