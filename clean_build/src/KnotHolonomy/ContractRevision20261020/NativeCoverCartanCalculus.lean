import KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Euclidean Cartan calculus for the exact cover coefficient function.
All derivatives use the same B and same section f. The regularity inputs
are ordinary intermediate smoothness facts, later supplied for actual
original lifts by NativeOrbifoldLiftRegularity. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCoverCartanCalculus
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeCoverCoefficientCurvature
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

local instance modelEndNormedGroup : NormedAddCommGroup ModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance modelEndNormedSpace : NormedSpace ℝ ModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance modelOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance modelOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance modelCoefficientsNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance modelCoefficientsNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ModelEnd) :=
  ContinuousLinearMap.toNormedSpace

def coverDirection (B : CoverCoefficients) (f : Model 4 → AdjointModel)
    (v z : Model 4) : AdjointModel :=
  fderiv ℝ f z v + B z v (f z)

theorem coverDirection_fderiv_apply (B : CoverCoefficients)
    (f : Model 4 → AdjointModel) (z v w : Model 4)
    (hf : ContDiffAt ℝ ∞ f z) (hB : DifferentiableAt ℝ B z) :
    fderiv ℝ (coverDirection B f w) z v =
      fderiv ℝ (fderiv ℝ f) z v w +
        (fderiv ℝ B z v) w (f z) + B z w (fderiv ℝ f z v) := by
  have hf₁ := (hf.differentiableAt (by simp)).hasFDerivAt
  have hf₂ := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hdf : HasFDerivAt (fun y => fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ AdjointModel w).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ AdjointModel w).hasFDerivAt.comp z hf₂
  have hBw : HasFDerivAt (fun y => B y w)
      ((ContinuousLinearMap.apply ℝ ModelEnd w).comp (fderiv ℝ B z)) z :=
    (ContinuousLinearMap.apply ℝ ModelEnd w).hasFDerivAt.comp z hB.hasFDerivAt
  have hprod := hBw.clm_apply hf₁
  have h := congrArg (fun L => L v) (hdf.add hprod).fderiv
  change fderiv ℝ (coverDirection B f w) z v =
    fderiv ℝ (fderiv ℝ f) z v w +
      (B z w (fderiv ℝ f z v) + (fderiv ℝ B z v) w (f z)) at h
  exact h.trans (by abel)

/-- Commutation of the two ordinary derivatives yields precisely the
same actual dB+[B,B], with the orientation/order used by the contract. -/
theorem coverDirection_Cartan (B : CoverCoefficients)
    (f : Model 4 → AdjointModel) (z v w : Model 4)
    (hf : ContDiffAt ℝ ∞ f z) (hB : DifferentiableAt ℝ B z) :
    coverDirection B (coverDirection B f w) v z -
      coverDirection B (coverDirection B f v) w z =
        coverOperatorCurvature B z v w (f z) := by
  change fderiv ℝ (coverDirection B f w) z v + B z v (coverDirection B f w z) -
    (fderiv ℝ (coverDirection B f v) z w + B z w (coverDirection B f v z)) = _
  rw [coverDirection_fderiv_apply B f z v w hf hB,
    coverDirection_fderiv_apply B f z w v hf hB,
    (hf.isSymmSndFDerivAt (by simp)).eq v w,
    coverOperatorCurvature_apply]
  simp only [coverDirection, map_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
  abel

/-- The same identity is valid at every point of the actual open set,
with no extension or regularity assertion beyond that set. -/
theorem coverDirection_Cartan_on (B : CoverCoefficients)
    (f : Model 4 → AdjointModel) {U : Set (Model 4)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hB : ContDiffOn ℝ ∞ B U)
    (z : Model 4) (hz : z ∈ U) (v w : Model 4) :
    coverDirection B (coverDirection B f w) v z -
      coverDirection B (coverDirection B f v) w z =
        coverOperatorCurvature B z v w (f z) :=
  coverDirection_Cartan B f z v w
    (hf.contDiffAt (hU.mem_nhds hz))
    ((hB.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))

#print axioms coverDirection_Cartan
#print axioms coverDirection_Cartan_on

end KnotHolonomy.ContractRevision20261020.NativeCoverCartanCalculus
