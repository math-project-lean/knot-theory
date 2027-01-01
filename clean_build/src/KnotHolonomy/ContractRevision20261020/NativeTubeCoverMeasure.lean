import KnotHolonomy.ContractRevision20261020.NativeNormalCoverPolarMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
All sheets of the literal three-dimensional tube cover preserve Cartesian
Lebesgue measure.  The source still has its original R3 norm; the proof
uses the established measure-preserving longitude/Euclidean-normal split
and the already verified genuine planar normal cover, not a sheet selector.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis
open NativeNormalCoverPolarMeasure

/-- The literal real-angle/normal coordinates of the original source
cover; longitude and normal radius are unchanged. -/
def nativeTubeCartesianCover (nu : ℕ) (x : R3) : R3 :=
  ![x 0, NormalCone.coverMap nu (tubeBaseNormalCoordinates x) 0,
    NormalCone.coverMap nu (tubeBaseNormalCoordinates x) 1]

theorem nativeTubeCartesianCover_normal (nu : ℕ) (x : R3) :
    tubeBaseNormalCoordinates (nativeTubeCartesianCover nu x) =
      NormalCone.coverMap nu (tubeBaseNormalCoordinates x) := by
  ext i
  fin_cases i <;> rfl

theorem nativeTubeCartesianCover_split (nu : ℕ) (x : R3) :
    EuclideanTubeCoordinates.tailSplit (nativeTubeCartesianCover nu x) =
      Prod.map id (NormalCone.coverMap nu) (EuclideanTubeCoordinates.tailSplit x) := by
  simp only [tubeBaseSplit_apply]
  apply Prod.ext
  · rfl
  · exact nativeTubeCartesianCover_normal nu x

/-- The map is the original source cover under the literal original
Cartesian source map, including its normal zero section. -/
theorem nativeTubeCartesianCover_source (nu : ℕ) (x : R3) :
    tubeCartesianSource (nativeTubeCartesianCover nu x) =
      tubeSourceCover nu (tubeCartesianSource x) := by
  apply Prod.ext
  · rfl
  · exact nativeTubeCartesianCover_normal nu x

theorem nativeTubeCartesianCover_measurePreserving (nu : ℕ) (hnu : 0 < nu) :
    MeasurePreserving (nativeTubeCartesianCover nu) := by
  have hi : MeasurePreserving EuclideanTubeCoordinates.tailSplit.symm :=
    MeasurePreserving.symm EuclideanTubeCoordinates.tailSplit
      EuclideanTubeCoordinates.tailSplit_measurePreserving
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (actualCoverMap_measurePreserving nu hnu)
  have h := hi.comp (hp.comp EuclideanTubeCoordinates.tailSplit_measurePreserving)
  convert h using 1
  funext x
  apply EuclideanTubeCoordinates.tailSplit.injective
  simp only [Function.comp_apply]
  rw [EuclideanTubeCoordinates.tailSplit.apply_symm_apply]
  exact nativeTubeCartesianCover_split nu x

/-- Actual restricted scalar L2 classes lift to all original sheets.
No norm equality between max-norm R3 and EuclideanSpace is used. -/
theorem nativeTubeCartesianCover_memLp
    (nu : ℕ) (hnu : 0 < nu) (S : Set R3) (hS : MeasurableSet S)
    {F : Type*} [NormedAddCommGroup F] (f : R3 → F)
    (hf : MemLp f 2 (volume.restrict S)) :
    MemLp (f ∘ nativeTubeCartesianCover nu) 2
      (volume.restrict (nativeTubeCartesianCover nu ⁻¹' S)) :=
  hf.comp_measurePreserving ((nativeTubeCartesianCover_measurePreserving nu hnu).restrict_preimage hS)

theorem nativeTubeCartesianCover_eLpNorm
    (nu : ℕ) (hnu : 0 < nu) (S : Set R3) (hS : MeasurableSet S)
    {F : Type*} [NormedAddCommGroup F] (f : R3 → F)
    (hf : AEStronglyMeasurable f (volume.restrict S)) :
    eLpNorm (f ∘ nativeTubeCartesianCover nu) 2
      (volume.restrict (nativeTubeCartesianCover nu ⁻¹' S)) =
        eLpNorm f 2 (volume.restrict S) :=
  eLpNorm_comp_measurePreserving hf
    ((nativeTubeCartesianCover_measurePreserving nu hnu).restrict_preimage hS)

end KnotHolonomy.ContractRevision20261020.NativeFredholm
