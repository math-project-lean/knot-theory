import KnotHolonomy.ContractRevision20261029.ActualNormalFourSourceL2
import KnotHolonomy.ContractRevision20261029.ActualNormalCoulombDivergenceCorrection

/-! The SAME signed boundary suspension supplies the real-valued normal
Coulomb data. The source is the original full scalar/selfdual source,
minus ALL reference/Levi--Civita lower terms, plus the exact positive
coefficient-derivative correction. Every local L2 obligation is derived
from the original boundary Hilbert carrier, including the normal axis. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualSignedNormalCoulombData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry
open ActualNormalFourSourceL2 ActualNormalCoulombValueL2 ActualNormalLowerL2
open ActualNormalLowerCoefficientOperators ActualNormalCoulombDivergenceCorrection
open ActualSupportedEndSuspension ActualRoughEndNormalL2

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualSignedNormalValue (s : Completion.Surface disk) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4) (z : Model 4) : ℝ :=
  actualNormalFrozenScalarCoefficient S s z0 j out
    (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S c circle0 side anchor u chi)) z

def actualSignedNormalLower (hS : S.GeometryConditions) (s : Completion.Surface disk) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr (actualNormalOneFormLowerOperator S hS s z0 r z
    (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S c circle0 side anchor u chi) z)) out

def actualSignedNormalCoulombSource (hS : S.GeometryConditions) (s : Completion.Surface disk) (z0 : Model 4)
    (c : ℝ) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr
      (actualSignedEndNormalFourSource S s z0 c circle0 side anchor u w chi chiTime r z) out -
    actualSignedNormalLower S hS s z0 c circle0 side anchor u chi out r z +
    actualNormalCoulombDivergenceCorrection S s z0 r
      (actualSignedNormalValue S s z0 c circle0 side anchor u chi out) z

theorem actualSignedNormalValue_locallyL2 (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcompact : HasCompactSupport chi)
    (U : Set (Model 4))
    (hU : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (out : Fin ASDDomains.coefficientDimension) (j : Fin 4) :
    LocallyL2 U (actualSignedNormalValue S s z0 c circle0 side anchor u chi out j) := by
  intro P hP hPU
  exact actualNormalFrozenScalarCoefficient_memLp S s z0 j out _ _
    (actualSignedBoundarySuspension_normal_compact_memLp S hS s c hc circle0 side anchor
      u chi hchi hcompact P hP (hPU.trans hU))

theorem actualSignedNormalLower_locallyL2 (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcompact : HasCompactSupport chi)
    (U : Set (Model 4))
    (hU : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (out : Fin ASDDomains.coefficientDimension) (r : Fin 4) :
    LocallyL2 U (actualSignedNormalLower S hS s z0 c circle0 side anchor u chi out r) := by
  intro P hP hPU
  exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    (actualNormalOneFormLowerOperator_compact_memLp S hS s z0 r _ P hP (hPU.trans hU)
      (actualSignedBoundarySuspension_normal_compact_memLp S hS s c hc circle0 side anchor
        u chi hchi hcompact P hP (hPU.trans hU)))

/-- The actual value and the complete corrected source satisfy every
local L2 input of the normal Coulomb gain. The remaining input is the
actual finite-flux equation, not an extra regularity assumption. -/
theorem actualSignedNormalCoulomb_value_source_locallyL2 (hS : S.GeometryConditions)
    (s : Completion.Surface disk) (z0 : Model 4) (c : ℝ) (hc : c*c=1)
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcompact : HasCompactSupport chi)
    (U : Set (Model 4))
    (hU : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (out : Fin ASDDomains.coefficientDimension) :
    (∀ j : Fin 4, LocallyL2 U (actualSignedNormalValue S s z0 c circle0 side anchor u chi out j)) ∧
    (∀ r : Fin 4, LocallyL2 U
      (actualSignedNormalCoulombSource S hS s z0 c circle0 side anchor u w chi chiTime out r)) := by
  have hcchi : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hvalue := actualSignedNormalValue_locallyL2 S hS s z0 c hc circle0 side anchor
    u chi hcchi hcompact U hU out
  refine ⟨hvalue,fun r => ?_⟩
  have hsource := actualSignedEndNormalFourSource_scalar_locallyL2 S hS s z0 c hc circle0 side anchor
    u w chi chiTime hchi hchiTime hcompact U hU r out
  have hlower := actualSignedNormalLower_locallyL2 S hS s z0 c hc circle0 side anchor
    u chi hcchi hcompact U hU out r
  have hcorrection := actualNormalCoulombDivergenceCorrection_locallyL2 S hS s z0 r U hU _ hvalue
  intro P hP hPU
  exact ((hsource P hP hPU).sub (hlower P hP hPU)).add (hcorrection P hP hPU)

#print axioms actualSignedNormalValue_locallyL2
#print axioms actualSignedNormalLower_locallyL2
#print axioms actualSignedNormalCoulomb_value_source_locallyL2
end KnotHolonomy.ContractRevision20261029.ActualSignedNormalCoulombData
end
