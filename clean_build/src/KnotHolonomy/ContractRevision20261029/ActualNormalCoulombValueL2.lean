import KnotHolonomy.ContractRevision20261029.ActualNormalLowerL2

/-! Literal real scalar values required by the normal Coulomb caller.
They are the SAME rough normal one-form in ONE fixed P frame, read by
the original coefficient basis. Both value and ALL B/LC lower sources
are derived local L2 from the original boundary carrier. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualNormalCoulombValueL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry
open NativeProductEndInverse
open KnotHolonomy.ContractRevision20261021
open ActualEndSuspensionTensor ActualSupportedEndSuspension ActualProductEndMeasure
open ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029.ActualNormalOneFormJetExpansion
open KnotHolonomy.ContractRevision20261029.ActualNormalLowerCoefficientOperators
open KnotHolonomy.ContractRevision20261029.ActualNormalLowerL2
open KnotHolonomy.ContractRevision20261029.ActualRoughEndNormalL2

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualNormalFrozenScalarCoefficient (s : Completion.Surface disk) (z₀ : Model 4)
    (j : Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  ASDDomains.coefficientBasis.repr (actualNormalOneFormFrozenComponent S s z₀ T j z) out

theorem actualNormalOneFormFrozenComponent_memLp
    (s : Completion.Surface disk) (z₀ : Model 4) (j : Fin 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (μ : Measure (Model 4)) (hT : MemLp T 2 μ) :
    MemLp (actualNormalOneFormFrozenComponent S s z₀ T j) 2 μ := by
  unfold actualNormalOneFormFrozenComponent
  apply memLp_finsetSum
  intro l hl
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
    (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l)).comp_memLp' hT).const_smul
      (nativeNormalFrozenFrameMatrix S s z₀ l j)

theorem actualNormalFrozenScalarCoefficient_memLp
    (s : Completion.Surface disk) (z₀ : Model 4) (j : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (μ : Measure (Model 4)) (hT : MemLp T 2 μ) :
    MemLp (actualNormalFrozenScalarCoefficient S s z₀ j out T) 2 μ := by
  exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    (actualNormalOneFormFrozenComponent_memLp S s z₀ j T μ hT)

theorem actualRoughEnd_normal_frozenScalar_compact_memLp
    (hS : S.GeometryConditions) (s : Completion.Surface disk) (z₀ : Model 4) (j : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (circle₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (hw : Measurable w)
    (hL2 : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side))
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (actualNormalFrozenScalarCoefficient S s z₀ j out
      (nativeNormalTensorPullback S s
        (actualEndTailZeroExtension S side (actualEndReconstructedTensor S circle₀ side anchor w))))
      2 (volume.restrict P) :=
  actualNormalFrozenScalarCoefficient_memLp S s z₀ j out _ _
    (actualRoughEnd_normal_compact_memLp S hS s circle₀ side anchor w hw hL2 P hP hsub)

theorem actualRoughEnd_normal_lowerScalar_compact_memLp
    (hS : S.GeometryConditions) (s : Completion.Surface disk) (z₀ : Model 4) (r : Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (circle₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (hw : Measurable w)
    (hL2 : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side))
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (fun z => ASDDomains.coefficientBasis.repr
      (actualNormalOneFormLowerOperator S hS s z₀ r z
        (nativeNormalTensorPullback S s
          (actualEndTailZeroExtension S side (actualEndReconstructedTensor S circle₀ side anchor w)) z)) out)
      2 (volume.restrict P) :=
  (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    (actualRoughEnd_normal_lower_compact_memLp S hS s z₀ r circle₀ side anchor w hw hL2 P hP hsub)

#print axioms actualNormalOneFormFrozenComponent_memLp
#print axioms actualNormalFrozenScalarCoefficient_memLp
#print axioms actualRoughEnd_normal_frozenScalar_compact_memLp
#print axioms actualRoughEnd_normal_lowerScalar_compact_memLp
end KnotHolonomy.ContractRevision20261029.ActualNormalCoulombValueL2
end
