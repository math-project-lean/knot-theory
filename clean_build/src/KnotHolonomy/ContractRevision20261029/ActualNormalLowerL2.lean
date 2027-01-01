import KnotHolonomy.ContractRevision20261029.ActualNormalLowerCoefficientOperators
import KnotHolonomy.ContractRevision20261029.ActualRoughEndNormalL2

/-! The full original normal reference/LC lower term preserves the
derived local L2 of the SAME rough boundary suspension. This uses only
its value, never a derivative or an H1 premise. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualNormalLowerL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry
open NativeProductEndInverse NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021
open ActualEndSuspensionTensor ActualSupportedEndSuspension ActualProductEndMeasure
open ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261029.ActualNormalLowerCoefficientOperators
open KnotHolonomy.ContractRevision20261029.ActualRoughEndNormalL2

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem actualCompactContinuous_clm_memLp
    (P : Set (Model 4)) (hP : IsCompact P)
    (A : Model 4 → E →L[ℝ] F) (f : Model 4 → E)
    (hA : ContinuousOn A P) (hf : MemLp f 2 (volume.restrict P)) :
    MemLp (fun z => A z (f z)) 2 (volume.restrict P) := by
  obtain ⟨C,hC⟩ := hP.exists_bound_of_continuousOn hA
  have hmeas : AEStronglyMeasurable (fun z => A z (f z)) (volume.restrict P) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hA.aestronglyMeasurable hP.measurableSet).prodMk hf.aestronglyMeasurable)
  apply (hf.norm.const_mul (max C 0)).mono' hmeas
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hC z hz).trans (le_max_left _ _)) (norm_nonneg _))

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace
local instance modelTensorOperatorNormedAddCommGroup :
    NormedAddCommGroup ((ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedAddCommGroup
local instance modelTensorOperatorNormedSpace :
    NormedSpace ℝ ((ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
      →L[ℝ] AdjointModel) := ContinuousLinearMap.toNormedSpace

theorem actualNormalOneFormLowerOperator_compact_memLp
    (s : Completion.Surface disk) (z₀ : Model 4) (r : Fin 4)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hT : MemLp T 2 (volume.restrict P)) :
    MemLp (fun z => actualNormalOneFormLowerOperator S hS s z₀ r z (T z)) 2
      (volume.restrict P) :=
  actualCompactContinuous_clm_memLp P hP _ T
    ((actualNormalOneFormLowerOperator_contDiffOn S hS s z₀ r).continuousOn.mono hsub) hT

/-- Actual physical caller: no lower-source L2 assumption is requested.
It follows from the original rough boundary L2 carrier and geometry. -/
theorem actualRoughEnd_normal_lower_compact_memLp
    (s : Completion.Surface disk) (z₀ : Model 4) (r : Fin 4)
    (circle₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (hw : Measurable w)
    (hL2 : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side))
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (fun z => actualNormalOneFormLowerOperator S hS s z₀ r z
      (nativeNormalTensorPullback S s
        (actualEndTailZeroExtension S side (actualEndReconstructedTensor S circle₀ side anchor w)) z))
      2 (volume.restrict P) := by
  apply actualNormalOneFormLowerOperator_compact_memLp S hS s z₀ r _ P hP hsub
  exact actualRoughEnd_normal_compact_memLp S hS s circle₀ side anchor w hw hL2 P hP hsub

#print axioms actualCompactContinuous_clm_memLp
#print axioms actualNormalOneFormLowerOperator_compact_memLp
#print axioms actualRoughEnd_normal_lower_compact_memLp
end KnotHolonomy.ContractRevision20261029.ActualNormalLowerL2
end
