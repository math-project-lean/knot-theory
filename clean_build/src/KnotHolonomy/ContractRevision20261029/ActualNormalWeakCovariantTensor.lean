import KnotHolonomy.ContractRevision20261029.ActualMaximalNormalWeakPartials

/-! Assemble the genuine normal covariant first tensor from the proved
real weak partials of the SAME rough value. The exact original reference
and Levi-Civita terms are added. The resulting tensor is locally L2 and
satisfies the original corrected-coordinate compact integral relation;
no fderiv of the rough representative is used. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualNormalWeakCovariantTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeCanonicalNormalTensor NativeEndParameterGeometry NativeFredholm
open NativeModelCovariantTensor NativeModelTensorCoefficients NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature
open ActualSupportedEndSuspension ActualRoughEndNormalL2 ActualMaximalNormalWeakPartials
open ActualNormalLowerCoefficientOperators ActualNormalLowerL2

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

def actualNormalWeakFirstTensor (s : Completion.Surface disk)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients (fun index : Fin 2 → Fin 4 =>
    (∑ out : Fin ASDDomains.coefficientDimension, G (index 1) out (index 0) z • ASDDomains.coefficientBasis out) +
      actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
        (referenceCoverCoefficients S hS s) (index 0) (index 1) z (T z))

theorem actualNormalWeakFirstTensor_basis (s : Completion.Surface disk)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) (d j : Fin 4) :
    actualNormalWeakFirstTensor S hS s T G z
      ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j] =
      (∑ out : Fin ASDDomains.coefficientDimension, G j out d z • ASDDomains.coefficientBasis out) +
        actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) d j z (T z) := by
  have he : (fun k : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![d,j] k)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j] := by
    funext k
    fin_cases k <;> rfl
  simpa only [actualNormalWeakFirstTensor,he,Matrix.cons_val_zero,Matrix.cons_val_one] using
    actualModelTensorFromCoefficients_basis
      (fun index : Fin 2 → Fin 4 =>
        (∑ out : Fin ASDDomains.coefficientDimension, G (index 1) out (index 0) z • ASDDomains.coefficientBasis out) +
          actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
            (referenceCoverCoefficients S hS s) (index 0) (index 1) z (T z)) ![d,j]

theorem actualNormalWeakFirstTensor_corrected_coefficient (s : Completion.Surface disk)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) (d j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ASDDomains.coefficientBasis.repr (actualNormalWeakFirstTensor S hS s T G z
      ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j]) out -
      ASDDomains.coefficientBasis.repr
        (actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) d j z (T z)) out = G j out d z := by
  rw [actualNormalWeakFirstTensor_basis,map_add,Finsupp.add_apply,add_sub_cancel_right]
  exact congrFun (ASDDomains.coefficientBasis.repr_sum_self (fun input => G j input d z)) out

theorem actualNormalWeakFirstTensor_compact_memLp (s : Completion.Surface disk)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (hG : ∀ j out d, MemLp (G j out d) 2 volume)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPcover : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hT : MemLp T 2 (volume.restrict P)) :
    MemLp (actualNormalWeakFirstTensor S hS s T G) 2 (volume.restrict P) := by
  have hc (index : Fin 2 → Fin 4) : MemLp (fun z =>
      (∑ out : Fin ASDDomains.coefficientDimension, G (index 1) out (index 0) z • ASDDomains.coefficientBasis out) +
        actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) (index 0) (index 1) z (T z)) 2 (volume.restrict P) := by
    apply MemLp.add
    · apply memLp_finsetSum
      intro out _
      exact (ContinuousLinearMap.toSpanSingleton ℝ (ASDDomains.coefficientBasis out)).comp_memLp'
        ((hG (index 1) out (index 0)).mono_measure Measure.restrict_le_self)
    · exact actualCompactContinuous_clm_memLp P hP _ T
        ((actualOneFormCoordinateRemainderOperator_contDiffOn (actualAtlasCoverSmoothMetric S hS s)
          (referenceCoverCoefficients S hS s) _ (referenceCoverCoefficients_condition S hS s).1
            (index 0) (index 1)).continuousOn.mono hPcover) hT
  unfold actualNormalWeakFirstTensor actualModelTensorFromCoefficients
  apply memLp_finsetSum
  intro index _
  exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 => Model 4) AdjointModel
    (actualModelTensorMonomial index)).comp_memLp' (hc index)

/-- The actual original maximal pair has a locally L2 rank-two weak
covariant witness. The displayed correction is the full original B/LC
operator, whose literal formula was proved independently. -/
theorem actualMaximalNormalFullCover_covariant_witness
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface disk) (z0 : Model 4)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUcover : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hz0 : z0 ∈ U) :
    ∃ V : Set (Model 4), IsOpen V ∧ z0 ∈ V ∧ V ⊆ U ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
          circle0 side anchor u chi)
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P : Set (Model 4), IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
            (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ V →
              (∫ z, (ASDDomains.coefficientBasis.repr (D z
                ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j]) out -
                ASDDomains.coefficientBasis.repr
                  (actualOneFormCoordinateRemainderOperator (actualAtlasCoverSmoothMetric S hS s)
                    (referenceCoverCoefficients S hS s) d j z (T z)) out)*test z) =
                  -(∫ z, ASDDomains.coefficientBasis.repr
                    (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) out *
                      fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
  obtain ⟨V,hV,hzV,hVU,hparts⟩ := actualMaximalNormalFullCover_weak_partials S hS circle0 side anchor
    s z0 U hU hUcover hz0
  refine ⟨V,hV,hzV,hVU,?_⟩
  intro u w chi chiTime hchi hchiTime hcompact huw hschi
  dsimp only
  obtain ⟨G,hvalue,hG,hweak⟩ := hparts u w chi chiTime hchi hchiTime hcompact huw hschi
  let T := nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
    circle0 side anchor u chi)
  refine ⟨actualNormalWeakFirstTensor S hS s T G,?_,?_⟩
  · intro P hP hPV
    have hPc := hPV.trans (hVU.trans hUcover)
    apply actualNormalWeakFirstTensor_compact_memLp S hS s T G hG P hP hPc
    have hc : (if side then (1 : ℝ) else -1) * (if side then (1 : ℝ) else -1) = 1 := by
      cases side <;> norm_num
    exact actualSignedBoundarySuspension_normal_compact_memLp S hS s _ hc circle0 side anchor u chi
      (continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)) hcompact P hP hPc
  · intro j out d test htest htc hts
    dsimp only [T]
    simpa only [actualNormalWeakFirstTensor_corrected_coefficient] using hweak j out d test htest htc hts

#print axioms actualNormalWeakFirstTensor_corrected_coefficient
#print axioms actualNormalWeakFirstTensor_compact_memLp
#print axioms actualMaximalNormalFullCover_covariant_witness
end KnotHolonomy.ContractRevision20261029.ActualNormalWeakCovariantTensor
end
