import KnotHolonomy.ContractRevision20261030.ActualOrdinaryCovariantSobolevOperator
import KnotHolonomy.ContractRevision20261030.ActualRegularTranslatedOrdinaryLog

/-!
SOURCE_ONLY. Apply the actual fixed inverse ordinary frame to the SAME
four shifted value-row Bessel witnesses. Only constant four-term linear
combinations occur. The original coefficient basis and the retained
cutoff/distribution are unchanged; no variable multiplier or new high
regularity premise is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryFrozenInverseBessel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeModelScalarCoordinates
open PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029
open ActualFrozenTwoTensorTrace ActualOrdinaryMaximalL2 ActualOrdinaryLowerRows
open KnotHolonomy.ContractRevision20261030
open LocalRealSobolevForcingSpace ActualOrdinaryCovariantSobolevOperator
open ActualRegularTranslatedOrdinaryLog ActualTranslatedOrdinaryTensorReadout

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- A fixed original inverse frame; it contains no field, shift or
operator D0. -/
def actualOrdinaryFrozenInverseArrayMap
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (Fin 4 → Fin coefficientDimension → E) →L[ℝ] ActualOrdinaryCoordinateArray 1 E :=
  ContinuousLinearMap.pi fun index => ContinuousLinearMap.pi fun out =>
    ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0) •
      ((ContinuousLinearMap.proj out : (Fin coefficientDimension → E) →L[ℝ] E).comp
        (ContinuousLinearMap.proj j : (Fin 4 → Fin coefficientDimension → E) →L[ℝ]
          (Fin coefficientDimension → E)))

theorem actualOrdinaryFrozenInverseArrayMap_apply
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin 4 → Fin coefficientDimension → E) (index : Fin 1 → Fin 4)
    (out : Fin coefficientDimension) :
    actualOrdinaryFrozenInverseArrayMap S q z0 E a index out =
      ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0) •
        a j out := by
  simp only [actualOrdinaryFrozenInverseArrayMap,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]

/-- Exact inverse formula for the SAME physical rank-one tensor after
its actual end translation. No regularity is assumed in this algebra. -/
theorem actualTranslatedOrdinaryCanonicalCoefficient_from_frozen
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 1) (index : Fin 1 → Fin 4)
    (out : Fin coefficientDimension) (z : Model 4) :
    actualTranslatedOrdinaryScalar S side anchor c hc q T index out z =
      ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0) *
        actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out z := by
  let e : Fin 4 → ℝ := fun i =>
    actualTranslatedOrdinaryScalar S side anchor c hc q T (fun _ => i) out z
  have hf (j : Fin 4) :
      actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out z =
        fixedMatrixFrame e (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0) j := by
    rw [actualTranslatedOrdinaryFrozenScalarValue_formula]
    simp only [fixedMatrixFrame,e,smul_eq_mul]
  have hinv := fixedMatrixFrame_inverse e
    (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0)
    (nativeFrozenChartFrame_matrix_inverse S.completion S.metricData.metric q z0 hz0).1 (index 0)
  have hi : index = fun _ => index 0 := by
    funext i
    fin_cases i
    rfl
  calc
    _ = e (index 0) := by dsimp only [e]; rw [hi]
    _ = ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0)*
        fixedMatrixFrame e (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0) j := by
      simpa only [smul_eq_mul] using hinv.symm
    _ = _ := by simp_rw [← hf]

/-- The literal frozen Bessel array is sent through one fixed inverse
linear map. Both distribution equality and its exact norm bound are
retained for the subsequent same-jet physical energy estimate. -/
theorem actualOrdinaryFrozenInverseBessel_same_cutoff
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (k : ℕ) (T : CovariantTensor S.bundle 1) (psi : Model 4 → ℝ)
    (R : Fin 4 → Fin coefficientDimension → H^{(k : ℝ)}(Model 4,ℂ))
    (hR : ∀ j out, ∃ hLp : MemLp (fun z => psi z*
        actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out z) 2 volume,
      (R j out).toDistr = nativeRealL2Distribution _ hLp) :
    (∀ index out, ∃ hLp : MemLp (fun z => psi z*
        actualTranslatedOrdinaryScalar S side anchor c hc q T index out z) 2 volume,
      (actualOrdinaryFrozenInverseArrayMap S q z0 (H^{(k : ℝ)}(Model 4,ℂ)) R index out).toDistr =
        nativeRealL2Distribution _ hLp) ∧
    ‖actualOrdinaryFrozenInverseArrayMap S q z0 (H^{(k : ℝ)}(Model 4,ℂ)) R‖ₑ^2 ≤
      ‖actualOrdinaryFrozenInverseArrayMap S q z0 (H^{(k : ℝ)}(Model 4,ℂ))‖ₑ^2*‖R‖ₑ^2 := by
  constructor
  · intro index out
    choose hLp hdist using fun j => hR j out
    let a : Fin 4 → ℝ := fun j =>
      nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j (index 0)
    let v : Fin 4 → Model 4 → ℝ := fun j z =>
      psi z*actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out z
    have heq : (fun z => psi z*actualTranslatedOrdinaryScalar S side anchor c hc q T index out z) =
        (fun z => ∑ j : Fin 4, a j*v j z) := by
      funext z
      rw [actualTranslatedOrdinaryCanonicalCoefficient_from_frozen S side anchor c hc q z0 hz0
        T index out z,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [a,v]
      ring
    have hsum : MemLp (fun z => ∑ j : Fin 4, a j*v j z) 2 volume :=
      memLp_finsetSum Finset.univ (fun j _ => (hLp j).const_mul (a j))
    have hcanonical : MemLp (fun z => psi z*actualTranslatedOrdinaryScalar S side anchor c hc q T index out z)
        2 volume := by rw [heq]; exact hsum
    refine ⟨hcanonical,?_⟩
    have hmap :
        (actualOrdinaryFrozenInverseArrayMap S q z0 (H^{(k : ℝ)}(Model 4,ℂ)) R index out).toDistr =
        ∑ j : Fin 4, a j • (R j out).toDistr := by
      rw [actualOrdinaryFrozenInverseArrayMap_apply,← finiteSobolevDistributionMap_apply k]
      simp only [map_sum,map_smul,finiteSobolevDistributionMap_apply,a]
    rw [hmap,nativeRealL2Distribution_ae_congr _ _ hcanonical hsum
      (Eventually.of_forall (fun z => congrFun heq z)),
      nativeRealL2Distribution_finsetSum Finset.univ (fun j z => a j*v j z)
        (fun j => (hLp j).const_mul (a j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [hdist j,nativeRealL2Distribution_const_mul]
  · let M := actualOrdinaryFrozenInverseArrayMap S q z0 (H^{(k : ℝ)}(Model 4,ℂ))
    have h : ‖M R‖ₑ ≤ ‖M‖ₑ*‖R‖ₑ := by
      simpa only [ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm] using
        ENNReal.ofReal_le_ofReal (M.le_opNorm R)
    exact (pow_le_pow_left₀ bot_le h 2).trans_eq (mul_pow _ _ _)

#print axioms actualOrdinaryFrozenInverseArrayMap_apply
#print axioms actualTranslatedOrdinaryCanonicalCoefficient_from_frozen
#print axioms actualOrdinaryFrozenInverseBessel_same_cutoff
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryFrozenInverseBessel
end
