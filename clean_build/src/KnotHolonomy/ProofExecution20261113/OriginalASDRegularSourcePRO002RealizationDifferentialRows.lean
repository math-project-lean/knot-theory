import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

open private wedgeCoeff unitVec preferredOrientationSign native_hodge_on_metricFrame
  native_trace_on_metricFrame from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
open private tracePart antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows

universe u

abbrev NativeCoordinate (p : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
abbrev NativePointRows := WithLp 2 (NativeCoordinate 0 × NativeCoordinate 2)

def nativeTensorEntry (t : NativeCoordinate 2) (i j : Fin 4) :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) :=
  originalCFCCoefficientSlot ASDDomains.coefficientDimension 2 ![i,j] t

def nativeTensorExterior (t : NativeCoordinate 2) (i j : Fin 4) :
    EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) :=
  nativeTensorEntry t i j - nativeTensorEntry t j i

def nativeFirstRowsValue (sign : ℝ) (t : NativeCoordinate 2) : NativePointRows :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun idx => (∑ i : Fin 4, nativeTensorEntry t i i) idx.2),
      WithLp.toLp 2 (fun idx =>
        let w : Fin 2 → Fin 4 := idx.1
        ((1 / 2 : ℝ) • (nativeTensorExterior t (w 0) (w 1) +
          sign • (∑ k : Fin 6, wedgeCoeff (unitVec (w 0)) (unitVec (w 1)) k •
            nativeTensorExterior t
              (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
              (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))) idx.2))

/-- The actual trace plus projected exterior row is a fixed finite-dimensional
linear map for either possible orientation sign. -/
def nativeFirstRows (sign : ℝ) : NativeCoordinate 2 →L[ℝ] NativePointRows :=
  ({ toFun := nativeFirstRowsValue sign
     map_add' := by
       intro t u
       apply (WithLp.equiv 2 _).injective
       apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
         simp only [nativeFirstRowsValue, nativeTensorExterior, nativeTensorEntry,
           WithLp.equiv_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
           PiLp.toLp_apply, PiLp.add_apply, map_add, add_sub_add_comm,
           smul_add, Finset.sum_add_distrib]
       all_goals abel
     map_smul' := by
       intro a t
       apply (WithLp.equiv 2 _).injective
       apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
         simp only [nativeFirstRowsValue, nativeTensorExterior, nativeTensorEntry,
           WithLp.equiv_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
           PiLp.toLp_apply, PiLp.smul_apply, map_smul, RingHom.id_apply, ← smul_sub,
           ← Finset.smul_sum, smul_comm _ a, ← smul_add]
    } : NativeCoordinate 2 →ₗ[ℝ] NativePointRows).toContinuousLinearMap

/-- Exact pointwise readout of the same physical tensor's trace and self-dual
antisymmetrization. The selected physical frame is unchanged. -/
theorem same_native_first_rows_are_the_actual_trace_and_selfdual_exterior
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2) (q : ASDGeometry.Complement S.completion),
      let val := fun (p : ℕ) (U : ASDAdjoint.CovariantTensor S.bundle p) =>
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis (U q)
      let tr : ASDAdjoint.CovariantTensor S.bundle 0 := fun z =>
        tracePart (CovariantSobolev.tangentFrame z)
          (CovariantSobolev.metricGram S.metricData.metric z)⁻¹ (T z)
      let A : ASDClosedGraph.TwoForm S.bundle := fun z => antisymmetricPart (T z)
      nativeFirstRows (preferredOrientationSign S.completion q) (val 2 T) =
        WithLp.toLp 2 (val 0 tr, val 2 (fun z =>
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric A z).toContinuousMultilinearMap)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T q val tr A
  let e := CovariantSobolev.metricFrame S.metricData.metric q
  let I := CFCMetricReadout.originalFiberIsometry
    (V := ASDAdjoint.Fiber S.bundle) ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  have hslot (i j : Fin 4) : nativeTensorEntry (val 2 T) i j = I (T q ![e i,e j]) := by
    apply PiLp.ext
    intro c
    have hw : (fun k : Fin 2 => e (![i,j] k)) = ![e i,e j] := by
      funext k
      fin_cases k <;> rfl
    change I (T q (fun k : Fin 2 => e (![i,j] k))) c = _
    rw [hw]
  have hanti (i j : Fin 4) : nativeTensorExterior (val 2 T) i j = I (A q ![e i,e j]) := by
    simp only [nativeTensorExterior, hslot]
    change _ = I (antisymmetricPart (T q) ![e i,e j])
    rw [antisymmetricPart_read, map_sub]
  change nativeFirstRowsValue (preferredOrientationSign S.completion q) (val 2 T) = _
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply PiLp.ext
    intro idx
    change (∑ i : Fin 4, nativeTensorEntry (val 2 T) i i) idx.2 =
      I (tr q (fun j => e (idx.1 j))) idx.2
    simp only [hslot, ← map_sum]
    have hTrace := native_trace_on_metricFrame S.completion S.metricData.metric q (T q)
    have ht (w : Fin 0 → TangentSpace (𝓡 4) q) :
        tr q w = ∑ i : Fin 4, T q ![e i,e i] := hTrace
    rw [ht]
  · apply PiLp.ext
    intro idx
    let w : Fin 2 → Fin 4 := idx.1
    have hw : (fun j : Fin 2 => e (w j)) = ![e (w 0),e (w 1)] := by
      funext j
      fin_cases j <;> rfl
    change ((1 / 2 : ℝ) • (nativeTensorExterior (val 2 T) (w 0) (w 1) +
      preferredOrientationSign S.completion q • (∑ k : Fin 6,
        wedgeCoeff (unitVec (w 0)) (unitVec (w 1)) k •
          nativeTensorExterior (val 2 T)
            (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))) idx.2 =
      I ((ASDClosedGraph.selfDualPart S.bundle S.metricData.metric A q)
        (fun j : Fin 2 => e (w j))) idx.2
    rw [hw]
    have hstar := native_hodge_on_metricFrame S.completion S.metricData.metric q
      (A q) (w 0) (w 1)
    have hstarI := congrArg (fun x : ASDAdjoint.Fiber S.bundle q => I x) hstar
    simp only [map_smul, map_sum] at hstarI
    simp only [ASDClosedGraph.selfDualPart, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, hanti, map_smul, map_add]
    rw [hstarI]

/-- A single constant bounds both actual orientation choices, without a
measurability assumption on the selector. -/
theorem same_native_first_rows_have_one_uniform_bound
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ASDGeometry.Complement G) (t : NativeCoordinate 2),
      ‖nativeFirstRows (preferredOrientationSign G q) t‖ ≤ C * ‖t‖ := by
  let C := max ‖nativeFirstRows 1‖ ‖nativeFirstRows (-1)‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro q t
  have hbound : ‖nativeFirstRows (preferredOrientationSign G q)‖ ≤ C := by
    unfold preferredOrientationSign
    split_ifs
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    · exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  exact (nativeFirstRows (preferredOrientationSign G q)).le_opNorm t |>.trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg t))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationDifferentialRows
