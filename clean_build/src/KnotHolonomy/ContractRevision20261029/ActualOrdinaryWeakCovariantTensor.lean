import KnotHolonomy.ContractRevision20261029.ActualMaximalOrdinaryWeakPartials
import KnotHolonomy.ContractRevision20261029.ActualNormalWeakCovariantTensor

set_option synthInstance.maxHeartbeats 1000000

/-! A genuine weak covariant rank-two tensor for the SAME original
ordinary maximal one-form. Its full reference B/Levi-Civita correction
and compact L2 are outputs, with geometry chosen before all fields. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakCovariantTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeFredholm NativeEndParameterGeometry
open NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryChartCoefficients ActualOrdinaryLowerRows ActualOrdinaryReferenceCoefficients
open ActualOrdinaryRankTwoIntegration ActualMaximalOrdinaryWeakPartials ActualNormalLowerL2
open ActualSupportedEndSuspension

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualOrdinaryTensorCoefficient_memLp {p : ℕ}
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p) (index : Fin p → Fin 4)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hT : ∀ out : Fin ASDDomains.coefficientDimension,
      MemLp (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q index out) 2 (volume.restrict P)) :
    MemLp (ordinaryTensorCoefficient S q T index) 2 (volume.restrict P) := by
  have hsum : MemLp (fun z => ∑ out : Fin ASDDomains.coefficientDimension,
      tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q index out z •
        ASDDomains.coefficientBasis out) 2 (volume.restrict P) := by
    apply memLp_finsetSum
    intro out _
    exact (ContinuousLinearMap.toSpanSingleton ℝ (ASDDomains.coefficientBasis out)).comp_memLp' (hT out)
  refine MemLp.ae_eq ?_ hsum
  filter_upwards [ae_restrict_mem hP.measurableSet] with z hz
  simpa only [ordinaryTensorCoefficient_repr S q T index _ z (hPQ hz)] using
    ASDDomains.coefficientBasis.sum_repr (ordinaryTensorCoefficient S q T index z)

def actualOrdinaryWeakFirstTensor (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel :=
  actualModelTensorFromCoefficients (fun index : Fin 2 → Fin 4 =>
    (∑ out : Fin ASDDomains.coefficientDimension, G (index 1) out (index 0) z • ASDDomains.coefficientBasis out) +
      actualOrdinaryRemainderLinear S q z (index 0) (index 1)
        (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z))

theorem actualOrdinaryWeakFirstTensor_basis (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) (d j : Fin 4) :
    actualOrdinaryWeakFirstTensor S q T G z
      ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j] =
      (∑ out : Fin ASDDomains.coefficientDimension, G j out d z • ASDDomains.coefficientBasis out) +
        actualOrdinaryRemainderLinear S q z d j (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z) := by
  have he : (fun k : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![d,j] k)) =
      ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j] := by
    funext k
    fin_cases k <;> rfl
  simpa only [actualOrdinaryWeakFirstTensor,he,Matrix.cons_val_zero,Matrix.cons_val_one] using
    actualModelTensorFromCoefficients_basis
      (fun index : Fin 2 → Fin 4 =>
        (∑ out : Fin ASDDomains.coefficientDimension, G (index 1) out (index 0) z • ASDDomains.coefficientBasis out) +
          actualOrdinaryRemainderLinear S q z (index 0) (index 1)
            (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z)) ![d,j]

theorem actualOrdinaryWeakFirstTensor_corrected_coefficient
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 1)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) (d j : Fin 4) (out : Fin ASDDomains.coefficientDimension) :
    ASDDomains.coefficientBasis.repr (actualOrdinaryWeakFirstTensor S q T G z
      ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j]) out -
      ASDDomains.coefficientBasis.repr
        (actualOrdinaryRemainderLinear S q z d j (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z)) out =
      G j out d z := by
  rw [actualOrdinaryWeakFirstTensor_basis,map_add,Finsupp.add_apply,add_sub_cancel_right]
  exact congrFun (ASDDomains.coefficientBasis.repr_sum_self (fun input => G j input d z)) out

theorem actualOrdinaryWeakFirstTensor_compact_memLp
    (q : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle 1)
    (G : Fin 4 → Fin ASDDomains.coefficientDimension → Fin 4 → Model 4 → ℝ)
    (hG : ∀ j out d, MemLp (G j out d) 2 volume)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hPQ : P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hT : ∀ j out, MemLp (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out)
      2 (volume.restrict P)) :
    MemLp (actualOrdinaryWeakFirstTensor S q T G) 2 (volume.restrict P) := by
  have hv (j : Fin 4) := actualOrdinaryTensorCoefficient_memLp S q T (fun _ => j) P hP hPQ (hT j)
  have hB (d j : Fin 4) : MemLp (fun z => actualOrdinaryReferenceCoefficients S q z
      (EuclideanSpace.basisFun (Fin 4) ℝ d) (ordinaryTensorCoefficient S q T (fun _ => j) z))
      2 (volume.restrict P) :=
    actualCompactContinuous_clm_memLp P hP _ _
      (((actualOrdinaryReferenceCoefficients_contDiffOn S q).clm_apply contDiffOn_const).continuousOn.mono hPQ)
      (hv j)
  have hΓ (c d j : Fin 4) : MemLp (fun z => christoffel S.metricData.metric q z c d j •
      ordinaryTensorCoefficient S q T (fun _ => c) z) 2 (volume.restrict P) := by
    have hA : ContinuousOn (fun z => christoffel S.metricData.metric q z c d j •
        ContinuousLinearMap.id ℝ AdjointModel) P :=
      ((ordinaryChristoffel_contDiffOn S.metricData.metric q c d j).continuousOn.mono
        (fun _ hz => (hPQ hz).1)).smul continuousOn_const
    simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply] using
      actualCompactContinuous_clm_memLp P hP _ (ordinaryTensorCoefficient S q T (fun _ => c)) hA (hv c)
  have hrem (d j : Fin 4) : MemLp (fun z =>
      actualOrdinaryRemainderLinear S q z d j (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z))
      2 (volume.restrict P) := by
    simp only [actualOrdinaryRemainderLinear_apply]
    exact (hB d j).sub (memLp_finsetSum _ (fun c _ => hΓ c d j))
  have hc (index : Fin 2 → Fin 4) : MemLp (fun z =>
      (∑ out : Fin ASDDomains.coefficientDimension, G (index 1) out (index 0) z • ASDDomains.coefficientBasis out) +
        actualOrdinaryRemainderLinear S q z (index 0) (index 1)
          (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z)) 2 (volume.restrict P) := by
    apply MemLp.add
    · apply memLp_finsetSum
      intro out _
      exact (ContinuousLinearMap.toSpanSingleton ℝ (ASDDomains.coefficientBasis out)).comp_memLp'
        ((hG (index 1) out (index 0)).mono_measure Measure.restrict_le_self)
    · exact hrem (index 0) (index 1)
  unfold actualOrdinaryWeakFirstTensor actualModelTensorFromCoefficients
  apply memLp_finsetSum
  intro index _
  exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 => Model 4) AdjointModel
    (actualModelTensorMonomial index)).comp_memLp' (hc index)

theorem actualMaximalOrdinaryTail_covariant_witness
    (hS : S.GeometryConditions) (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ V : Set (Model 4), IsOpen V ∧ extChartAt (𝓡 4) q q ∈ V ∧
      V ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ V, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
        ∃ D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel,
          (∀ P : Set (Model 4), IsCompact P → P ⊆ V → MemLp D 2 (volume.restrict P)) ∧
          ∀ (j : Fin 4) (out : Fin ASDDomains.coefficientDimension) (d : Fin 4)
            (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ V →
              (∫ z, (ASDDomains.coefficientBasis.repr (D z
                ![EuclideanSpace.basisFun (Fin 4) ℝ d,EuclideanSpace.basisFun (Fin 4) ℝ j]) out -
                ASDDomains.coefficientBasis.repr (actualOrdinaryRemainderLinear S q z d j
                  (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z)) out) * test z) =
                -(∫ z, tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => j) out z *
                  fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ d)) := by
  obtain ⟨V,hV,hqV,hVQ,hVtail,hparts⟩ := actualMaximalOrdinaryTail_weak_partials S hS circle0 side anchor q hqtail
  refine ⟨V,hV,hqV,hVQ,hVtail,?_⟩
  intro u w chi chiTime hchi hchiTime hc huw hs
  dsimp only
  obtain ⟨G,hvalue,hG,hweak⟩ := hparts u w chi chiTime hchi hchiTime hc huw hs
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi
  refine ⟨actualOrdinaryWeakFirstTensor S q T G,?_,?_⟩
  · intro P hP hPV
    exact actualOrdinaryWeakFirstTensor_compact_memLp S q T G hG P hP (hPV.trans hVQ)
      (fun j out => hvalue j out P hP hPV)
  · intro j out d test htest htc hts
    dsimp only [T]
    simpa only [actualOrdinaryWeakFirstTensor_corrected_coefficient] using hweak j out d test htest htc hts

#print axioms actualOrdinaryTensorCoefficient_memLp
#print axioms actualOrdinaryWeakFirstTensor_corrected_coefficient
#print axioms actualOrdinaryWeakFirstTensor_compact_memLp
#print axioms actualMaximalOrdinaryTail_covariant_witness
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakCovariantTensor
end
