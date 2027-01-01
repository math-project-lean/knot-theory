import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakMetricGreen
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakCovariantTensor

set_option synthInstance.maxHeartbeats 1000000

/-! Read genuine ordinary partials from the SAME existing ordinary
covariant tensor. Its full original B/LC term is subtracted only to read
the weak partial and is then added back exactly. All local L2 admissions
follow from that SAME tensor and literal ordinary field coefficients. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakGreenData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus
open ActualOrdinaryChartCoefficients ActualOrdinaryLowerRows ActualOrdinaryReferenceCoefficients
open ActualOrdinaryWeakCovariantTensor ActualOrdinaryRankTwoIntegration ActualNormalLowerL2
open ActualOrdinaryWeakMetricGreen ActualOrdinaryGreenLowerCoefficients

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

def actualOrdinaryOneValue (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1) (b : Fin 4) (z : Model 4) : AdjointModel :=
  ordinaryTensorCoefficient S q T (fun _ => b) z

def actualOrdinaryWeakPartialVector (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a b : Fin 4) (z : Model 4) : AdjointModel :=
  D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]-
    actualOrdinaryRemainderLinear S q z a b (fun b => actualOrdinaryOneValue S q T b z)

theorem actualOrdinaryWeakPartialVector_covariant (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a b : Fin 4) (z : Model 4) :
    ordinaryWeakOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
      (actualOrdinaryOneValue S q T) (actualOrdinaryWeakPartialVector S q T D) a b z =
        D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b] := by
  unfold ordinaryWeakOneDerivative actualOrdinaryWeakPartialVector
  rw [actualOrdinaryRemainderLinear_apply]
  simp only [ordinaryOneLower,sub_add_cancel]

def actualOrdinaryOneWeakGreenData (q : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (T : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel) : Prop :=
  (∀ b out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr (actualOrdinaryOneValue S q T b z) out)) ∧
  (∀ a b out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr
    (actualOrdinaryWeakPartialVector S q T D a b z) out)) ∧
  ∀ a b out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
    (∫ z, ASDDomains.coefficientBasis.repr (actualOrdinaryWeakPartialVector S q T D a b z) out*test z) =
      -(∫ z, ASDDomains.coefficientBasis.repr (actualOrdinaryOneValue S q T b z) out*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a))

theorem actualOrdinaryOneWeakGreenData_of_covariant
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hT : ∀ b out, LocallyL2 U (tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => b) out))
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hw : ∀ b out a (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, (ASDDomains.coefficientBasis.repr (D z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) out-
        ASDDomains.coefficientBasis.repr
          (actualOrdinaryRemainderLinear S q z a b
            (fun b => ordinaryTensorCoefficient S q T (fun _ => b) z)) out)*test z) =
        -(∫ z, tensorCoefficient AdjointModel ASDDomains.coefficientBasis T q (fun _ => b) out z*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a))) :
    actualOrdinaryOneWeakGreenData S q U T D := by
  have hv (b : Fin 4) (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) :
      MemLp (actualOrdinaryOneValue S q T b) 2 (volume.restrict P) :=
    actualOrdinaryTensorCoefficient_memLp S q T (fun _ => b) P hP (hPU.trans hUQ)
      (fun out => hT b out P hP hPU)
  refine ⟨?_,?_,?_⟩
  · intro b out P hP hPU
    exact (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp' (hv b P hP hPU)
  · intro a b out P hP hPU
    apply (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.comp_memLp'
    apply MemLp.sub
    · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Model 4) AdjointModel
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]).comp_memLp' (hD P hP hPU)
    · simp only [actualOrdinaryRemainderLinear_apply]
      apply MemLp.sub
      · exact actualCompactContinuous_clm_memLp P hP _ _
          (((actualOrdinaryReferenceCoefficients_contDiffOn S q).clm_apply contDiffOn_const).continuousOn.mono
            (hPU.trans hUQ)) (hv b P hP hPU)
      · apply memLp_finsetSum
        intro c _
        have hA : ContinuousOn (fun z => christoffel S.metricData.metric q z c a b •
            ContinuousLinearMap.id ℝ AdjointModel) P :=
          ((ordinaryChristoffel_contDiffOn S.metricData.metric q c a b).continuousOn.mono
            (fun _ hz => (hUQ (hPU hz)).1)).smul continuousOn_const
        simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply] using
          actualCompactContinuous_clm_memLp P hP _ (actualOrdinaryOneValue S q T c) hA (hv c P hP hPU)
  · intro a b out test ht hc hs
    have hh := hw b out a test ht hc hs
    simp only [actualOrdinaryWeakPartialVector,map_sub,Finsupp.sub_apply,actualOrdinaryOneValue]
    rw [hh]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      by_cases hz : z ∈ tsupport test
      · exact congrArg (fun v : ℝ => v*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a))
          (ordinaryTensorCoefficient_repr S q T (fun _ => b) out z (hUQ (hs hz))).symm
      · simp only [fderiv_of_notMem_tsupport ℝ hz,ContinuousLinearMap.zero_apply,mul_zero])

def actualOrdinaryWeakTwoPairing (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (v : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (dv : Fin 4 → Fin 4 → Fin 4 → Model 4 → AdjointModel) (z : Model 4) : ℝ :=
  ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
    ordinaryRankTwoGreenWeight S.metricData.metric q a c b d z*
      (inner ℝ (D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) (v c d z)+
        inner ℝ (actualOrdinaryOneValue S q T b z)
          (ordinaryWeakTwoDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q) v dv a c d z))

theorem actualOrdinaryWeakGreen_of_data
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
    (hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (T : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hdata : actualOrdinaryOneWeakGreenData S q U T D)
    (v : Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (dv : Fin 4 → Fin 4 → Fin 4 → Model 4 → AdjointModel)
    (hv : ∀ c d out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr (v c d z) out))
    (hdv : ∀ a c d out, LocallyL2 U (fun z => ASDDomains.coefficientBasis.repr (dv a c d z) out))
    (hwv : ∀ a c d out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, ASDDomains.coefficientBasis.repr (dv a c d z) out*test z) =
        -(∫ z, ASDDomains.coefficientBasis.repr (v c d z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a)))
    (chi : Model 4 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ U) :
    Integrable (fun z => chi z*actualOrdinaryWeakTwoPairing S q T D v dv z) ∧
    Integrable (fun z => ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ a)*
        ordinaryRankTwoGreenWeight S.metricData.metric q a c b d z*
          inner ℝ (actualOrdinaryOneValue S q T b z) (v c d z)) ∧
    (∫ z, chi z*actualOrdinaryWeakTwoPairing S q T D v dv z) =
      -(∫ z, ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
        fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ a)*
          ordinaryRankTwoGreenWeight S.metricData.metric q a c b d z*
            inner ℝ (actualOrdinaryOneValue S q T b z) (v c d z)) := by
  have hB : ∀ z ∈ U, ∀ x y w,
      inner ℝ (actualOrdinaryReferenceCoefficients S q z w x) y+
        inner ℝ x (actualOrdinaryReferenceCoefficients S q z w y)=0 :=
    fun z hz x y w => actualOrdinaryReferenceCoefficients_skew S q z (hUQ hz) w x y
  simpa only [actualOrdinaryWeakPartialVector_covariant,actualOrdinaryWeakTwoPairing] using
    actualOrdinaryWeakMetricRankTwoGreen U hU ASDDomains.coefficientBasis S.metricData.metric q
      (fun z hz => (hUQ hz).1) (actualOrdinaryReferenceCoefficients S q) hB
      (actualOrdinaryOneValue S q T) (actualOrdinaryWeakPartialVector S q T D) v dv
      hdata.1 hdata.2.1 hv hdv hdata.2.2 hwv chi hchi hc hs

#print axioms actualOrdinaryWeakPartialVector_covariant
#print axioms actualOrdinaryOneWeakGreenData_of_covariant
#print axioms actualOrdinaryWeakGreen_of_data
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakGreenData
end
