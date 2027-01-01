import KnotHolonomy.ContractRevision20261030.ActualOrdinaryJetGraphEstimate
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantCoefficients

/-!
SOURCE_ONLY. No native build or recursive axiom audit.

The SAME smooth physical tensor supplies its actual recursively defined
native covariant jets on a fixed translated ordinary patch. Their scalar
coefficients are extended by zero only as L2 elements on the fixed outer
compact set. The actual connection/LC coefficient identity supplies all
defining equations of the fixed ordinary jet kernel; no weak jet equation
or higher jet of an unknown completion element is assumed.

The intended caller uses only the original smooth genuine-target core
tensors. The smooth family below does not require global jet integrability.
The restricted-energy bound and the equality with the original genuine
target classes are kept as separate quantitative edges.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter TemperedDistribution LineDeriv
open scoped Topology ContDiff Manifold BigOperators ENNReal BesselPotentialSpace SchwartzMap LineDeriv

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothJetAdmission
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.FullContracts20261013.CovariantSobolev (SmoothTensor tensorRank christoffel)
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev (LocallyL2 chartDomain connectionCoefficient)
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeModelScalarCoordinates NativeFourierRegularity
open PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryJetGraphEstimate ActualTranslatedOrdinaryTensorReadout
open ActualTranslatedOrdinaryCovariantCoefficients

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

local notation "e" => EuclideanSpace.basisFun (Fin 4) ℝ

/-- Literal actual translated coefficients of the recursively determined
native smooth jet. No new tensor or jet witness is selected. -/
def actualTranslatedOrdinarySmoothScalarJet
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (p : ℕ) (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (j : ℕ) (index : Fin (tensorRank p j) → Fin 4)
    (out : Fin coefficientDimension) : Model 4 → ℝ :=
  actualTranslatedOrdinaryScalar S side anchor c hc q
    (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val index out

theorem actualTranslatedOrdinarySmoothScalarJet_contDiffOn
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (V : Set (Model 4))
    (hV : V ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ∀ z ∈ V, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (p : ℕ) (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (j : ℕ) (index : Fin (tensorRank p j) → Fin 4)
    (out : Fin coefficientDimension) :
    ContDiffOn ℝ ∞ (actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j index out) V :=
  actualTranslatedOrdinaryScalar_contDiffOn S side anchor c hc q V hV hend _
    (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).property index out

include hS in
/-- Classical derivative of the SAME translated j-th jet. The next
native jet, original connection and original LC correction all remain. -/
theorem actualTranslatedOrdinarySmoothScalarJet_fderiv
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (p : ℕ) (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (j : ℕ) (i : Fin 4) (index : Fin (tensorRank p j) → Fin 4)
    (out : Fin coefficientDimension) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val) :
    fderiv ℝ (actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j index out) z (e i) =
      actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT (j+1) (Fin.cons i index) out z -
      (∑ input : Fin coefficientDimension,
        connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis q i out input z *
          actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j index input z) +
      ∑ slot : Fin (tensorRank p j), ∑ l : Fin 4,
        christoffel S.metricData.metric q z l i (index slot) *
          actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j
            (Function.update index slot l) out z := by
  have he := actualTranslatedOrdinaryScalar_covariant_formula S hS side anchor c hc q
    (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).val
    (nativeSmoothTensorJet AdjointModel coefficientBasis S.metricData.metric
      S.nativeAdjoint.val S.nativeAdjoint.property.1 T hT j).property
    z hz hend ht i index out
  change actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT (j+1)
      (Fin.cons i index) out z =
    fderiv ℝ (actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j index out) z (e i) +
      (∑ input : Fin coefficientDimension,
        connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis q i out input z *
          actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j index input z) -
      ∑ slot : Fin (tensorRank p j), ∑ l : Fin 4,
        christoffel S.metricData.metric q z l i (index slot) *
          actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j
            (Function.update index slot l) out z at he
  linarith

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q : ASDGeometry.Complement S.completion) (Q : Set (Model 4))
  (hQ : IsCompact Q) (hsub : Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ∀ z ∈ Q, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z ∈ Q, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)

include hQ hsub hend in
private theorem jet_indicator_memLp
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension) :
    MemLp (Q.indicator (fun z => (actualTranslatedOrdinarySmoothScalarJet
      S side anchor c hc q p T hT j.val index out z : ℂ))) 2 volume := by
  rw [memLp_indicator_iff_restrict hQ.measurableSet]
  exact (nativeContinuousOn_compact_memLp Q hQ _
    (actualTranslatedOrdinarySmoothScalarJet_contDiffOn S side anchor c hc q Q hsub hend
      p T hT j.val index out).continuousOn).ofReal

def actualTranslatedOrdinarySmoothJetArray
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T) :
    ActualNormalJetCarrier p k :=
  fun j index out => (jet_indicator_memLp S side anchor q Q hQ hsub hend
    c hc p k T hT j index out).toLp _

theorem actualTranslatedOrdinarySmoothJetArray_ae
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension) :
    (actualTranslatedOrdinarySmoothJetArray S side anchor q Q hQ hsub hend
      c hc p k T hT j index out : Model 4 → ℂ) =ᵐ[volume]
      Q.indicator (fun z => (actualTranslatedOrdinarySmoothScalarJet
        S side anchor c hc q p T hT j.val index out z : ℂ)) :=
  MemLp.coeFn_toLp _

variable (U : Set (Model 4)) (hU : IsOpen U) (hUQ : U ⊆ Q)

include hsub hend hUQ in
private theorem jet_cutoff_memLp
    (c : ℝ) (hc : 0 ≤ c) (p : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (j : ℕ) (index : Fin (tensorRank p j) → Fin 4) (out : Fin coefficientDimension)
    (psi : ActualNormalCompactTest U) :
    MemLp (fun z => psi.fn z * actualTranslatedOrdinarySmoothScalarJet
      S side anchor c hc q p T hT j index out z) 2 volume := by
  apply nativeLocallyL2_compact_mul_memLp U _ psi.fn ?_
    (tsupport psi.fn) psi.compact psi.subset psi.smooth.continuous.continuousOn
    (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  intro P hP hPU
  exact nativeContinuousOn_compact_memLp P hP _
    ((actualTranslatedOrdinarySmoothScalarJet_contDiffOn S side anchor c hc q U
      (hUQ.trans hsub) (fun z hz => hend z (hUQ hz)) p T hT j index out).continuousOn.mono hPU)

include hUQ in
theorem actualTranslatedOrdinarySmoothJetArray_cutoff_distribution
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T)
    (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension)
    (psi : ActualNormalCompactTest U)
    (hLp : MemLp (fun z => psi.fn z * actualTranslatedOrdinarySmoothScalarJet
      S side anchor c hc q p T hT j.val index out z) 2 volume) :
    actualNormalJetCutoff p k j index out psi.fn
      (actualTranslatedOrdinarySmoothJetArray S side anchor q Q hQ hsub hend c hc p k T hT) =
      nativeRealL2Distribution (fun z => psi.fn z * actualTranslatedOrdinarySmoothScalarJet
        S side anchor c hc q p T hT j.val index out z) hLp := by
  ext test
  change (smulLeftCLM ℂ (fun z => (psi.fn z : ℂ))
    (Lp.toTemperedDistribution (actualTranslatedOrdinarySmoothJetArray S side anchor q
      Q hQ hsub hend c hc p k T hT j index out))) test = _
  rw [TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply,
    nativeRealL2Distribution_apply]
  apply integral_congr_ae
  filter_upwards [actualTranslatedOrdinarySmoothJetArray_ae S side anchor q Q hQ hsub hend
    c hc p k T hT j index out] with z hz
  rw [SchwartzMap.smulLeftCLM_apply_apply psi.complex_temperate,hz]
  simp only [smul_eq_mul,Complex.ofReal_mul]
  by_cases hzQ : z ∈ Q
  · rw [Set.indicator_of_mem hzQ]
    ring
  · have hzpsi : psi.fn z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hzQ (hUQ (psi.subset h)))
    simp only [Set.indicator_of_notMem hzQ,hzpsi,Complex.ofReal_zero,zero_mul,mul_zero]

include hS ht hU hUQ in
/-- Actual smooth jet admission, with no independent derivative equation
as input. In the intended application T is an original genuine target
core tensor; no unknown pair's higher jets are used here. -/
theorem actualTranslatedOrdinarySmoothJetArray_mem_domain
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (T : CovariantTensor S.bundle p) (hT : SmoothTensor AdjointModel T) :
    actualTranslatedOrdinarySmoothJetArray S side anchor q Q hQ hsub hend c hc p k T hT ∈
      ActualOrdinaryJetDomain S q U p k := by
  let x := actualTranslatedOrdinarySmoothJetArray S side anchor q Q hQ hsub hend c hc p k T hT
  let f (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) :=
    actualTranslatedOrdinarySmoothScalarJet S side anchor c hc q p T hT j.val index out
  let cut (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) (psi : ActualNormalCompactTest U) : Model 4 → ℝ :=
    fun z => psi.fn z * f j index out z
  have hcut (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) (psi : ActualNormalCompactTest U) : MemLp (cut j index out psi) 2 volume :=
    jet_cutoff_memLp S side anchor q Q hsub hend U hUQ c hc p T hT j.val index out psi
  have hembed (j : Fin (k+1)) (index : Fin (tensorRank p j.val) → Fin 4)
      (out : Fin coefficientDimension) (psi : ActualNormalCompactTest U) :
      actualNormalJetCutoff p k j index out psi.fn x =
        nativeRealL2Distribution (cut j index out psi) (hcut j index out psi) :=
    actualTranslatedOrdinarySmoothJetArray_cutoff_distribution S side anchor q Q hQ hsub hend U hUQ
      c hc p k T hT j index out psi (hcut j index out psi)
  change actualOrdinaryJetConstraints S q U p k x =
    (fun _ _ _ _ _ => (0 : 𝓢'(Model 4,ℂ)))
  funext j i index out psi
  change (∂_{e i} (actualNormalJetCutoff p k j.castSucc index out psi.fn x) -
    (actualOrdinaryJetPartial S q p k j i index out psi.fn x +
      actualNormalJetCutoff p k j.castSucc index out (psi.derivative i).fn x)) = 0
  apply sub_eq_zero.mpr
  let df := fun z => fderiv ℝ (f j.castSucc index out) z (e i)
  have hf := actualTranslatedOrdinarySmoothScalarJet_contDiffOn S side anchor c hc q U
    (hUQ.trans hsub) (fun z hz => hend z (hUQ hz)) p T hT j.val index out
  have hfL : LocallyL2 U (f j.castSucc index out) := by
    intro P hP hPU
    exact nativeContinuousOn_compact_memLp P hP _ (hf.continuousOn.mono hPU)
  have hdfL : LocallyL2 U df := by
    intro P hP hPU
    exact nativeContinuousOn_compact_memLp P hP _
      (((hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const).mono hPU)
  have hd := nativeLocalWeakDirectional_cutoff_distribution U (f j.castSucc index out) df
    (e i) hfL hdfL (nativeLocalSmooth_partial_test_identity U hU _ hf (e i))
    psi.fn psi.smooth psi.compact psi.subset
  dsimp only at hd
  rw [hembed j.castSucc index out psi,hd]
  let psiB (input : Fin coefficientDimension) : ActualNormalCompactTest U :=
    psi.mulLocal hU (connectionCoefficient AdjointModel S.nativeAdjoint.val coefficientBasis q i out input)
      ((nativeConnectionCoefficient_contDiffOn AdjointModel S.nativeAdjoint.val coefficientBasis
        S.nativeAdjoint.property.1 q i out input).mono (hUQ.trans hsub))
  let psiG (slot : Fin (tensorRank p j.val)) (l : Fin 4) : ActualNormalCompactTest U :=
    psi.mulLocal hU (fun z => christoffel S.metricData.metric q z l i (index slot))
      ((nativeChristoffel_contDiffOn S.metricData.metric q l i (index slot)).mono
        ((hUQ.trans hsub).trans inter_subset_left))
  let Bsum : Model 4 → ℝ := fun z => ∑ input, cut j.castSucc index input (psiB input) z
  let Gsum : Model 4 → ℝ := fun z => ∑ slot, ∑ l,
    cut j.castSucc (Function.update index slot l) out (psiG slot l) z
  have hBsum : MemLp Bsum 2 volume := memLp_finsetSum Finset.univ
    (fun input _ => hcut _ _ _ (psiB input))
  have hGsum : MemLp Gsum 2 volume := memLp_finsetSum Finset.univ
    (fun slot _ => memLp_finsetSum Finset.univ (fun l _ => hcut _ _ _ (psiG slot l)))
  let a : Model 4 → ℝ := (cut j.succ (Fin.cons i index) out psi - Bsum) + Gsum +
    cut j.castSucc index out (psi.derivative i)
  have ha : MemLp a 2 volume := (((hcut _ _ _ psi).sub hBsum).add hGsum).add
    (hcut _ _ _ (psi.derivative i))
  have hformula (z : Model 4) : psi.fn z * df z +
      fderiv ℝ psi.fn z (e i) * f j.castSucc index out z = a z := by
    by_cases hz : z ∈ U
    · have hp := actualTranslatedOrdinarySmoothScalarJet_fderiv S hS side anchor c hc q
        p T hT j.val i index out z (hsub (hUQ hz)) (hend z (hUQ hz)) (ht z (hUQ hz))
      change df z = _ at hp
      rw [hp]
      simp only [a,cut,Bsum,Gsum,psiB,psiG,ActualNormalCompactTest.mulLocal,
        ActualNormalCompactTest.derivative,Pi.add_apply,Pi.sub_apply,f,
        mul_add,mul_sub,Finset.mul_sum,mul_assoc,Fin.val_castSucc,Fin.val_succ]
    · have hp0 : psi.fn z = 0 := image_eq_zero_of_notMem_tsupport
        (fun hp => hz (psi.subset hp))
      simp only [a,cut,Bsum,Gsum,psiB,psiG,ActualNormalCompactTest.mulLocal,
        ActualNormalCompactTest.derivative,Pi.add_apply,Pi.sub_apply,hp0,
        zero_mul,Finset.sum_const_zero,sub_zero,zero_add]
  have hsumB : nativeRealL2Distribution Bsum hBsum =
      ∑ input, actualNormalJetCutoff p k j.castSucc index input (psiB input).fn x := by
    rw [nativeRealL2Distribution_finsetSum Finset.univ
      (fun input => cut j.castSucc index input (psiB input))
      (fun input => hcut _ _ _ (psiB input))]
    apply Finset.sum_congr rfl
    intro input _
    exact (hembed j.castSucc index input (psiB input)).symm
  have hsumG : nativeRealL2Distribution Gsum hGsum =
      ∑ slot, ∑ l, actualNormalJetCutoff p k j.castSucc
        (Function.update index slot l) out (psiG slot l).fn x := by
    rw [nativeRealL2Distribution_finsetSum Finset.univ
      (fun slot z => ∑ l, cut j.castSucc (Function.update index slot l) out (psiG slot l) z)
      (fun slot => memLp_finsetSum Finset.univ (fun l _ => hcut _ _ _ (psiG slot l)))]
    apply Finset.sum_congr rfl
    intro slot _
    rw [nativeRealL2Distribution_finsetSum Finset.univ
      (fun l => cut j.castSucc (Function.update index slot l) out (psiG slot l))
      (fun l => hcut _ _ _ (psiG slot l))]
    apply Finset.sum_congr rfl
    intro l _
    exact (hembed j.castSucc (Function.update index slot l) out (psiG slot l)).symm
  rw [nativeRealL2Distribution_ae_congr _ a _ ha (Eventually.of_forall hformula)]
  change nativeRealL2Distribution
    ((cut j.succ (Fin.cons i index) out psi-Bsum)+Gsum+
      cut j.castSucc index out (psi.derivative i)) _ = _
  rw [nativeRealL2Distribution_add _ _ (((hcut j.succ (Fin.cons i index) out psi).sub hBsum).add hGsum)
      (hcut j.castSucc index out (psi.derivative i)),
    nativeRealL2Distribution_add _ _ ((hcut j.succ (Fin.cons i index) out psi).sub hBsum) hGsum,
    nativeRealL2Distribution_sub _ _ (hcut j.succ (Fin.cons i index) out psi) hBsum,
    hsumB,hsumG,← hembed j.succ (Fin.cons i index) out psi,
    ← hembed j.castSucc index out (psi.derivative i)]
  simp only [actualOrdinaryJetPartial,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,psiB,psiG,ActualNormalCompactTest.mulLocal]
  rfl

#print axioms actualTranslatedOrdinarySmoothScalarJet_contDiffOn
#print axioms actualTranslatedOrdinarySmoothScalarJet_fderiv
#print axioms actualTranslatedOrdinarySmoothJetArray_cutoff_distribution
#print axioms actualTranslatedOrdinarySmoothJetArray_mem_domain
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothJetAdmission
end
