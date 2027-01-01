import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakGreenData
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeTestAlgebra
import KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangleLocal

/-! Genuine compact time Green tests for the SAME ordinary covariant D.
Only the smooth compact comparison tensor is differentiated. The metric
dual is the original physical parallel time field in the actual chart. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeEndParameterGeometry
open ActualOrdinaryWeakGreenData ActualOrdinaryWeakMetricGreen ActualOrdinaryGreenLowerCoefficients
open ActualOrdinaryRankTwoGreen ActualOrdinaryTimeTestAlgebra ActualOrdinaryTimeDual ActualOrdinaryEndFrame
open ActualOrdinaryReferenceCoefficients ActualSupportedEndSuspension ActualParallelTimeTestAlgebra

private theorem model_compact_cutoff
    (U K : Set (Model 4)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ chi : Model 4 → ℝ, ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ U ∧
      EqOn chi (fun _ => 1) K ∧ ∀ z ∈ K, fderiv ℝ chi z = 0 := by
  obtain ⟨W,hWo,hKW,hWc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V,hVo,hKV,hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hWo).mem_nhdsSet.mpr (fun z hz => ⟨hKU hz,hKW hz⟩))
  obtain ⟨chi,hchi,hrange,hsupp,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  have hs : tsupport chi = closure V := by rw [tsupport,hsupp]
  refine ⟨chi,hchi,?_,?_,?_,?_⟩
  · rw [HasCompactSupport,hs]
    exact hWc.of_isClosed_subset isClosed_closure (fun z hz => subset_closure (hVU hz).2)
  · rw [hs]
    exact fun z hz => (hVU hz).1
  · exact fun z hz => (hone z).mp hz
  · intro z hz
    have hm : IsLocalMax chi z := by
      apply Filter.Eventually.of_forall
      intro y
      rw [(hone z).mp hz]
      exact (hrange (mem_range_self y)).2
    exact hm.fderiv_eq_zero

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

theorem actualOrdinaryRankTwoGreen_compact_smooth
    (q : ASDGeometry.Complement S.completion)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (A : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hdata : actualOrdinaryOneWeakGreenData S q U A D)
    (v : Fin 4 → Fin 4 → Model 4 → AdjointModel) (hv : ∀ c d, ContDiff ℝ ∞ (v c d))
    (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U)
    (hs : ∀ c d, tsupport (v c d) ⊆ P) :
    let dv := fun a c d z => fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin 4) ℝ a)
    Integrable (actualOrdinaryWeakTwoPairing S q A D v dv) ∧
      (∫ z, actualOrdinaryWeakTwoPairing S q A D v dv z) = 0 := by
  let dv := fun a c d z => fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin 4) ℝ a)
  have hvc (c d out) : ContDiff ℝ ∞ (fun z => ASDDomains.coefficientBasis.repr (v c d z) out) :=
    (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.contDiff.comp (hv c d)
  have hdvc (a c d out) : ContDiff ℝ ∞ (fun z => ASDDomains.coefficientBasis.repr (dv a c d z) out) :=
    (ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.contDiff.comp
      (((hv c d).fderiv_right (by simp)).clm_apply contDiff_const)
  have hweak (a c d out) (test : Model 4 → ℝ) (ht : ContDiff ℝ ∞ test)
      (hc : HasCompactSupport test) (hts : tsupport test ⊆ U) :
      (∫ z, ASDDomains.coefficientBasis.repr (dv a c d z) out*test z) =
        -(∫ z, ASDDomains.coefficientBasis.repr (v c d z) out*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a)) := by
    have he (z) : fderiv ℝ (fun y => ASDDomains.coefficientBasis.repr (v c d y) out) z
        (EuclideanSpace.basisFun (Fin 4) ℝ a) = ASDDomains.coefficientBasis.repr (dv a c d z) out := by
      exact congrArg (fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ a))
        (((ASDDomains.coefficientBasis.coord out).toContinuousLinearMap.hasFDerivAt.comp z
          ((hv c d).differentiable (by simp) z).hasFDerivAt).fderiv)
    simpa only [he] using nativeLocalSmooth_partial_test_identity U hU _ (hvc c d out).contDiffOn
      (EuclideanSpace.basisFun (Fin 4) ℝ a) test ht hc hts
  obtain ⟨chi,hchi,hcc,hcs,hcone,hcd⟩ := model_compact_cutoff U P hU hP hPU
  have hh := actualOrdinaryWeakGreen_of_data S q U hU hUQ A D hdata v dv
    (fun c d out Q hQ hQU => nativeContinuousOn_compact_memLp Q hQ _ (hvc c d out).continuous.continuousOn)
    (fun a c d out Q hQ hQU => nativeContinuousOn_compact_memLp Q hQ _ (hdvc a c d out).continuous.continuousOn)
    hweak chi hchi hcc hcs
  have hzero (z) (hz : z ∉ P) (c d) : v c d z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hs c d h))
  have hdzero (z) (hz : z ∉ P) (a c d) : dv a c d z = 0 := by
    dsimp only [dv]
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hs c d h))]
    rfl
  have heL : (fun z => chi z*actualOrdinaryWeakTwoPairing S q A D v dv z) =
      actualOrdinaryWeakTwoPairing S q A D v dv := by
    funext z
    by_cases hz : z ∈ P
    · rw [hcone hz,one_mul]
    · simp only [actualOrdinaryWeakTwoPairing,ordinaryWeakTwoDerivative,ordinaryTwoLower,
        hzero z hz,hdzero z hz,map_zero,smul_zero,Finset.sum_const_zero,
        zero_sub,neg_zero,sub_zero,zero_add,add_zero,inner_zero_right,mul_zero]
  have heR : (fun z => ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ a)*
        ordinaryRankTwoGreenWeight S.metricData.metric q a c b d z*
          inner ℝ (actualOrdinaryOneValue S q A b z) (v c d z)) = fun _ => 0 := by
    funext z
    by_cases hz : z ∈ P
    · simp only [hcd z hz,ContinuousLinearMap.zero_apply,zero_mul,Finset.sum_const_zero]
    · simp only [hzero z hz,inner_zero_right,mul_zero,Finset.sum_const_zero]
  rw [heL,heR,integral_zero,neg_zero] at hh
  exact ⟨hh.1,hh.2.2⟩

variable (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

def actualOrdinaryModelTimeDerivative (q : ASDGeometry.Complement S.completion)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (d : Fin 4) (z : Model 4) : AdjointModel :=
  ∑ a : Fin 4, actualOrdinaryEndFrame S circle0 side anchor q z 0 a •
    ordinaryOneDerivative S.metricData.metric q (actualOrdinaryReferenceCoefficients S q)
      (fun d y => T y (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d)) a d z

def actualOrdinaryTimeGreenPairing (q : ASDGeometry.Complement S.completion)
    (A : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) (z : Model 4) : ℝ :=
  let X := actualOrdinaryEndFrame S circle0 side anchor q z 0
  ∑ b : Fin 4, ∑ d : Fin 4, ordinaryScalarGreenWeight S.metricData.metric q b d z *
    (inner ℝ (D z ![X,EuclideanSpace.basisFun (Fin 4) ℝ b])
        (T z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d))+
      inner ℝ (actualOrdinaryOneValue S q A b z) (actualOrdinaryModelTimeDerivative S circle0 side anchor q T d z))

theorem actualOrdinaryModelTimeDerivative_zero_of_notMem_tsupport
    (q : ASDGeometry.Complement S.completion)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) (hz : z ∉ tsupport T) (d : Fin 4) :
    actualOrdinaryModelTimeDerivative S circle0 side anchor q T d z=0 := by
  have hc (j : Fin 4) : (fun y => T y (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) =ᶠ[𝓝 z]
      (fun _ => (0 : AdjointModel)) := by
    filter_upwards [(isClosed_tsupport T).isOpen_compl.mem_nhds hz] with y hy
    simp only [image_eq_zero_of_notMem_tsupport hy,ContinuousMultilinearMap.zero_apply]
  have hd (j : Fin 4) : fderiv ℝ (fun y => T y (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ j)) z=0 :=
    (hc j).fderiv_eq.trans (fderiv_const_apply _)
  simp only [actualOrdinaryModelTimeDerivative,ordinaryOneDerivative,hd,ContinuousLinearMap.zero_apply,
    image_eq_zero_of_notMem_tsupport hz,ContinuousMultilinearMap.zero_apply,map_zero,
    smul_zero,Finset.sum_const_zero,zero_add,sub_zero]

theorem actualOrdinaryWeakData_timeGreen (hS : S.GeometryConditions)
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4)) (hU : IsOpen U)
    (hUQ : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (A : CovariantTensor S.bundle 1)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hdata : actualOrdinaryOneWeakGreenData S q U A D)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hT : ContDiff ℝ ∞ T) (hc : HasCompactSupport T) (hs : tsupport T ⊆ U) :
    Integrable (actualOrdinaryTimeGreenPairing S circle0 side anchor q A D T) ∧
      (∫ z, actualOrdinaryTimeGreenPairing S circle0 side anchor q A D T z)=0 := by
  let g := S.metricData.metric
  let B := actualOrdinaryReferenceCoefficients S q
  let tau := actualOrdinaryTimeDual S circle0 side anchor q
  let X := fun z => actualOrdinaryEndFrame S circle0 side anchor q z 0
  let t := fun d y => T y (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d)
  let v := fun c d z => tau c z • t d z
  let dv := fun a c d z => fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin 4) ℝ a)
  have hcoeff (d : Fin 4) : ContDiff ℝ ∞ (t d) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d)).contDiff.comp hT
  have hv (c d) : ContDiff ℝ ∞ (v c d) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact (actualOrdinaryTimeDual_contDiffAt S hS circle0 side anchor q z (hUQ hz).1
        (hUtail z hz) c).smul (hcoeff d).contDiffAt
    · apply (contDiffAt_const (c := (0 : AdjointModel))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport T).isOpen_compl.mem_nhds (fun h => hz (hs h))] with y hy
      simp only [v,t,image_eq_zero_of_notMem_tsupport hy,ContinuousMultilinearMap.zero_apply,smul_zero]
  have hvs (c d) : tsupport (v c d) ⊆ tsupport T := by
    apply closure_minimal ?_ (isClosed_tsupport T)
    intro z hz
    by_contra hn
    exact hz (by simp only [v,t,image_eq_zero_of_notMem_tsupport hn,
      ContinuousMultilinearMap.zero_apply,smul_zero])
  have hw := actualOrdinaryRankTwoGreen_compact_smooth S q U hU hUQ A D hdata
    v hv (tsupport T) hc hs hvs
  have he : actualOrdinaryWeakTwoPairing S q A D v dv =
      actualOrdinaryTimeGreenPairing S circle0 side anchor q A D T := by
    funext z
    by_cases hz : z ∈ tsupport T
    · have hd (a c d) : ordinaryWeakTwoDerivative g q B v dv a c d z =
          tau c z • ordinaryOneDerivative g q B t a d z := by
        have hh := ordinaryTwoDerivative_parallel_smul g q B tau t z
          (fun c => (actualOrdinaryTimeDual_contDiffAt S hS circle0 side anchor q z (hUQ (hs hz)).1
            (hUtail z (hs hz)) c).differentiableAt (by simp))
          (fun d => (hcoeff d).differentiable (by simp) z)
          (actualOrdinaryTimeDual_parallel S hS circle0 side anchor q z (hUQ (hs hz)).1 (hUtail z (hs hz))) a c d
        simpa only [ordinaryWeakTwoDerivative,ordinaryTwoLower,ordinaryTwoDerivative,v,dv,
          sub_eq_add_neg,add_assoc] using hh
      change (∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
        ordinaryRankTwoGreenWeight g q a c b d z *
          (inner ℝ (D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
            (tau c z • t d z)+
            inner ℝ (actualOrdinaryOneValue S q A b z) (ordinaryWeakTwoDerivative g q B v dv a c d z))) =
        ∑ b : Fin 4, ∑ d : Fin 4, ordinaryScalarGreenWeight g q b d z *
          (inner ℝ (D z ![X z,EuclideanSpace.basisFun (Fin 4) ℝ b]) (t d z)+
            inner ℝ (actualOrdinaryOneValue S q A b z) (∑ a : Fin 4, X z a • ordinaryOneDerivative g q B t a d z))
      simp_rw [hd]
      rw [ordinaryRankTwo_parallelDual_contraction g q tau (X z) z
        (actualOrdinaryTimeDual_raise S circle0 side anchor q z (hUQ (hs hz)).1)]
      simp only [← modelTwoTensor_firstSlot_basis]
    · have hvz (c d) : v c d z=0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hvs c d h))
      have hdvz (a c d) : dv a c d z=0 := by
        dsimp only [dv]
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hvs c d h))]
        rfl
      simp only [actualOrdinaryWeakTwoPairing,ordinaryWeakTwoDerivative,ordinaryTwoLower,hvz,hdvz,
        map_zero,smul_zero,Finset.sum_const_zero,zero_sub,neg_zero,sub_zero,zero_add,add_zero,inner_zero_right,mul_zero,
        actualOrdinaryTimeGreenPairing,image_eq_zero_of_notMem_tsupport hz,
        ContinuousMultilinearMap.zero_apply,
        actualOrdinaryModelTimeDerivative_zero_of_notMem_tsupport S circle0 side anchor q T z hz]
  change Integrable (actualOrdinaryWeakTwoPairing S q A D v dv) ∧
    (∫ z, actualOrdinaryWeakTwoPairing S q A D v dv z)=0 at hw
  rwa [he] at hw

#print axioms actualOrdinaryRankTwoGreen_compact_smooth
#print axioms actualOrdinaryModelTimeDerivative_zero_of_notMem_tsupport
#print axioms actualOrdinaryWeakData_timeGreen
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryTimeGreen
end
