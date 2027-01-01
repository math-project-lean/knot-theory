import KnotHolonomy.ContractRevision20261029.ActualParallelTimeTestAlgebra
import KnotHolonomy.ContractRevision20261029.ContinuousWeakRectangleLocal

/-! Compact actual time tests for the SAME normal weak covariant witness.
Only the smooth comparison one-form is differentiated. The rough normal
field and D enter through their already established original weak data. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualNormalTimeGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelCovariantTensor NativeNormalCoverLeviCivita
open NativeCoverCoefficientCurvature NativeNormalCoverCovariantTensor NativeEndParameterGeometry
open ActualNormalRankTwoGreen ActualNormalRankTwoIntegration ActualMetricGreenLowerCoefficients
open ActualWeakMetricGreen ActualNormalWeakGreenData ActualMaximalNormalRoughGreen
open ActualNormalCovariantGreen ActualParallelTimeTestAlgebra
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalTimeLiftGeometry
open ActualNormalTransposeCompactSupport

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
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance modelTensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- The existing rough Green tests accept an actual compact smooth
rank-two comparison. Its value and derivative vanish outside the same
compact set, so the auxiliary cutoff has exactly zero flux. -/
theorem actualNormalRankTwoGreen_compact_smooth
    (U : Set (Model 4)) (hU : IsOpen U)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hgreen : actualNormalRankTwoGreenTests S hS s U A D)
    (v : Fin 4 → Fin 4 → Model 4 → AdjointModel) (hv : ∀ c d, ContDiff ℝ ∞ (v c d))
    (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U)
    (hs : ∀ c d, tsupport (v c d) ⊆ P) :
    let dv := fun a c d z => fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin 4) ℝ a)
    Integrable (actualNormalWeakTwoPairing S hS s A D v dv) ∧
      (∫ z, actualNormalWeakTwoPairing S hS s A D v dv z) = 0 := by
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
  have hh := hgreen v dv
    (fun c d out Q hQ hQU => nativeContinuousOn_compact_memLp Q hQ _ (hvc c d out).continuous.continuousOn)
    (fun a c d out Q hQ hQU => nativeContinuousOn_compact_memLp Q hQ _ (hdvc a c d out).continuous.continuousOn)
    hweak chi hchi hcc hcs
  have hzero (z) (hz : z ∉ P) (c d) : v c d z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hs c d h))
  have hdzero (z) (hz : z ∉ P) (a c d) : dv a c d z = 0 := by
    dsimp only [dv]
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hs c d h))]
    rfl
  have heL : (fun z => chi z*actualNormalWeakTwoPairing S hS s A D v dv z) =
      actualNormalWeakTwoPairing S hS s A D v dv := by
    funext z
    by_cases hz : z ∈ P
    · rw [hcone hz,one_mul]
    · simp only [actualNormalWeakTwoPairing,modelWeakTwoDerivative,modelTwoLower,
        hzero z hz,hdzero z hz,map_zero,smul_zero,Finset.sum_const_zero,
        zero_sub,neg_zero,sub_zero,zero_add,add_zero,inner_zero_right,mul_zero]
  have heR : (fun z => ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
      fderiv ℝ chi z (EuclideanSpace.basisFun (Fin 4) ℝ a)*
        modelRankTwoGreenWeight (actualAtlasCoverSmoothMetric S hS s) a c b d z*
          inner ℝ (actualNormalOneValue A b z) (v c d z)) = fun _ => 0 := by
    funext z
    by_cases hz : z ∈ P
    · simp only [hcd z hz,ContinuousLinearMap.zero_apply,zero_mul,Finset.sum_const_zero]
    · simp only [hzero z hz,inner_zero_right,mul_zero,Finset.sum_const_zero]
  rw [heL,heR,integral_zero,neg_zero] at hh
  exact ⟨hh.1,hh.2.2⟩

variable (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

def actualNormalTimeGreenPairing
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) : ℝ :=
  let X := actualNormalEndFrameExtension S hS s circle0 side anchor z 0
  ∑ b : Fin 4, ∑ d : Fin 4, modelScalarGreenWeight (actualAtlasCoverSmoothMetric S hS s) b d z *
    (inner ℝ (D z ![X,EuclideanSpace.basisFun (Fin 4) ℝ b]) (actualNormalOneValue T d z)+
      inner ℝ (actualNormalOneValue A b z) (actualReferenceCoverCovariantTensor S hS s T z
        ![X,EuclideanSpace.basisFun (Fin 4) ℝ d]))

/-- SAME normal D tested in the actual variable time direction. All
parallelness, fiber/metric compatibility and compact integrability are
proved from the original geometry and existing genuine weak data. -/
theorem actualNormalWeakData_timeGreen
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUoff : U ⊆ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hdata : actualNormalOneWeakGreenData S hS s U A D)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (hT : ContDiff ℝ ∞ T) (hc : HasCompactSupport T) (hs : tsupport T ⊆ U) :
    Integrable (actualNormalTimeGreenPairing S hS s circle0 side anchor A D T) ∧
      (∫ z, actualNormalTimeGreenPairing S hS s circle0 side anchor A D T z) = 0 := by
  let g := actualAtlasCoverSmoothMetric S hS s
  let B := referenceCoverCoefficients S hS s
  let X := fun z => actualNormalEndFrameExtension S hS s circle0 side anchor z 0
  let v := fun c d z => modelMetricTimeDual g X c z • oneCoefficient T d z
  let dv := fun a c d z => fderiv ℝ (v c d) z (EuclideanSpace.basisFun (Fin 4) ℝ a)
  have hcoeff (d : Fin 4) : ContDiff ℝ ∞ (oneCoefficient T d) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ d)).contDiff.comp hT
  have hv (c d) : ContDiff ℝ ∞ (v c d) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ U
    · exact (modelMetricTimeDual_contDiffAt g X z
        (actualNormalTimeLift_contDiffAt S hS s circle0 side anchor ⟨z,hUoff hz⟩
          (hUtail ⟨z,hUoff hz⟩ hz)) c).smul (hcoeff d).contDiffAt
    · apply (contDiffAt_const (c := (0 : AdjointModel))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport T).isOpen_compl.mem_nhds (fun h => hz (hs h))] with y hy
      simp only [v,oneCoefficient,image_eq_zero_of_notMem_tsupport hy,ContinuousMultilinearMap.zero_apply,smul_zero]
  have hvs (c d) : tsupport (v c d) ⊆ tsupport T := by
    apply closure_minimal ?_ (isClosed_tsupport T)
    intro z hz
    by_contra hn
    exact hz (by simp only [v,oneCoefficient,image_eq_zero_of_notMem_tsupport hn,
      ContinuousMultilinearMap.zero_apply,smul_zero])
  have hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart :=
    fun z hz => (hUoff hz).1
  have hg := (actualNormalWeakGreen_of_data S hS s U hU hUc A D hdata).2
  have hw := actualNormalRankTwoGreen_compact_smooth S hS s U hU A D hg v hv (tsupport T) hc hs hvs
  have he : actualNormalWeakTwoPairing S hS s A D v dv =
      actualNormalTimeGreenPairing S hS s circle0 side anchor A D T := by
    funext z
    by_cases hz : z ∈ tsupport T
    · have hX := actualNormalTimeLift_contDiffAt S hS s circle0 side anchor ⟨z,hUoff (hs hz)⟩
        (hUtail ⟨z,hUoff (hs hz)⟩ (hs hz))
      have hp := actualNormalTimeLift_coordinate_parallel S hS s circle0 side anchor ⟨z,hUoff (hs hz)⟩
        (hUtail ⟨z,hUoff (hs hz)⟩ (hs hz))
      have hd (a c d) : modelWeakTwoDerivative g B v dv a c d z =
          modelMetricTimeDual g X c z • modelOneDerivative g B (oneCoefficient T) a d z := by
        have hh := modelTwoDerivative_metricTime_smul g B X (oneCoefficient T) z hX
          (fun d => (hcoeff d).differentiable (by simp) z) hp a c d
        simpa only [modelWeakTwoDerivative,modelTwoLower,modelTwoDerivative,v,dv,sub_eq_add_neg,add_assoc] using hh
      have hcov (a d) : modelOneDerivative g B (oneCoefficient T) a d z =
          actualReferenceCoverCovariantTensor S hS s T z
            ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ d] := by
        rw [oneCoefficient_covariantDerivative g B T z (hT.differentiable (by simp) z)]
        unfold actualReferenceCoverCovariantTensor
        have hh := actualModelCovariantTensor_basis g B T z ![a,d]
        convert hh.symm using 1
        congr 1
        funext i
        fin_cases i <;> rfl
      change (∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
        modelRankTwoGreenWeight g a c b d z *
          (inner ℝ (D z ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b])
            (modelMetricTimeDual g X c z • oneCoefficient T d z)+
            inner ℝ (actualNormalOneValue A b z) (modelWeakTwoDerivative g B v dv a c d z))) =
        ∑ b : Fin 4, ∑ d : Fin 4, modelScalarGreenWeight g b d z *
          (inner ℝ (D z ![X z,EuclideanSpace.basisFun (Fin 4) ℝ b]) (actualNormalOneValue T d z)+
            inner ℝ (actualNormalOneValue A b z) (actualReferenceCoverCovariantTensor S hS s T z
              ![X z,EuclideanSpace.basisFun (Fin 4) ℝ d]))
      simp_rw [hd]
      rw [modelRankTwo_metricTime_contraction]
      simp only [hcov,← modelTwoTensor_firstSlot_basis,actualNormalOneValue,oneCoefficient]
    · have hvz (c d) : v c d z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hvs c d h))
      have hdvz (a c d) : dv a c d z = 0 := by
        dsimp only [dv]
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hz (hvs c d h))]
        rfl
      simp only [actualNormalWeakTwoPairing,modelWeakTwoDerivative,modelTwoLower,hvz,hdvz,
        map_zero,smul_zero,Finset.sum_const_zero,zero_sub,neg_zero,sub_zero,zero_add,add_zero,inner_zero_right,mul_zero,
        actualNormalTimeGreenPairing,actualNormalOneValue,image_eq_zero_of_notMem_tsupport hz,
        ContinuousMultilinearMap.zero_apply,
        actualReferenceCoverCovariantTensor_zero_of_notMem_tsupport S hS s T z hz]
  change Integrable (actualNormalWeakTwoPairing S hS s A D v dv) ∧
    (∫ z, actualNormalWeakTwoPairing S hS s A D v dv z) = 0 at hw
  rwa [he] at hw

#print axioms actualNormalRankTwoGreen_compact_smooth
#print axioms actualNormalWeakData_timeGreen
end KnotHolonomy.ContractRevision20261029.ActualNormalTimeGreen
end
