import KnotHolonomy.ContractRevision20261029.ActualNormalTransposeH1Tests

set_option synthInstance.maxHeartbeats 1000000

/-! A finite-coordinate receiver for the literal covariant tensor in an
ordinary chart. Genuine prescribed weak partials, together with the full
value-linear lower operator, give the exact tensor cutoff identity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualFiniteCovariantTensorTests
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualNormalTransposeScalarFlux ActualNormalCoordinateTensorUnits
open ActualNormalTransposePairingOperators ActualNormalTransposeH1Tests
open ActualWeakFluxPrescribedTests ActualWeakFluxH1Tests

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

def actualTensorValueCoefficient (T : NormalOneTensor) (b : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) : ℝ :=
  ASDDomains.coefficientBasis.repr (T (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) out

def actualTensorPartialCoefficient (L : NormalOneTensor →L[ℝ] NormalTwoTensor)
    (T : NormalOneTensor) (D : NormalTwoTensor) (a b : Fin 4)
    (out : Fin ASDDomains.coefficientDimension) : ℝ :=
  ASDDomains.coefficientBasis.repr
    ((D-L T) ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) out

def actualTensorPrincipalFlux (J : NormalTwoTensor →L[ℝ] ℝ) (E : NormalOneTensor) (a : Fin 4) : ℝ :=
  J (actualCoordinateDerivativeTensor (fun d => if d=a then 1 else 0) E)

theorem actualTensorPrincipalFlux_sum (J : NormalTwoTensor →L[ℝ] ℝ)
    (E : NormalOneTensor) (df : Fin 4 → ℝ) :
    J (actualCoordinateDerivativeTensor df E) = ∑ a : Fin 4, actualTensorPrincipalFlux J E a*df a := by
  classical
  have he : actualCoordinateDerivativeTensor df E = ∑ a : Fin 4,
      df a • actualCoordinateDerivativeTensor (fun d => if d=a then 1 else 0) E := by
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
    rw [hv]
    simp only [actualCoordinateDerivativeTensor_apply,ContinuousMultilinearMap.sum_apply,
      ContinuousMultilinearMap.smul_apply]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [Finset.sum_smul,smul_smul,mul_comm]
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul,smul_eq_mul]
  exact mul_comm _ _

theorem actualTensorCutoff_expansion (L : NormalOneTensor →L[ℝ] NormalTwoTensor)
    (T : NormalOneTensor) (D : NormalTwoTensor) (c : ℝ) (dc : Fin 4 → ℝ) :
    c • D+actualCoordinateDerivativeTensor dc T =
      ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
        (actualCoordinateDerivativeTensor
          (fun a => c*actualTensorPartialCoefficient L T D a b out+dc a*actualTensorValueCoefficient T b out)
          (actualCoordinateOneUnit b out)+
        (c*actualTensorValueCoefficient T b out) • L (actualCoordinateOneUnit b out)) := by
  have hL : L T = ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      actualTensorValueCoefficient T b out • L (actualCoordinateOneUnit b out) := by
    conv_lhs => rw [actualCoordinateOneTensor_expansion T]
    simp only [map_sum,map_smul,actualTensorValueCoefficient]
  have hD (v w : Model 4) : D ![v,w] = ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      ((∑ a : Fin 4, v a*actualTensorPartialCoefficient L T D a b out) •
        actualCoordinateOneUnit b out (fun _ => w)+
        actualTensorValueCoefficient T b out • L (actualCoordinateOneUnit b out) ![v,w]) := by
    calc
      _ = ((D-L T)+L T) ![v,w] := by rw [sub_add_cancel]
      _ = _ := by
        rw [ContinuousMultilinearMap.add_apply,actualCoordinateTwoTensor_expansion]
        rw [congrArg (fun R : NormalTwoTensor => R ![v,w]) hL]
        simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
          Finset.sum_add_distrib,actualTensorPartialCoefficient]
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply,
    actualCoordinateDerivativeTensor_apply,hD]
  have ht : T (fun _ => v 1) = ∑ b : Fin 4, ∑ out : Fin ASDDomains.coefficientDimension,
      actualTensorValueCoefficient T b out • actualCoordinateOneUnit b out (fun _ => v 1) := by
    conv_lhs => rw [actualCoordinateOneTensor_expansion T]
    simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,actualTensorValueCoefficient]
  rw [ht]
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.add_apply,
    ContinuousMultilinearMap.smul_apply,actualCoordinateDerivativeTensor_apply,Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro out _
  have he : (∑ a : Fin 4, v 0 a*(c*actualTensorPartialCoefficient L T D a b out+
      dc a*actualTensorValueCoefficient T b out)) =
      c*(∑ a : Fin 4, v 0 a*actualTensorPartialCoefficient L T D a b out)+
        (∑ a : Fin 4, v 0 a*dc a)*actualTensorValueCoefficient T b out := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> ring
  rw [he]
  module

theorem actualFiniteCovariantTensor_prescribed_test
    (U : Set (Model 4)) (hU : IsOpen U)
    (L : Model 4 → NormalOneTensor →L[ℝ] NormalTwoTensor)
    (J : Model 4 → NormalTwoTensor →L[ℝ] ℝ) (V : Model 4 → NormalOneTensor →L[ℝ] ℝ)
    (hflux : ∀ E a, LocallyL2 U (fun z => actualTensorPrincipalFlux (J z) E a))
    (hlower : ∀ E, LocallyL2 U (fun z => J z (L z E)))
    (hvalue : ∀ E, LocallyL2 U (fun z => V z E))
    (hweak : ∀ (E : NormalOneTensor) (test : Model 4 → ℝ), ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ U →
      (∫ z, (V z E+J z (L z E))*test z) =
        -(∑ a : Fin 4, ∫ z, actualTensorPrincipalFlux (J z) E a*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a)))
    (T : Model 4 → NormalOneTensor) (D : Model 4 → NormalTwoTensor)
    (hf : ∀ b out, LocallyL2 U (fun z => actualTensorValueCoefficient (T z) b out))
    (hdf : ∀ a b out, LocallyL2 U (fun z => actualTensorPartialCoefficient (L z) (T z) (D z) a b out))
    (hwf : ∀ a b out (test : Model 4 → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U →
      (∫ z, actualTensorPartialCoefficient (L z) (T z) (D z) a b out*test z) =
        -(∫ z, actualTensorValueCoefficient (T z) b out*
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a)))
    (eta : Model 4 → ℝ) (heta : ContDiff ℝ ∞ eta) (hceta : HasCompactSupport eta)
    (hseta : tsupport eta ⊆ U) :
    Integrable (fun z => V z (eta z • T z)) ∧
      Integrable (fun z => J z (actualNormalCovariantCutoffTensor eta T D z)) ∧
      (∫ z, J z (actualNormalCovariantCutoffTensor eta T D z)) = -(∫ z, V z (eta z • T z)) := by
  let I := Fin 4 × Fin ASDDomains.coefficientDimension
  let E (j : I) := actualCoordinateOneUnit j.1 j.2
  let f (j : I) (z : Model 4) := actualTensorValueCoefficient (T z) j.1 j.2
  let df (j : I) (a : Fin 4) (z : Model 4) := actualTensorPartialCoefficient (L z) (T z) (D z) a j.1 j.2
  let flux (j : I) (a : Fin 4) (z : Model 4) := actualTensorPrincipalFlux (J z) (E j) a
  let lower (j : I) (z : Model 4) := J z (L z (E j))
  let value (j : I) (z : Model 4) := V z (E j)
  let source (j : I) (z : Model 4) := value j z+lower j z
  let dcut (j : I) (a : Fin 4) (z : Model 4) := eta z*df j a z+
    fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 4) ℝ a)*f j z
  let jet (j : I) (z : Model 4) := (∑ a : Fin 4, flux j a z*dcut j a z)+lower j z*(eta z*f j z)
  have hw (j : I) := actualLocalFlux_compact_prescribed_test (fun a : Fin 4 => a) U hU
    (flux j) (source j) (hflux (E j)) (fun P hP hPU => (hvalue (E j) P hP hPU).add (hlower (E j) P hP hPU))
    (hweak (E j)) eta heta hceta hseta (f j) (df j) (hf j.1 j.2)
      (fun a => hdf a j.1 j.2) (fun a => hwf a j.1 j.2)
  have hcf (j : I) : MemLp (fun z => eta z*f j z) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U (f j) eta (hf j.1 j.2) (tsupport eta) hceta hseta
      heta.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hcfs (j : I) : support (fun z => eta z*f j z) ⊆ tsupport eta := by
    intro z hz
    by_contra hh
    exact hz (by change eta z*f j z=0; rw [image_eq_zero_of_notMem_tsupport hh,zero_mul])
  have hlo (j : I) : Integrable (fun z => lower j z*(eta z*f j z)) :=
    actualSupportedLocalL2_pairing_integrable (tsupport eta) (isClosed_tsupport eta).measurableSet
      (lower j) _ (hlower (E j) (tsupport eta) hceta hseta) (hcf j) (hcfs j)
  have hval (j : I) : Integrable (fun z => value j z*(eta z*f j z)) := by
    apply ((hw j).1.sub (hlo j)).congr
    filter_upwards [] with z
    dsimp only [source,Pi.sub_apply]
    ring
  have hjet (j : I) : Integrable (jet j) :=
    (integrable_finsetSum Finset.univ (fun a _ => (hw j).2.1 a)).add (hlo j)
  have hvpoint : (fun z => V z (eta z • T z)) = fun z => ∑ j : I, value j z*(eta z*f j z) := by
    funext z
    rw [map_smul,actualCoordinateOneTensor_expansion (T z)]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro out _
    dsimp only [value,E,f,actualTensorValueCoefficient]
    ring
  have hjpoint : (fun z => J z (actualNormalCovariantCutoffTensor eta T D z)) =
      fun z => ∑ j : I, jet j z := by
    funext z
    rw [actualNormalCovariantCutoffTensor,actualTensorCutoff_expansion (L z) (T z) (D z)]
    simp only [map_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro out _
    dsimp only [jet,flux,lower,E,f,df,dcut]
    rw [map_add,map_smul,smul_eq_mul,actualTensorPrincipalFlux_sum]
    ring
  have hunit (j : I) : (∫ z, jet j z) = -(∫ z, value j z*(eta z*f j z)) := by
    have he := (hw j).2.2
    have hsrc : (fun z => source j z*(eta z*f j z)) =
        fun z => value j z*(eta z*f j z)+lower j z*(eta z*f j z) := by
      funext z
      dsimp only [source]
      ring
    rw [hsrc,integral_add (hval j) (hlo j)] at he
    change (∫ z, (∑ a : Fin 4, flux j a z*dcut j a z)+lower j z*(eta z*f j z)) = _
    rw [integral_add (integrable_finsetSum Finset.univ (fun a _ => (hw j).2.1 a)) (hlo j),
      integral_finsetSum Finset.univ (fun a _ => (hw j).2.1 a)]
    linarith only [he]
  rw [hvpoint,hjpoint]
  refine ⟨integrable_finsetSum Finset.univ (fun j _ => hval j),
    integrable_finsetSum Finset.univ (fun j _ => hjet j),?_⟩
  rw [integral_finsetSum Finset.univ (fun j _ => hjet j),
    integral_finsetSum Finset.univ (fun j _ => hval j),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => hunit j)

#print axioms actualTensorPrincipalFlux_sum
#print axioms actualTensorCutoff_expansion
#print axioms actualFiniteCovariantTensor_prescribed_test
end KnotHolonomy.ContractRevision20261029.ActualFiniteCovariantTensorTests
end
