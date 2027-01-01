import KnotHolonomy.ContractRevision20261030.ActualRegularTranslatedOrdinaryLog
import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryCovariantCoefficients
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryWeakTensorRows
import KnotHolonomy.ContractRevision20261030.FiniteLocalSmoothFormalTranspose

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY. Not elaborated, compiled, or kernel audited.

The original reference/Levi-Civita equation of the SAME smooth physical
one-form is written on a fixed ordinary baseline patch after the actual
outward end translation.  The connection and Christoffel terms are the
complete original ones.  The actual physical trace / SD2 dictionary is
used; no invariant Raw atlas or chosen-frame identity is postulated.

The only smoothness belongs to the SAME physical T supplied by the
already proved canonical smooth representative theorem.  No higher
global norm, pair-domain identification, or new final assumption is
used.  The remaining actual forcing/log combination uses the separate
smooth-pair physical output and genuine-core target witnesses.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothWeak
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeMetricCoordinates NativeModelScalarCoordinates
open NativeTensorTraceLast NativeWeakCurvatureConstruction
open PositiveWeightSupply NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryReferenceCoefficients ActualOrdinaryConnectionOperator
open ActualOrdinaryLowerRows ActualOrdinaryFrozenWeakPartials ActualOrdinaryMaximalL2
open ActualOrdinaryFourRowReadout ActualOrdinaryReadoutNaturality ActualOrdinaryCoulombCoefficients
open ActualOrdinaryRowFormalIdentification ActualFiniteWeakSourceIdentification
open ActualFiniteFormalAdjointIdentification
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryEndGeometry ActualTranslatedOrdinaryTensorReadout
open ActualTranslatedOrdinaryCovariantCoefficients ActualTranslatedOrdinaryOutputRows
open ActualRegularTranslatedOrdinaryLog FiniteLocalSmoothFormalTranspose

private theorem scalarOne_apply
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (b : Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    nativeModelScalarTensorCoefficient coefficientBasis f (fun _ => b) out z =
      coefficientBasis.repr (f z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ b)) out := rfl

private theorem scalarTwo_apply
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a b : Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    nativeModelScalarTensorCoefficient coefficientBasis f ![a,b] out z =
      coefficientBasis.repr (f z ![EuclideanSpace.basisFun (Fin 4) ℝ a,
        EuclideanSpace.basisFun (Fin 4) ℝ b]) out := by
  change coefficientBasis.repr (f z (fun i : Fin 2 =>
    EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] i))) out = _
  apply congrArg (fun v : Fin 2 → Model 4 => coefficientBasis.repr (f z v) out)
  funext i
  fin_cases i <;> rfl

private theorem scalar_principal_sum
    (a : Fin 4 → Fin 4 → ℝ)
    (D : Fin 4 → Fin coefficientDimension → Fin 4 → ℝ)
    (out : Fin coefficientDimension) :
    (∑ j : Fin 4, ∑ d : Fin 4, a j d * D j out d) =
      ∑ i : Fin 4 × Fin coefficientDimension, ∑ d : Fin 4,
        (if i.2 = out then a i.1 d else 0) * D i.1 i.2 d := by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  symm
  rw [Finset.sum_eq_single out]
  · simp only [if_true]
  · intro input _ hi
    simp only [if_neg hi,zero_mul,Finset.sum_const_zero]
  · simp

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

local notation "e" => EuclideanSpace.basisFun (Fin 4) ℝ

private def shiftedPartial
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1)
    (b : Fin 4) (out : Fin coefficientDimension) (d : Fin 4) (z : Model 4) : ℝ :=
  fderiv ℝ (actualTranslatedOrdinaryScalar S side anchor c hc q T (fun _ => b) out) z (e d)

theorem actualTranslatedOrdinaryFrozenScalar_contDiffOn
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (U : Set (Model 4))
    (hU : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ∀ z ∈ U, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (j : Fin 4) (out : Fin coefficientDimension) :
    ContDiffOn ℝ ∞ (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out) U := by
  have he : actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out =
      fun z => ∑ b : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b j *
        actualTranslatedOrdinaryScalar S side anchor c hc q T (fun _ => b) out z :=
    funext (actualTranslatedOrdinaryFrozenScalarValue_formula S side anchor c hc q z0 T j out)
  rw [he]
  apply ContDiffOn.sum
  intro b _
  exact contDiffOn_const.mul
    (actualTranslatedOrdinaryScalar_contDiffOn S side anchor c hc q U hU hend T hT (fun _ => b) out)

private theorem shiftedFrozen_fderiv
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (j : Fin 4) (out : Fin coefficientDimension) (d : Fin 4) :
    fderiv ℝ (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out) z (e d) =
      actualOrdinaryFrozenPartial S q z0 (shiftedPartial S side anchor c hc q T) j out d z := by
  have hd (b : Fin 4) : DifferentiableAt ℝ
      (actualTranslatedOrdinaryScalar S side anchor c hc q T (fun _ => b) out) z := by
    have ha := (actualTranslatedOrdinaryTensor_contDiffAt S side anchor c hc q T hT z hz hend).differentiableAt (by simp)
    have hvalue := (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 1 => Model 4) AdjointModel (fun _ => e b)).differentiableAt.comp z ha
    have hscalar := (coefficientBasis.coord out).toContinuousLinearMap.differentiableAt.comp z hvalue
    exact hscalar
  have hs := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun b _ => (hd b).hasFDerivAt.const_mul
      (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b j))
  have he : actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out =
      fun y => ∑ b : Fin 4, nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b j *
        actualTranslatedOrdinaryScalar S side anchor c hc q T (fun _ => b) out y :=
    funext (actualTranslatedOrdinaryFrozenScalarValue_formula S side anchor c hc q z0 T j out)
  rw [he]
  simpa only [actualOrdinaryFrozenPartial,shiftedPartial,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul] using
    congrArg (fun L : Model 4 →L[ℝ] ℝ => L (e d)) hs.fderiv

include hS in
private theorem shiftedFirstTensor_basis
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (a b : Fin 4) :
    actualTranslatedOrdinaryTensor S side anchor c hc q
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      z ![e a,e b] =
      (∑ out : Fin coefficientDimension,
        shiftedPartial S side anchor c hc q T b out a z • coefficientBasis out) +
      actualOrdinaryRemainderLinear S q z a b
        (fun j => actualTranslatedOrdinaryTensor S side anchor c hc q T z (fun _ => e j)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hidx : (Fin.cases a (fun _ : Fin 1 => b) : Fin 2 → Fin 4) = ![a,b] := by
    funext i
    fin_cases i <;> rfl
  have hup (l : Fin 4) : Function.update (fun _ : Fin 1 => b) 0 l = (fun _ => l) := by
    funext i
    fin_cases i
    simp
  apply coefficientBasis.repr.injective
  ext out
  have h := actualTranslatedOrdinaryScalar_covariant_formula S hS side anchor c hc q
    T hT z hz hend ht a (fun _ => b) out
  simp only [hidx,Fin.sum_univ_one,hup] at h
  rw [map_add,Finsupp.add_apply,coefficientBasis.repr_sum_self,
    actualOrdinaryRemainderLinear_apply,map_sub,Finsupp.sub_apply,
    actualOrdinaryReferenceCoefficients_basis,
    actualOrdinaryReferenceMatrix_eq_original S q a z hz,
    ordinaryReferenceOperator_repr S q z hz a]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  simpa only [actualTranslatedOrdinaryScalar,scalarOne_apply,scalarTwo_apply,
    shiftedPartial,add_sub_assoc] using h

private theorem coordinateRows_from_partials
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (v : Fin 4 → AdjointModel)
    (G : Fin 4 → Fin coefficientDimension → Fin 4 → Model 4 → ℝ)
    (z : Model 4) (r : Fin 4) (out : Fin coefficientDimension) :
    coefficientBasis.repr
      (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun a b => (∑ input : Fin coefficientDimension, G b input a z • coefficientBasis input) +
          actualOrdinaryRemainderLinear S q z a b v) r) out =
      (∑ i : Fin 4 × Fin coefficientDimension, ∑ d : Fin 4,
        actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2 d z *
          actualOrdinaryFrozenPartial S q z0 G i.1 i.2 d z) +
      ∑ i : Fin 4 × Fin coefficientDimension,
        actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2 z *
          coefficientBasis.repr (actualOrdinaryFrozenArray S q z0 v i.1) i.2 := by
  have he : (fun a b => (∑ input : Fin coefficientDimension,
      G b input a z • coefficientBasis input) + actualOrdinaryRemainderLinear S q z a b v) =
      (fun a b => ∑ j : Fin 4, nativeFrozenChartFrameInverse S.completion S.metricData.metric q z0 j b •
        (∑ input : Fin coefficientDimension,
          actualOrdinaryFrozenPartial S q z0 G j input a z • coefficientBasis input)) +
      (fun a b => actualOrdinaryRemainderLinear S q z a b v) := by
    funext a b
    rw [actualOrdinaryFrozenPartial_inverse_vector S q z0 hz0 G b a z]
    rfl
  rw [he,ordinaryFourJetReadout_add,ordinaryFourJetReadout_principal_sum,
    map_add,Finsupp.add_apply]
  have hp : coefficientBasis.repr
      (∑ j : Fin 4, ∑ d : Fin 4,
        actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z •
          (∑ input : Fin coefficientDimension,
            actualOrdinaryFrozenPartial S q z0 G j input d z • coefficientBasis input)) out =
      ∑ j : Fin 4, ∑ d : Fin 4,
        actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z *
          actualOrdinaryFrozenPartial S q z0 G j out d z := by
    change (coefficientBasis.coord out) _ = _
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    simp [Module.Basis.coord_apply,Finsupp.single_apply]
  rw [hp]
  change _ + coefficientBasis.repr (actualOrdinaryLowerRowLinear S q z0 z r v) out = _
  rw [actualOrdinaryLowerScalarMatrix_expansion S q z0 hz0]
  have hprincipal := scalar_principal_sum
    (fun j d => actualOrdinaryCoulombCoefficient S.completion S.metricData.metric q z0 r j d z)
    (fun j input d => actualOrdinaryFrozenPartial S q z0 G j input d z) out
  simpa only [actualOrdinaryScalarPrincipalCoefficient,Fintype.sum_prod_type] using
    congrArg (fun w : ℝ => w + ∑ j : Fin 4, ∑ input : Fin coefficientDimension,
      actualOrdinaryLowerScalarMatrix S q z0 r out j input z *
        coefficientBasis.repr (actualOrdinaryFrozenArray S q z0 v j) input) hprincipal

include hS in
/-- Exact unchanged first-order rows of the actual translated reference
derivative.  Every lower-order term belongs to the original connection. -/
theorem actualTranslatedOrdinarySmoothReference_row_coefficient
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (r : Fin 4) (out : Fin coefficientDimension) :
    actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0
      (nativeTensorTraceLast S.metricData.metric
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) r out z =
      finiteWeakFirstOrderValue
        (fun i : Fin 4 × Fin coefficientDimension =>
          actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
        (fun i => actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2)
        (fun i => actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T i.1 i.2)
        (fun i d y => fderiv ℝ
          (actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T i.1 i.2) y (e d)) z := by
  rw [actualTranslatedOrdinaryTensorOutput_scalarRows S hS side anchor c hc q z hz hend ht]
  have he : (fun a b => actualTranslatedOrdinaryTensor S side anchor c hc q
      (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)
      z ![e a,e b]) =
      (fun a b => (∑ input : Fin coefficientDimension,
        shiftedPartial S side anchor c hc q T b input a z • coefficientBasis input) +
      actualOrdinaryRemainderLinear S q z a b
        (fun j => actualTranslatedOrdinaryTensor S side anchor c hc q T z (fun _ => e j))) :=
    funext (fun a => funext (fun b =>
      shiftedFirstTensor_basis S hS side anchor c hc q T hT z hz hend ht a b))
  rw [he,coordinateRows_from_partials S q z0 hz0]
  simp only [finiteWeakFirstOrderValue,
    shiftedFrozen_fderiv S side anchor c hc q z0 T hT z hz hend,
    actualTranslatedOrdinaryFrozenScalarValue]

include hS in
/-- Compact tests use only the original fixed strict-tail patch.  The
actual smooth one-form itself has no compact support hypothesis. -/
theorem actualTranslatedOrdinarySmoothReference_compact_test
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ∀ z ∈ U, ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : ∀ z ∈ U, 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (c : ℝ) (hc : 0 ≤ c) (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (r : Fin 4) (out : Fin coefficientDimension)
    (psi : Model 4 → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hpc : HasCompactSupport psi) (hps : tsupport psi ⊆ U) :
    (∫ z, ∑ i : Fin 4 × Fin coefficientDimension,
      actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T i.1 i.2 z *
        finiteFormalTranspose
          (actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2)
          (actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2) psi e z) =
      ∫ z, actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0
        (nativeTensorTraceLast S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT))
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT)) r out z * psi z := by
  let a := fun i : Fin 4 × Fin coefficientDimension =>
    actualOrdinaryScalarPrincipalCoefficient S q z0 r out i.1 i.2
  let b := fun i : Fin 4 × Fin coefficientDimension =>
    actualOrdinaryLowerScalarMatrix S q z0 r out i.1 i.2
  let f := fun i : Fin 4 × Fin coefficientDimension =>
    actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T i.1 i.2
  have h := finiteFormalTranspose_localSmooth_test_identity U hU
    a (fun i d => (actualOrdinaryScalarPrincipalCoefficient_contDiffOn S q z0 r out i.1 i.2 d).mono hUc)
    b f (fun i => (actualOrdinaryLowerScalarMatrix_contDiffOn S q z0 r out i.1 i.2).continuousOn.mono hUc)
    (fun i => actualTranslatedOrdinaryFrozenScalar_contDiffOn S side anchor c hc q z0 U hUc hend T hT i.1 i.2)
    e psi hpsi hpc hps
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ U
  · rw [actualTranslatedOrdinarySmoothReference_row_coefficient S hS side anchor c hc q z0 hz0
      T hT z (hUc hz) (hend z hz) (ht z hz) r out]
  · have hp0 : psi z = 0 := image_eq_zero_of_notMem_tsupport (fun hp => hz (hps hp))
    simp only [hp0,mul_zero]

#print axioms actualTranslatedOrdinaryFrozenScalar_contDiffOn
#print axioms actualTranslatedOrdinarySmoothReference_row_coefficient
#print axioms actualTranslatedOrdinarySmoothReference_compact_test
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinarySmoothWeak
end
