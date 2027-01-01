import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryTensorReadout
import KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalSelfDualRows
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryTensorOutputRows

/-!
SOURCE_ONLY.  The actual scalar minus / twice-self-dual output dictionary
for the SAME physical end translation in an original ordinary chart.
The original metric and signed Hodge density are retained.  The signed
volume transport is the already proved actual physical end theorem,
applied to the genuine derivative image of the original chart basis.

This is pointwise algebra for arbitrary physical tensor values.  It
does not assume an invariant Raw atlas, invariant selected metric frame,
or a new differential equation.  In the intended caller the preceding
smooth-pair output theorem supplies the same physical output, while the
original genuine target supplies its finite-order forcing witnesses.
The sources are not elaborated or kernel checked yet.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryOutputRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeEndPhysicalInverse NativeRiemannianParameterGram NativeCovariantCalculus
open NativeMetricCoordinates NativeMetricTraceBasis NativeTensorTraceLast
open NativeWeakCurvatureConstruction NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualEndLocalIsometry
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryFourRowReadout ActualOrdinaryPhysicalFourRows ActualFrozenTwoTensorTrace
open ActualTranslatedNormalTensorJet
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryEndGauge ActualOrdinaryEndGeometry ActualTranslatedOrdinaryTensorReadout
open ActualTranslatedNormalSelfDualRows

private theorem scalarZero_apply
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (out : Fin coefficientDimension) (z : Model 4) :
    nativeModelScalarTensorCoefficient coefficientBasis f Fin.elim0 out z =
      coefficientBasis.repr (f z Fin.elim0) out := by
  change coefficientBasis.repr
    (f z (fun j : Fin 0 => EuclideanSpace.basisFun (Fin 4) ℝ (Fin.elim0 j))) out = _
  exact congrArg (fun v : Fin 0 → Model 4 => coefficientBasis.repr (f z v) out)
    (Subsingleton.elim _ _)

private theorem scalarTwo_apply
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (a b : Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    nativeModelScalarTensorCoefficient coefficientBasis f ![a,b] out z =
      coefficientBasis.repr (f z
        ![EuclideanSpace.basisFun (Fin 4) ℝ a,EuclideanSpace.basisFun (Fin 4) ℝ b]) out := by
  change coefficientBasis.repr
    (f z (fun j : Fin 2 => EuclideanSpace.basisFun (Fin 4) ℝ (![a,b] j))) out = _
  apply congrArg (fun v : Fin 2 → Model 4 => coefficientBasis.repr (f z v) out)
  funext j
  fin_cases j <;> rfl

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

local notation "e" => EuclideanSpace.basisFun (Fin 4) ℝ

/-- The original scalar minus / SD2 row combination applied to literal
model tensors.  Only the original fixed inverse-Gram matrix occurs. -/
def actualOrdinaryModelSourceRows
    (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (A : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) AdjointModel)
    (B : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (r : Fin 4) (z : Model 4) : AdjointModel :=
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  Fin.cases (-(A z Fin.elim0)) (fun k => (2 : ℝ) •
    (∑ a : Fin 4, ∑ b : Fin 4,
      (P a (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
        P b (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k))) • B z ![e a,e b])) r

def actualTranslatedOrdinaryScalarSourceRows
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (A : CovariantTensor S.bundle 0) (B : CovariantTensor S.bundle 2)
    (r : Fin 4) (out : Fin coefficientDimension) (z : Model 4) : ℝ :=
  coefficientBasis.repr (actualOrdinaryModelSourceRows S q z0
    (actualTranslatedOrdinaryTensor S side anchor c hc q A)
    (actualTranslatedOrdinaryTensor S side anchor c hc q B) r z) out

theorem actualTranslatedOrdinaryScalarSourceRows_formula
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion) (z0 : Model 4)
    (A : CovariantTensor S.bundle 0) (B : CovariantTensor S.bundle 2)
    (r : Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0 A B r out z =
      Fin.cases (-(actualTranslatedOrdinaryScalar S side anchor c hc q A Fin.elim0 out z))
        (fun k => 2*(∑ a : Fin 4, ∑ b : Fin 4,
          (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 a
              (ASDGeometry.pairFirst (Fin.castLE (by decide : 3 ≤ 6) k)) *
            nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b
              (ASDGeometry.pairSecond (Fin.castLE (by decide : 3 ≤ 6) k))) *
            actualTranslatedOrdinaryScalar S side anchor c hc q B ![a,b] out z)) r := by
  refine Fin.cases ?_ (fun k => ?_) r
  · simp only [actualTranslatedOrdinaryScalarSourceRows,actualOrdinaryModelSourceRows,
      Fin.cases_zero,map_neg,Finsupp.neg_apply,actualTranslatedOrdinaryScalar,scalarZero_apply]
  · simp only [actualTranslatedOrdinaryScalarSourceRows,actualOrdinaryModelSourceRows,
      Fin.cases_succ,map_smul,map_sum,Finsupp.smul_apply,Finsupp.finsetSum_apply,smul_eq_mul,
      actualTranslatedOrdinaryScalar,scalarTwo_apply]

section PhysicalPoint
variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
  (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
  (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
  (ht : 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)

private def translatedBasis : Module.Basis (Fin 4) ℝ
    (TangentSpace (𝓡 4) (actualTranslatedOrdinaryBase S side anchor c hc q z)) := by
  let G := nativePhysicalEndTranslation S.completion side anchor c hc
  let p := (extChartAt (𝓡 4) q).symm z
  let L := mfderiv (𝓡 4) (𝓡 4) G p
  have hi := actualPhysicalEndTranslation_isInvertible S.completion nu S.metricData hS.metric
    side anchor c hc p ⟨hend,ht⟩
  exact (actualChartTangentBasis q z hz.1).map
    (LinearEquiv.ofBijective L.toLinearMap hi.bijective)

private theorem translatedBasis_apply (i : Fin 4) :
    translatedBasis S hS side anchor c hc q z hz hend ht i =
      actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z (e i) := by
  change mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
    ((extChartAt (𝓡 4) q).symm z) (actualChartTangentBasis q z hz.1 i) = _
  rw [actualChartTangentBasis_apply,
    actualTranslatedOrdinary_parameterTangent S side anchor c hc q z hz.1 hend]
  rfl

private theorem translatedBasis_gram :
    (actualMetricBilinear S.metricData.metric (actualTranslatedOrdinaryBase S side anchor c hc q z)).toMatrix
      (translatedBasis S hS side anchor c hc q z hz hend ht) = chartMetric S.metricData.metric q z := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,translatedBasis_apply,translatedBasis_apply]
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j)
    (actualTranslatedOrdinaryMetric_germ S hS side anchor c hc q z hz.1 hend ht).eq_of_nhds

private theorem translatedBasis_volume :
    nativeHodgeBasisVolume S.completion S.metricData.metric
      (actualTranslatedOrdinaryBase S side anchor c hc q z)
      (translatedBasis S hS side anchor c hc q z hz hend ht) =
        nativeChartSignedDensity S.completion S.metricData.metric q z := by
  have h := actualPhysicalEndTranslation_hodgeBasisVolume S.completion nu S.metricData hS.metric
    side anchor c hc ((extChartAt (𝓡 4) q).symm z) hend ht
    (actualChartTangentBasis q z hz.1)
    (translatedBasis S hS side anchor c hc q z hz hend ht) (fun _ => rfl)
  exact h.trans (nativeHodgeBasisVolume_chart S.completion S.metricData.metric q z hz.1)

include hS hz hend ht in
private theorem translatedHodge_coefficients
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : TangentSpace (𝓡 4) (actualTranslatedOrdinaryBase S side anchor c hc q z)
      [⋀^Fin 2]→L[ℝ] W) (k : Fin 6) :
    actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt S.completion S.metricData.metric
        (actualTranslatedOrdinaryBase S side anchor c hc q z) A)
      (fun i => actualParameterTangent S.completion
        (actualTranslatedOrdinaryBase S side anchor c hc q) z (e i)) k =
      ∑ l : Fin 6, nativeChartHodgeCoefficient S.completion S.metricData.metric q z k l •
        actualTwoFormFrameCoefficient A (fun i => actualParameterTangent S.completion
          (actualTranslatedOrdinaryBase S side anchor c hc q) z (e i)) l := by
  have h := congrFun (nativeHodgeAt_basisCoefficients S.completion S.metricData.metric
    (actualTranslatedOrdinaryBase S side anchor c hc q z)
    (translatedBasis S hS side anchor c hc q z hz hend ht) A) k
  rw [translatedBasis_volume,translatedBasis_gram] at h
  simpa only [actualTwoFormFrameCoefficient,translatedBasis_apply,
    actualTwoFormCoefficientHodge,actualTwoFormCoefficientPullback,
    Finset.smul_sum,smul_smul,nativeChartHodgeCoefficient] using h

private theorem translatedTensor_twoSlot (T : CovariantTensor S.bundle 2) (v w : Model 4) :
    actualTranslatedOrdinaryTensor S side anchor c hc q T z ![v,w] =
      actualTranslatedOrdinaryFiberMap S side anchor c hc q z
        (T (actualTranslatedOrdinaryBase S side anchor c hc q z)
          ![actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z v,
            actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z w]) := by
  change actualTranslatedOrdinaryFiberMap S side anchor c hc q z
    (T (actualTranslatedOrdinaryBase S side anchor c hc q z)
      (fun a : Fin 2 => actualParameterTangent S.completion
        (actualTranslatedOrdinaryBase S side anchor c hc q) z (![v,w] a))) = _
  rw [nativeTrace_twoTuple_map]

include hS hz hend ht in
private theorem translatedTrace (T : CovariantTensor S.bundle 2) :
    actualTranslatedOrdinaryTensor S side anchor c hc q
      (nativeTensorTraceLast S.metricData.metric T) z Fin.elim0 =
      ∑ a : Fin 4, ∑ b : Fin 4, (chartMetric S.metricData.metric q z)⁻¹ a b •
        actualTranslatedOrdinaryTensor S side anchor c hc q T z ![e a,e b] := by
  let F := actualTranslatedOrdinaryBase S side anchor c hc q
  let I := actualTranslatedOrdinaryFiberMap S side anchor c hc q z
  have htrace := actualTwoTensor_metricFrame_trace_in_basis S.metricData.metric (F z)
    (translatedBasis S hS side anchor c hc q z hz hend ht) (T (F z))
  rw [translatedBasis_gram] at htrace
  have hzero (v : Fin 0 → TangentSpace (𝓡 4) (F z)) :
      nativeTensorTraceLast S.metricData.metric T (F z) v =
        ∑ i : Fin 4, T (F z) ![metricFrame S.metricData.metric (F z) i,
          metricFrame S.metricData.metric (F z) i] := by
    rw [nativeTensorTraceLast_zero]
    simp only [actualMetricTraceTensor,ContinuousMultilinearMap.constOfIsEmpty_apply,
      actualTwoTensor_trace_eq_metricFrame]
  change I (nativeTensorTraceLast S.metricData.metric T (F z)
    (fun i : Fin 0 => actualParameterTangent S.completion F z (Fin.elim0 i))) = _
  rw [hzero]
  have hs := congrArg I htrace
  simp only [map_sum,map_smul,translatedBasis_apply] at hs
  rw [map_sum]
  refine hs.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [translatedBasis_apply,translatedBasis_apply]
  exact congrArg (fun v => (chartMetric S.metricData.metric q z)⁻¹ a b • v)
    (translatedTensor_twoSlot S side anchor c hc q z T (e a) (e b)).symm

private def translatedFormCoefficients (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
    AdjointModel :=
  actualTranslatedOrdinaryFiberMap S side anchor c hc q z
    (actualTwoFormFrameCoefficient (F (actualTranslatedOrdinaryBase S side anchor c hc q z))
      (fun i => actualParameterTangent S.completion
        (actualTranslatedOrdinaryBase S side anchor c hc q) z (e i)) k)

private theorem translatedForm_frozen (z0 : Model 4)
    (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
    actualTranslatedOrdinaryFiberMap S side anchor c hc q z
      (F (actualTranslatedOrdinaryBase S side anchor c hc q z)
        ![actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z
            (fixedMatrixFrame e (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
              (ASDGeometry.pairFirst k)),
          actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z
            (fixedMatrixFrame e (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
              (ASDGeometry.pairSecond k))]) =
      nativeCoefficientMatrixAction
        (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0))
        (translatedFormCoefficients S side anchor c hc q z F) k := by
  let L := actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  have hf (i : Fin 4) : L (fixedMatrixFrame e P i) = fixedMatrixFrame (fun j => L (e j)) P i := by
    simp only [fixedMatrixFrame,map_sum,map_smul]
  change actualTranslatedOrdinaryFiberMap S side anchor c hc q z
    (F (actualTranslatedOrdinaryBase S side anchor c hc q z)
      ![L (fixedMatrixFrame e P (ASDGeometry.pairFirst k)),
        L (fixedMatrixFrame e P (ASDGeometry.pairSecond k))]) = _
  rw [hf,hf]
  unfold fixedMatrixFrame
  rw [actualTwoForm_matrix_frame_apply]
  exact congrFun (nativeCoefficientMatrixAction_linear_map (nativeExteriorTwoMatrix P)
    (actualTwoFormFrameCoefficient (F (actualTranslatedOrdinaryBase S side anchor c hc q z))
      (fun i => L (e i)))
    (actualTranslatedOrdinaryFiberMap S side anchor c hc q z).toLinearMap) k

include hS hz hend ht in
private theorem translatedHodge (F : ASDClosedGraph.TwoForm S.bundle) :
    translatedFormCoefficients S side anchor c hc q z
      (fun p => ASDGeometry.hodgeAt S.completion S.metricData.metric p (F p)) =
      nativeCoefficientMatrixAction (nativeChartHodgeCoefficient S.completion S.metricData.metric q z)
        (translatedFormCoefficients S side anchor c hc q z F) := by
  funext k
  unfold translatedFormCoefficients
  rw [translatedHodge_coefficients S hS side anchor c hc q z hz hend ht]
  simp only [nativeCoefficientMatrixAction,map_sum,map_smul]

include hS hz hend ht in
private theorem translatedSelfDual_frozen (z0 : Model 4)
    (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
    actualTranslatedOrdinaryFiberMap S side anchor c hc q z
      ((2 : ℝ) • (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F
        (actualTranslatedOrdinaryBase S side anchor c hc q z))
        ![actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z
            (fixedMatrixFrame e (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
              (ASDGeometry.pairFirst k)),
          actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z
            (fixedMatrixFrame e (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0)
              (ASDGeometry.pairSecond k))]) =
      nativeCoefficientMatrixAction
        (nativeExteriorTwoMatrix (nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0))
        (translatedFormCoefficients S side anchor c hc q z F +
          nativeCoefficientMatrixAction (nativeChartHodgeCoefficient S.completion S.metricData.metric q z)
            (translatedFormCoefficients S side anchor c hc q z F)) k := by
  let p := actualTranslatedOrdinaryBase S side anchor c hc q z
  let L := actualParameterTangent S.completion (actualTranslatedOrdinaryBase S side anchor c hc q) z
  let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
  let v := ![L (fixedMatrixFrame e P (ASDGeometry.pairFirst k)),L (fixedMatrixFrame e P (ASDGeometry.pairSecond k))]
  change actualTranslatedOrdinaryFiberMap S side anchor c hc q z
    ((2 : ℝ) • ((1/2 : ℝ) • (F p v + (ASDGeometry.hodgeAt S.completion S.metricData.metric p (F p)) v))) = _
  rw [smul_smul,show (2 : ℝ)*(1/2)=1 by norm_num,one_smul,map_add,
    translatedForm_frozen S side anchor c hc q z z0 F k,
    translatedForm_frozen S side anchor c hc q z z0
      (fun p => ASDGeometry.hodgeAt S.completion S.metricData.metric p (F p)) k,
    translatedHodge S hS side anchor c hc q z hz hend ht F,nativeCoefficientMatrixAction_map_add]
  rfl

private theorem translatedAlternating (T : CovariantTensor S.bundle 2) :
    translatedFormCoefficients S side anchor c hc q z (nativeTensorExteriorOutput S.bundle T) =
      alternatingJetCoefficients (fun i j =>
        actualTranslatedOrdinaryTensor S side anchor c hc q T z ![e i,e j]) := by
  funext k
  simp only [translatedFormCoefficients,actualTwoFormFrameCoefficient,
    nativeTensorExteriorOutput,antisymmetricDerivative_apply,map_sub,alternatingJetCoefficients,
    translatedTensor_twoSlot]

include hS hz hend ht in
/-- Exact unchanged ordinary four-row matrix for the physical output of
any rank-two tensor after a genuine outward translation. -/
theorem actualTranslatedOrdinaryTensorOutput_fourRows (z0 : Model 4)
    (T : CovariantTensor S.bundle 2) (r : Fin 4) :
    actualOrdinaryModelSourceRows S q z0
      (actualTranslatedOrdinaryTensor S side anchor c hc q (nativeTensorTraceLast S.metricData.metric T))
      (actualTranslatedOrdinaryTensor S side anchor c hc q
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)) r z =
      ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
        (fun i j => actualTranslatedOrdinaryTensor S side anchor c hc q T z ![e i,e j]) r := by
  refine Fin.cases ?_ (fun k => ?_) r
  · exact congrArg Neg.neg (translatedTrace S hS side anchor c hc q z hz hend ht T)
  · let P := nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0
    let j := Fin.castLE (by decide : 3 ≤ 6) k
    change (2 : ℝ) • (∑ a : Fin 4, ∑ b : Fin 4,
      (P a (ASDGeometry.pairFirst j)*P b (ASDGeometry.pairSecond j)) •
        actualTranslatedOrdinaryTensor S side anchor c hc q
          (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) z ![e a,e b]) = _
    rw [← twoTensor_fixed_coordinates
      (actualTranslatedOrdinaryTensor S side anchor c hc q
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) z) e P,
      translatedTensor_twoSlot,←map_smul]
    have he := translatedSelfDual_frozen S hS side anchor c hc q z hz hend ht z0
      (nativeTensorExteriorOutput S.bundle T) j
    rw [translatedAlternating] at he
    exact he

include hS hz hend ht in
theorem actualTranslatedOrdinaryTensorOutput_scalarRows (z0 : Model 4)
    (T : CovariantTensor S.bundle 2) (r : Fin 4) (out : Fin coefficientDimension) :
    actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0
      (nativeTensorTraceLast S.metricData.metric T)
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) r out z =
      coefficientBasis.repr
        (ordinaryFourJetReadout S.completion S.metricData.metric q z0 z
          (fun i j => actualTranslatedOrdinaryTensor S side anchor c hc q T z ![e i,e j]) r) out :=
  congrArg (fun v : AdjointModel => coefficientBasis.repr v out)
    (actualTranslatedOrdinaryTensorOutput_fourRows S hS side anchor c hc q z hz hend ht z0 T r)
end PhysicalPoint

#print axioms actualTranslatedOrdinaryScalarSourceRows_formula
#print axioms actualTranslatedOrdinaryTensorOutput_fourRows
#print axioms actualTranslatedOrdinaryTensorOutput_scalarRows
end KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryOutputRows
end
