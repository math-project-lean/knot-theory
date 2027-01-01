import KnotHolonomy.ContractRevision20261030.ActualTranslatedOrdinaryOutputRows
import KnotHolonomy.ContractRevision20261030.ActualRegularTranslatedNormalLog

/-!
SOURCE_ONLY. No elaboration, native execution or axiom audit.

The existing actual physical Regular logarithm identity is used in the
original ordinary chart.  Its derivative, the real inverse-chart
tangent, and the actual translated fiber map give the SAME logarithmic
row matrix for every outward shift.  The original scalar minus and SD2
conventions are supplied by the actual translated output dictionary.

Only value-level logarithmic multiplication is asserted here; the
physical one-form may be rough.  No chart-translation invariance, new
PDE, extra decay, or high-jet input is introduced.  The original
full-positive Regular profile is the one required by the intended tail
caller.  The actual smooth output and genuine-core forcing suppliers
remain separate edges of that caller.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualRegularTranslatedOrdinaryLog
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeEndTranslationSlabs NativeRiemannianParameterGram NativeCovariantCalculus
open NativeMetricCoordinates NativeTensorTraceLast NativeWeakCurvatureConstruction
open NativeModelScalarCoordinates
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261029
open ActualOrdinaryLowerRows ActualOrdinaryFourRowReadout ActualFrozenTwoTensorTrace
open KnotHolonomy.ContractRevision20261030
open ActualOrdinaryEndGeometry ActualTranslatedOrdinaryTensorReadout
open ActualTranslatedOrdinaryOutputRows ActualRegularLogLocalMatrices
open ActualRegularTranslatedNormalLog

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) :=
  S.adjoint.smoothBundle

local notation "e" => EuclideanSpace.basisFun (Fin 4) ℝ

/-- The SAME actual translated one-form, read in the original fixed
ordinary frame and the original adjoint coefficient basis. -/
def actualTranslatedOrdinaryFrozenScalarValue
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (T : CovariantTensor S.bundle 1)
    (j : Fin 4) (out : Fin coefficientDimension) (z : Model 4) : ℝ :=
  coefficientBasis.repr (actualOrdinaryFrozenArray S q z0
    (fun b => actualTranslatedOrdinaryTensor S side anchor c hc q T z (fun _ => e b)) j) out

private theorem scalarOne_apply
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (b : Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    nativeModelScalarTensorCoefficient coefficientBasis f (fun _ => b) out z =
      coefficientBasis.repr (f z (fun _ => e b)) out := rfl

theorem actualTranslatedOrdinaryFrozenScalarValue_formula
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (T : CovariantTensor S.bundle 1)
    (j : Fin 4) (out : Fin coefficientDimension) (z : Model 4) :
    actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T j out z =
      ∑ b : Fin 4,
        nativeFrozenChartFrameMatrix S.completion S.metricData.metric q z0 b j *
          actualTranslatedOrdinaryScalar S side anchor c hc q T (fun _ => b) out z := by
  simp only [actualTranslatedOrdinaryFrozenScalarValue,actualOrdinaryFrozenArray,
    fixedMatrixFrame,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    smul_eq_mul,actualTranslatedOrdinaryScalar,scalarOne_apply]

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hphi in
/-- The derivative of the SAME logarithm is expressed in the original
ordinary inverse-chart tangent.  It is independent of the shift because
the actual admitted weight has a constant logarithmic shift. -/
theorem actualRegularLog_translatedOrdinary_derivative
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    mvfderiv (𝓡 4) (fun p => Real.log (S.weight p))
        (actualTranslatedOrdinaryBase S side anchor c hc q z)
        (actualParameterTangent S.completion
          (actualTranslatedOrdinaryBase S side anchor c hc q) z (e i)) =
      fderiv ℝ (actualRegularLocalChartLog S (phi := S.weight) q) z (e i) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  rw [actualRegularLocalChartLog_fderiv S hphi q z hz i,
    actualTranslatedOrdinary_parameterTangent S side anchor c hc q z hz hend]
  exact actualRegularLog_physical_translation_derivative S hphi side anchor c hc
    ((extChartAt (𝓡 4) q).symm z) hend ht (chartFrame q z i)

include hphi in
/-- This is a value-level identity for the actual native logarithmic
tensor.  Smoothness or high derivatives of T are not required. -/
theorem actualRegularLog_translatedOrdinary_slot
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (T : CovariantTensor S.bundle 1)
    (z : Model 4) (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (i j : Fin 4) :
    actualTranslatedOrdinaryTensor S side anchor c hc q
        (nativeLogTensor S.bundle S.weight T) z ![e i,e j] =
      fderiv ℝ (actualRegularLocalChartLog S (phi := S.weight) q) z (e i) •
        actualTranslatedOrdinaryTensor S side anchor c hc q T z (fun _ => e j) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let p := actualTranslatedOrdinaryBase S side anchor c hc q z
  let A := actualParameterTangent S.completion
    (actualTranslatedOrdinaryBase S side anchor c hc q) z
  let I := actualTranslatedOrdinaryFiberMap S side anchor c hc q z
  have htwo : (fun b : Fin 2 => A (![e i,e j] b)) = ![A (e i),A (e j)] := by
    funext b
    fin_cases b <;> rfl
  have hone : (fun _ : Fin 1 => A (e j)) = ![A (e j)] := by
    funext b
    fin_cases b
    rfl
  change I (nativeLogTensor S.bundle S.weight T p (fun b => A (![e i,e j] b))) =
    fderiv ℝ (actualRegularLocalChartLog S (phi := S.weight) q) z (e i) •
      I (T p (fun _ => A (e j)))
  rw [htwo,hone,nativeLogTensor_apply,map_smul,
    actualRegularLog_translatedOrdinary_derivative S hphi side anchor c hc q z hz hend ht i]

include hphi in
/-- The translated physical scalar minus / SD2 logarithmic rows use
exactly the original fixed ordinary logarithmic coefficient matrix.
The metric and signed density in the output dictionary are unchanged. -/
theorem actualRegularLog_translatedOrdinary_rows
    (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (z0 : Model 4) (hz0 : z0 ∈ (extChartAt (𝓡 4) q).target)
    (T : CovariantTensor S.bundle 1)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hend : ((extChartAt (𝓡 4) q).symm z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime disk ((extChartAt (𝓡 4) q).symm z).val)
    (r : Fin 4) (out : Fin coefficientDimension) :
    actualTranslatedOrdinaryScalarSourceRows S side anchor c hc q z0
      (nativeTensorTraceLast S.metricData.metric (nativeLogTensor S.bundle S.weight T))
      (nativeTensorSelfDualOutput S.bundle S.metricData.metric (nativeLogTensor S.bundle S.weight T))
      r out z =
      ∑ i : Fin 4 × Fin coefficientDimension,
        actualOrdinaryLogScalarMatrix S (phi := S.weight) q z0 r out i.1 i.2 z *
          actualTranslatedOrdinaryFrozenScalarValue S side anchor c hc q z0 T i.1 i.2 z := by
  rw [actualTranslatedOrdinaryTensorOutput_scalarRows S hS side anchor c hc q z hz hend ht]
  simp only [actualRegularLog_translatedOrdinary_slot S hphi side anchor c hc q T z hz.1 hend ht]
  change coefficientBasis.repr
    (actualOrdinaryLogRowLinear S (phi := S.weight) q z0 z r
      (fun b => actualTranslatedOrdinaryTensor S side anchor c hc q T z (fun _ => e b))) out = _
  exact actualOrdinaryLogScalarMatrix_expansion S (phi := S.weight) q z0 hz0 z r out _

#print axioms actualTranslatedOrdinaryFrozenScalarValue_formula
#print axioms actualRegularLog_translatedOrdinary_derivative
#print axioms actualRegularLog_translatedOrdinary_slot
#print axioms actualRegularLog_translatedOrdinary_rows
end KnotHolonomy.ContractRevision20261030.ActualRegularTranslatedOrdinaryLog
end
