import KnotHolonomy.ContractRevision20261109.SourceSpinConnection
import KnotHolonomy.ContractRevision20261021.VariationAlgebra
import KnotHolonomy.ContractRevision20261021.TensorMetricFrameTrace
import KnotHolonomy.ContractRevision20261020.NativeOriginalScalarTraceExpression
import KnotHolonomy.ContractRevision20261020.NativeHodgeSignedDensity
import KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation

/-!
The actual original weighted physical core, first jet, metric trace and Hodge
projection, expressed in a positive orthonormal frame of that same metric.
The frame is supplied pointwise from the original geometry; it is not a new
Input or an assumption on a preferred chart. No selected frame is differentiated.

The differential expression uses phi*b BEFORE the same native first jet.
It therefore retains the original weight correction. The actual source is the
E21 full-axis InputCore. This module does not identify a new global spin bundle,
change that core or its closed graph, or prove a Green/heat/index theorem.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261109.SourceActualASDCore

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261020.NativeOriginalScalarTraceExpression
open KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation
open KnotHolonomy.ContractRevision20261021.MetricTensorTraceBasis
open SourceCliffordTrace SourceASDSymbol

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

abbrev Core := KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
  S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint S.order

abbrev Regular : Prop :=
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True)

abbrev SmoothOne (a : ASDAdjoint.CovariantTensor S.bundle 1) : Prop := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a

/-- This is the existing physicalVariation, including its prescribed weight. -/
def physicalCore (b : Core S) : ASDAdjoint.CovariantTensor S.bundle 1 :=
  KnotHolonomy.ContractRevision20261021.ASDLinearization.physicalVariation
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint
    S.order S.weight b

theorem physicalCore_smooth (hRegular : Regular S) (b : Core S) :
    SmoothOne S (physicalCore S b) := by
  exact KnotHolonomy.ContractRevision20261021.VariationAlgebra.revisedPhysicalVariation_smooth
    S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint S.atlas S.measure
    S.order S.weight hRegular.1.1 b

/-- The original reference derivative and its actual tensorial realization. -/
def firstTensor (hRegular : Regular S) (b : Core S) : ASDAdjoint.CovariantTensor S.bundle 2 :=
  originalReferenceBracketFirstTensor S 0 (physicalCore S b) (physicalCore_smooth S hRegular b)

theorem firstTensor_represents (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion) (X Y : TangentSpace (𝓡 4) q)
    (s : S.bundle.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (firstTensor S hRegular b q ![X,Y]) s =
      ASDLinearization.covariantAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint 0 (physicalCore S b) q X Y s :=
  originalReferenceBracketFirstTensor_represents S 0 (physicalCore S b)
    (physicalCore_smooth S hRegular b) q X Y s

/-- Literal equality in the original adjoint fiber, with phi already inside jetAt. -/
theorem firstTensor_eq_actual_jetAt (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion) (X Y : TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    firstTensor S hRegular b q ![X,Y] =
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        (physicalCore S b) 1 q ![X,Y] := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle; let _ := S.adjoint.vectorBundle; let _ := S.adjoint.smoothBundle
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  change ASDAdjoint.AdjointFiber.toEnd _ (firstTensor S hRegular b q ![X,Y]) s = _
  rw [firstTensor_represents]
  simp [ASDLinearization.covariantAction, ASDAdjoint.AdjointFiber.toEnd]

/-- Ordinary -d*, with the original positive metric-trace convention. -/
def scalarOutput (hRegular : Regular S) (b : Core S) : ASDAdjoint.CovariantTensor S.bundle 0 :=
  nativeTensorTraceLast S.metricData.metric (firstTensor S hRegular b)

theorem scalarOutput_represents (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion) (s : S.bundle.Fiber q) :
    ASDAdjoint.AdjointFiber.toEnd _ (scalarOutput S hRegular b q (fun i => Fin.elim0 i)) s =
      ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
        S.reference S.nativeAdjoint 0 (physicalCore S b) q s :=
  originalReferenceBracketTrace_represents S 0 (physicalCore S b)
    (physicalCore_smooth S hRegular b) q s

/-- Full antisymmetrization, not the half-antisymmetrization projection. -/
def exteriorOutput (hRegular : Regular S) (b : Core S) : ASDClosedGraph.TwoForm S.bundle :=
  fun q => (2 : ℝ) • nativeAlternatingProjection (firstTensor S hRegular b q)

theorem exteriorOutput_apply (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion) (X Y : TangentSpace (𝓡 4) q) :
    exteriorOutput S hRegular b q ![X,Y] =
      firstTensor S hRegular b q ![X,Y] - firstTensor S hRegular b q ![Y,X] := by
  have hswap : (![X,Y] ∘ Equiv.swap (0 : Fin 2) 1) = ![Y,X] := by
    funext i
    fin_cases i <;> rfl
  change (2 : ℝ) • nativeAlternatingProjection (firstTensor S hRegular b q) ![X,Y] = _
  rw [nativeAlternatingProjection_apply, hswap, smul_smul]
  norm_num

/-- The explicitly constructed form represents the exact original exterior derivative. -/
theorem exteriorOutput_represents (hRegular : Regular S) (b : Core S) :
    ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
      S.measure S.reference S.nativeAdjoint 0 (physicalCore S b) (exteriorOutput S hRegular b) := by
  apply Filter.Eventually.of_forall
  intro q X Y s
  rw [exteriorOutput_apply, nativeAdjointToEnd_sub_apply, firstTensor_represents,
    firstTensor_represents]

/-- The literal original Hodge projection of that same actual exterior form. -/
def selfDualOutput (hRegular : Regular S) (b : Core S) : ASDClosedGraph.TwoForm S.bundle :=
  ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (exteriorOutput S hRegular b)

/-- Positive orthonormal bases are supplied, not postulated as a new Raw condition. -/
theorem exists_positive_orthonormal_basis (q : ASDGeometry.Complement S.completion) :
    ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q),
      (∀ i j, S.metricData.metric.tensor q (e i) (e j) = if i = j then 1 else 0) ∧
        0 < ASDGeometry.orientationForm S.completion q e := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle; let _ := S.adjoint.vectorBundle; let _ := S.adjoint.smoothBundle
  let e := KnotHolonomy.ContractRevision20261021.TensorReconstruction.metricBasis
    ASDAdjoint.AdjointModel S.metricData.metric (V := ASDAdjoint.Fiber S.bundle) q
  have he : ∀ i j, S.metricData.metric.tensor q (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    simpa only [e, KnotHolonomy.ContractRevision20261021.TensorReconstruction.metricBasis_apply]
      using KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame_orthonormal
        ASDAdjoint.AdjointModel S.metricData.metric (V := ASDAdjoint.Fiber S.bundle) q i j
  have hn : ASDGeometry.orientationForm S.completion q e ≠ 0 :=
    nativeTopForm_basis_ne_zero e _ (nativeComplementOrientation_nonvanishing S.completion q)
  by_cases hp : 0 < ASDGeometry.orientationForm S.completion q e
  · exact ⟨e, he, hp⟩
  · refine ⟨e.reindex (Equiv.swap 0 1), ?_, ?_⟩
    · intro i j
      simp only [Module.Basis.reindex_apply]
      rw [he]
      simp
    · have hswap : ASDGeometry.orientationForm S.completion q (e.reindex (Equiv.swap 0 1)) =
          -ASDGeometry.orientationForm S.completion q e := by
        have hf : (e.reindex (Equiv.swap (0 : Fin 4) 1) : Fin 4 → TangentSpace (𝓡 4) q) =
            e ∘ Equiv.swap 0 1 := by
          funext i
          rw [Module.Basis.reindex_apply]
          rfl
        rw [hf]
        exact (ASDGeometry.orientationForm S.completion q).toAlternatingMap.map_swap e (by decide)
      rw [hswap]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hn)

section PositiveFrame
variable (q : ASDGeometry.Complement S.completion)
  (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
  (he : ∀ i j, S.metricData.metric.tensor q (e i) (e j) = if i = j then 1 else 0)
  (hpos : 0 < ASDGeometry.orientationForm S.completion q e)

include he in
private theorem metricGram_in_frame :
    (actualMetricBilinear S.metricData.metric q).toMatrix e =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply]
  exact he i j

include he hpos in
/-- The genuine original Hodge tensor has the positive complementary-pair formula. -/
theorem hodgeAt_positive_frame {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W) (k : Fin 6) :
    actualTwoFormFrameCoefficient (ASDGeometry.hodgeAt S.completion S.metricData.metric q A) e k =
      actualTwoFormFrameCoefficient A e (ASDGeometry.complementaryPair k) := by
  have hG := metricGram_in_frame S q e he
  have hv : nativeHodgeBasisVolume S.completion S.metricData.metric q e = 1 := by
    rw [nativeHodgeBasisVolume_eq_signedDensity, hG, Matrix.det_one, Real.sqrt_one]
    simp [nativeScalarOrientationSign, hpos]
  have h := congrFun (nativeHodgeAt_basisCoefficients S.completion S.metricData.metric q e A) k
  rw [hv, hG, inv_one, nativeTwoFormCoefficientPullback_one, one_smul] at h
  exact h

include he in
theorem scalarOutput_positive_frame (hRegular : Regular S) (b : Core S) :
    scalarOutput S hRegular b q (fun i => Fin.elim0 i) =
      ∑ i : Fin 4, firstTensor S hRegular b q ![e i,e i] := by
  have h := nativeTrace_in_orthonormal_basis S.metricData.metric
    (firstTensor S hRegular b) q e he (fun i => Fin.elim0 i)
  change scalarOutput S hRegular b q (fun i => Fin.elim0 i) = _ at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> rfl

include he hpos in
theorem selfDualOutput_positive_frame (hRegular : Regular S) (b : Core S) (k : Fin 6) :
    actualTwoFormFrameCoefficient (selfDualOutput S hRegular b q) e k =
      (1 / 2 : ℝ) • (actualTwoFormFrameCoefficient (exteriorOutput S hRegular b q) e k +
        actualTwoFormFrameCoefficient (exteriorOutput S hRegular b q) e
          (ASDGeometry.complementaryPair k)) := by
  change (1 / 2 : ℝ) • (actualTwoFormFrameCoefficient (exteriorOutput S hRegular b q) e k +
    actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt S.completion S.metricData.metric q (exteriorOutput S hRegular b q)) e k) = _
  rw [hodgeAt_positive_frame S q e he hpos]

end PositiveFrame

/-- Normalized d* and sqrt(2)d+ readout of an actual first-jet coefficient matrix. -/
def jetOutput (A : SpinMatrix) : OneCoordinates :=
  ![-∑ i, A i i,
    A 0 1 - A 1 0 + A 2 3 - A 3 2,
    A 0 2 - A 2 0 - A 1 3 + A 3 1,
    A 0 3 - A 3 0 + A 1 2 - A 2 1]

theorem clifford_first_jet (A : SpinMatrix) :
    ∑ i : Fin 4, cliffordSymbol (fun j => if i = j then 1 else 0) * sourceFrame (A i) =
      targetFrame (jetOutput A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jetOutput, cliffordSymbol_eq, sourceFrame, targetFrame, J1, J2, J3,
      Matrix.vecMul, dotProduct, Matrix.one_apply, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg] <;> ring

def firstCoefficients (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (L : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ) : SpinMatrix :=
  fun i j => (L (firstTensor S hRegular b q ![e i,e j]) : ℂ)

/-- Read the original scalar and actual projected form, preserving the factor two. -/
def normalizedOutput (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (L : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ) : OneCoordinates :=
  ![-(L (scalarOutput S hRegular b q (fun i => Fin.elim0 i)) : ℂ),
    2 * (L (actualTwoFormFrameCoefficient (selfDualOutput S hRegular b q) e 0) : ℂ),
    2 * (L (actualTwoFormFrameCoefficient (selfDualOutput S hRegular b q) e 1) : ℂ),
    2 * (L (actualTwoFormFrameCoefficient (selfDualOutput S hRegular b q) e 2) : ℂ)]

theorem normalizedOutput_eq_actual_first_jet (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (he : ∀ i j, S.metricData.metric.tensor q (e i) (e j) = if i = j then 1 else 0)
    (hpos : 0 < ASDGeometry.orientationForm S.completion q e)
    (L : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ) :
    normalizedOutput S hRegular b q e L = jetOutput (firstCoefficients S hRegular b q e L) := by
  have ht := congrArg L (scalarOutput_positive_frame S q e he hRegular b)
  simp only [map_sum] at ht
  have hs (k : Fin 6) := congrArg L (selfDualOutput_positive_frame S q e he hpos hRegular b k)
  simp only [map_smul, map_add, smul_eq_mul] at hs
  simp only [normalizedOutput, hs]
  funext i
  fin_cases i <;>
    simp [jetOutput, ht, firstCoefficients,
      actualTwoFormFrameCoefficient, exteriorOutput_apply,
      ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair,
      Fin.sum_univ_succ] <;> ring

/-- Any real coefficient readout of the SAME physical core has this Clifford contraction. -/
theorem actual_core_Clifford_identity (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (he : ∀ i j, S.metricData.metric.tensor q (e i) (e j) = if i = j then 1 else 0)
    (hpos : 0 < ASDGeometry.orientationForm S.completion q e)
    (L : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ) :
    targetFrame (normalizedOutput S hRegular b q e L) =
      ∑ i : Fin 4, cliffordSymbol (fun j => if i = j then 1 else 0) *
        sourceFrame (firstCoefficients S hRegular b q e L i) := by
  rw [normalizedOutput_eq_actual_first_jet S hRegular b q e he hpos L]
  exact (clifford_first_jet _).symm

/-- The coefficient is the already supplied E21 actual metric-fiber coordinate. -/
def actualFiberCoordinate (q : ASDGeometry.Complement S.completion)
    (out : Fin ASDDomains.coefficientDimension) : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact (LinearMap.proj out).comp
    (KnotHolonomy.ContractRevision20261021.TensorReconstruction.metricFiberEquiv
      (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle)
      ASDDomains.coefficientBasis q).toLinearMap

/-- These supplied coefficients separate actual adjoint fibers; they are not a partial test. -/
theorem actualFiberCoordinate_separates (q : ASDGeometry.Complement S.completion)
    {v w : ASDAdjoint.Fiber S.bundle q}
    (h : ∀ out, actualFiberCoordinate S q out v = actualFiberCoordinate S q out w) : v = w := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle; let _ := S.adjoint.vectorBundle; let _ := S.adjoint.smoothBundle
  apply (KnotHolonomy.ContractRevision20261021.TensorReconstruction.metricFiberEquiv
    (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle)
    ASDDomains.coefficientBasis q).injective
  funext out
  exact h out

/-- The finite coefficient array is literally the actual weighted physical first jet. -/
theorem firstCoefficients_eq_actual_jetAt (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (L : ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] ℝ) (i j : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    firstCoefficients S hRegular b q e L i j =
      (L (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        (physicalCore S b) 1 q ![e i,e j]) : ℂ) := by
  let _ := S.completion.ambientCharts; let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle; let _ := S.adjoint.vectorBundle; let _ := S.adjoint.smoothBundle
  unfold firstCoefficients
  rw [firstTensor_eq_actual_jetAt]

/-- No choice of a positive orthonormal frame is left as an input obligation. -/
theorem physicalCore_has_actual_Clifford_readout (hRegular : Regular S) (b : Core S)
    (q : ASDGeometry.Complement S.completion) :
    ∃ e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q),
      (∀ i j, S.metricData.metric.tensor q (e i) (e j) = if i = j then 1 else 0) ∧
      0 < ASDGeometry.orientationForm S.completion q e ∧
      ∀ out : Fin ASDDomains.coefficientDimension,
        targetFrame (normalizedOutput S hRegular b q e (actualFiberCoordinate S q out)) =
          ∑ i : Fin 4, cliffordSymbol (fun j => if i = j then 1 else 0) *
            sourceFrame (firstCoefficients S hRegular b q e (actualFiberCoordinate S q out) i) := by
  obtain ⟨e, he, hpos⟩ := exists_positive_orthonormal_basis S q
  exact ⟨e, he, hpos, fun out =>
    actual_core_Clifford_identity S hRegular b q e he hpos (actualFiberCoordinate S q out)⟩

end KnotHolonomy.ContractRevision20261109.SourceActualASDCore
