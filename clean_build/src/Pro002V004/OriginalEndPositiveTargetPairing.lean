import Pro002V004.OriginalEndOrderedTargetPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn
import Mathlib.Analysis.InnerProductSpace.PiL2

/- V004 source unit: OriginalEndPositiveTargetPairing -/
noncomputable section
open Set Function Bundle Manifold Matrix
open scoped Manifold BigOperators ContDiff InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalASDMeasuredPRO002ActualEndHodgeRows
open Pro002V004.OriginalEndNativeCoordinateRead
open Pro002V004.OriginalEndOrderedTargetPairing
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndPositiveTargetPairing
universe u

/-- Reflection of only the scalar coordinate of the same cylinder Hilbert
four-tuple. This is used to preserve the previously compiled norm proof. -/
def scalarFlipArray {E : Type*} [NormedAddCommGroup E]
    (v : PiLp 2 (fun _ : Fin 4 => E)) : PiLp 2 (fun _ : Fin 4 => E) :=
  WithLp.toLp 2 (Fin.cases (-v 0) (fun i : Fin 3 => v i.succ))

theorem scalarFlipArray_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : PiLp 2 (fun _ : Fin 4 => E)) :
    inner ℝ (scalarFlipArray u) (scalarFlipArray v) = inner ℝ u v := by
  simp [scalarFlipArray,PiLp.inner_apply,Fin.sum_univ_succ]

theorem scalarFlipArray_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : PiLp 2 (fun _ : Fin 4 => E)) : ‖scalarFlipArray v‖ = ‖v‖ := by
  have h := scalarFlipArray_inner v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The actual scalar sign of the original negativeCodifferentialAction:
positive trace, together with twice the signed time-spatial self-dual row. -/
def positiveTargetArrayRead {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sigma : ℝ) (s : E) (b : Fin 4 → Fin 4 → E) : PiLp 2 (fun _ : Fin 4 => E) :=
  scalarFlipArray (signedTargetArrayRead sigma s b)

theorem positiveTargetArrayRead_values {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (sigma : ℝ) (s : E) (b : Fin 4 → Fin 4 → E) :
    positiveTargetArrayRead sigma s b 0 = s ∧
      ∀ i : Fin 3, positiveTargetArrayRead sigma s b i.succ = (2*sigma) • b 0 i.succ := by
  constructor
  · exact neg_neg s
  · intro i
    rfl

/-- The concrete positive-scalar end target read preserves the same native
ordered-slot target norm and pairing. Its sign convention agrees with the
original physical scalar row, while the unchanged earlier norm proof is
reused through an exact Hilbert reflection. -/
theorem same_actual_positive_end_target_read_preserves_its_original_native_pairing
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
      Set.range (Completion.surfaceMap disk)) (z₀ : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let q := ASDGeometry.endPoint S.completion side p hp
    let frame := actualEndMetricFrame S side p hp z₀
    let I := AdjointModelIdentification.modelIdentification.val
    let color := I.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side q)
    let sigma := if 0 < ASDGeometry.orientationForm S.completion q frame then (1 : ℝ) else -1
    let Scalar := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)
    let Two := TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber S.bundle q
    let read := fun (a : Scalar) (b : Two) => positiveTargetArrayRead sigma (color (a ![]))
      (fun i j => color (b ![frame i,frame j]))
    let native := fun (a : Scalar) (b : Two) =>
      (WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis a,
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis b.toContinuousMultilinearMap) :
            OriginalLowTargetValue)
    ∀ (a : Scalar) (b : Two), ASDGeometry.hodgeAt S.completion S.metricData.metric q b = b →
      ‖read a b‖ = ‖native a b‖ ∧
      ∀ (a' : Scalar) (b' : Two), ASDGeometry.hodgeAt S.completion S.metricData.metric q b' = b' →
        inner ℝ (read a b) (read a' b') = inner ℝ (native a b) (native a' b') := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro _P q frame I color sigma Scalar Two read native a b hb
  have h := same_actual_end_target_read_preserves_its_original_native_pairing
    S hGeom hν side p ht hp z₀ a b hb
  refine ⟨?_,?_⟩
  · change ‖scalarFlipArray (signedTargetArrayRead sigma (color (a ![]))
      (fun i j => color (b ![frame i,frame j])))‖ = ‖native a b‖
    rw [scalarFlipArray_norm]
    exact h.1
  · intro a' b' hb'
    change inner ℝ
      (scalarFlipArray (signedTargetArrayRead sigma (color (a ![]))
        (fun i j => color (b ![frame i,frame j]))))
      (scalarFlipArray (signedTargetArrayRead sigma (color (a' ![]))
        (fun i j => color (b' ![frame i,frame j])))) = _
    rw [scalarFlipArray_inner]
    exact h.2 a' b' hb'

end Pro002V004.OriginalEndPositiveTargetPairing

end -- noncomputable section for OriginalEndPositiveTargetPairing

