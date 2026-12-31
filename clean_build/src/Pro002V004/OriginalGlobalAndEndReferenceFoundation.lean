import Pro002V004.OriginalCylinderNativeReturnBasis
import Pro002V004.OriginalEndPositiveTargetPairing
import Pro002V004.OriginalEndOrderedTargetPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn
import Mathlib.Analysis.InnerProductSpace.PiL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeFrame
import Pro002V004.OriginalEndActualOrientationAssembly
import Pro002V004.OriginalCylinderNativeEnergyTools
import Pro002V004.OriginalFixedStripProductL2Norm
import Pro002Resume.ProductL2Slices
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Comap
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import Pro002V004.OriginalSupportedEndReadNorm
import Pro002Resume.ProductL2LinearRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound
import Mathlib.Analysis.Calculus.TangentCone.Real
import Pro002V004.OriginalActualFixedStripCoreLift
import Mathlib.Analysis.Calculus.Deriv.Support
import Pro002V004.OriginalFixedStripNativeFirstRowsAssembly
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Pro002V004.OriginalActualCutoffLocalSlot
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Pro002V004.OriginalEndPhysicalForward
import Pro002Resume.ProductL2Profile
import KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeVanishingJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCoreDominatedL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndActualCoreProfile
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndCore
import Mathlib.MeasureTheory.Function.Holder
import Pro002V004.OriginalEndFixedSpatialTimeGerms
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover
import Lean
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredSourceRegularCaller
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LiteralFredholmAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002WeightedCarrierRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Realizations
import Pro002V004.OriginalGivenNativeBodyAndHigherTools
import Pro002V004.OriginalAsymmetricNativeBracketAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherCompletedPhysicalRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherRealizationAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeWeightedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeBoundsAssembly

/- Exact preserved component: Pro002V004.OriginalEndNativeReturnProviders -/
section FrozenProofUnit1
/- Exact preserved proof unit: Pro002V004.OriginalEndActualTargetAssembly -/
section
section

/- V004 source unit: OriginalEndActualTargetPointIsometry -/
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
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open Pro002V004.OriginalEndPositiveTargetPairing
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

open private pointTensorOfReadout readout_pointTensor pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace Pro002V004.OriginalEndActualTargetPointIsometry
universe u

abbrev EndZero := PiLp 2 (fun _ : Fin 0 → Fin 4 => SU2HilbertTrace.HilbertSU2)
abbrev EndTwo := PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)

/-- Literal positive-scalar end read through the actual two CFC slot reads. -/
def pointTargetRead (sigma : ℝ)
    (R0 : NativeZeroValue →ₗᵢ[ℝ] EndZero)
    (R2 : NativeTwoValue →ₗᵢ[ℝ] EndTwo) :
    NativeTargetValue →ₗ[ℝ] SU2OneForm.RealForm where
  toFun v := positiveTargetArrayRead sigma
    (R0 (WithLp.ofLp v).1 (fun j => Fin.elim0 j))
    (fun i j => R2 (WithLp.ofLp v).2 ![i,j])
  map_add' v w := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change -(-(R0 ((WithLp.ofLp v).1 + (WithLp.ofLp w).1)
        (fun j => Fin.elim0 j))) =
        -(-(R0 (WithLp.ofLp v).1 (fun j => Fin.elim0 j))) +
          -(-(R0 (WithLp.ofLp w).1 (fun j => Fin.elim0 j)))
      simp only [neg_neg]
      exact congrArg (fun z : EndZero => z (fun j => Fin.elim0 j))
        (R0.map_add (WithLp.ofLp v).1 (WithLp.ofLp w).1)
    · change (2*sigma) • (R2 ((WithLp.ofLp v).2 + (WithLp.ofLp w).2) ![0,j.succ]) = _
      calc
        (2*sigma) • (R2 ((WithLp.ofLp v).2 + (WithLp.ofLp w).2) ![0,j.succ]) =
            (2*sigma) • (R2 (WithLp.ofLp v).2 ![0,j.succ] +
              R2 (WithLp.ofLp w).2 ![0,j.succ]) :=
          congrArg (fun z : EndTwo => (2*sigma) • z ![0,j.succ])
            (R2.map_add (WithLp.ofLp v).2 (WithLp.ofLp w).2)
        _ = _ := smul_add _ _ _
  map_smul' a v := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change -(-(R0 (a • (WithLp.ofLp v).1) (fun j => Fin.elim0 j))) =
        a • -(-(R0 (WithLp.ofLp v).1 (fun j => Fin.elim0 j)))
      simp only [neg_neg]
      exact congrArg (fun z : EndZero => z (fun j => Fin.elim0 j))
        (R0.map_smul a (WithLp.ofLp v).1)
    · change (2*sigma) • (R2 (a • (WithLp.ofLp v).2) ![0,j.succ]) = _
      rw [map_smul]
      change (2*sigma) • (a • R2 (WithLp.ofLp v).2 ![0,j.succ]) =
        a • ((2*sigma) • R2 (WithLp.ofLp v).2 ![0,j.succ])
      exact smul_comm _ _ _

/-- On the same published target frame, the actual (+scalar, twice signed
self-dual time-spatial) read is an isometric equivalence. This uses the
original ordered sixteen-slot norm, and finite dimension gives its inverse. -/
theorem same_original_target_frame_has_its_actual_end_isometric_coordinate_inverse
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
    let directions := actualEndMetricFrame S side p hp z₀
    let I := AdjointModelIdentification.modelIdentification.val
    let color := I.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side q)
    let sigma := if 0 < ASDGeometry.orientationForm S.completion q directions then (1 : ℝ) else -1
    let Scalar := ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)
    let TensorTwo := ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)
    ∀ (R0 : NativeZeroValue →ₗᵢ[ℝ] EndZero)
      (R2 : NativeTwoValue →ₗᵢ[ℝ] EndTwo),
      (∀ a : Scalar, R0 (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun α => color (a (fun j => directions (α j))))) →
      (∀ a : TensorTwo, R2 (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun α => color (a (fun j => directions (α j))))) →
      ∀ frame : EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue,
        (∀ v, (WithLp.ofLp (frame v)).2 ∈ nativeSelfDualValues S q) →
        ∃ F : EuclideanSpace ℝ (Fin 12) ≃ₗᵢ[ℝ] SU2OneForm.RealForm,
          ∀ v, F v = pointTargetRead sigma R0 R2 (frame v) := by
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
  intro _P q directions I color sigma Scalar TensorTwo R0 R2 hR0 hR2 frame hFrame
  let lin : EuclideanSpace ℝ (Fin 12) →ₗ[ℝ] SU2OneForm.RealForm :=
    (pointTargetRead sigma R0 R2).comp frame.toLinearMap
  have hNorm (v : EuclideanSpace ℝ (Fin 12)) : ‖lin v‖ = ‖v‖ := by
    obtain ⟨β,hβ,hReadβ⟩ := hFrame v
    have hβSD : ASDGeometry.hodgeAt S.completion S.metricData.metric q β = β := by
      change ASDGeometry.hodgeAt S.completion S.metricData.metric q β - β = 0 at hβ
      exact sub_eq_zero.mp hβ
    change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis β.toContinuousMultilinearMap =
        (WithLp.ofLp (frame v)).2 at hReadβ
    let a : Scalar := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 0
      (WithLp.ofLp (frame v)).1
    have ha : CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a = (WithLp.ofLp (frame v)).1 :=
      readout_pointTensor S.bundle S.adjoint S.metricData.metric q 0 _
    have hR0a : R0 (WithLp.ofLp (frame v)).1 =
        WithLp.toLp 2 (fun α => color (a (fun j => directions (α j)))) :=
      (congrArg R0 ha).symm.trans (hR0 a)
    have hR2β : R2 (WithLp.ofLp (frame v)).2 =
        WithLp.toLp 2 (fun α => color (β (fun j => directions (α j)))) :=
      (congrArg R2 hReadβ).symm.trans (hR2 β.toContinuousMultilinearMap)
    have hRead : lin v = positiveTargetArrayRead sigma (color (a ![]))
        (fun i j => color (β ![directions i,directions j])) := by
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change -(-(R0 (WithLp.ofLp (frame v)).1 (fun j => Fin.elim0 j))) =
          -(-(color (a ![])))
        simp only [neg_neg]
        rw [hR0a]
        change color (a (fun j : Fin 0 => directions (Fin.elim0 j))) = color (a ![])
        exact congrArg (fun vs => color (a vs)) (by funext j; exact Fin.elim0 j)
      · change (2*sigma) • R2 (WithLp.ofLp (frame v)).2 ![0,j.succ] = _
        rw [hR2β]
        change (2*sigma) • color (β (fun l : Fin 2 => directions (![0,j.succ] l))) =
          (2*sigma) • color (β ![directions 0,directions j.succ])
        exact congrArg (fun vs => (2*sigma) • color (β vs))
          (by funext l; fin_cases l <;> rfl)
    have hNative : (WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis a,
        CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q ASDDomains.coefficientBasis β.toContinuousMultilinearMap) :
            NativeTargetValue) = frame v := by
      exact (congrArg (fun w : NativeZeroValue × NativeTwoValue => WithLp.toLp 2 w)
        (Prod.ext ha hReadβ)).trans (WithLp.toLp_ofLp 2 (frame v))
    have hPair := same_actual_positive_end_target_read_preserves_its_original_native_pairing
      S hGeom hν side p ht hp z₀ a β hβSD
    exact (congrArg norm hRead).trans
      (hPair.1.trans ((congrArg norm hNative).trans (frame.norm_map v)))
  let L : EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] SU2OneForm.RealForm :=
    { toLinearMap := lin, norm_map' := hNorm }
  have hH3 : Module.finrank ℝ SU2HilbertTrace.HilbertSU2 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  have hTarget : Module.finrank ℝ SU2OneForm.RealForm = 12 := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin 4 → SU2HilbertTrace.HilbertSU2)).finrank_eq]
    rw [Module.finrank_pi_fintype]
    simp [hH3]
  have hDim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 12)) =
      Module.finrank ℝ SU2OneForm.RealForm := by
    rw [hTarget]
    simp
  exact ⟨L.toLinearIsometryEquiv hDim,fun _ => rfl⟩

end Pro002V004.OriginalEndActualTargetPointIsometry

end -- noncomputable section for OriginalEndActualTargetPointIsometry


end -- isolated original unit

section

noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open Pro002V004.OriginalEndActualTargetPointIsometry
open Pro002V004.OriginalEndPositiveTargetPairing
open Pro002V004.OriginalMeasurableFiberL2Equivalence
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndActualTargetL2Read
universe u v

/-- The actual positive-scalar end coordinates of the supplied published
native target frame give an exact L2 isometric equivalence. The original
ordered rank-two norm proves the isometry; actual frame columns and native
slot reads prove measurability. The orientation identity is kept explicit
until supplied by the original completion's seam argument. -/
theorem same_actual_target_frame_and_end_slot_reads_have_their_literal_L2_inverse
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool) (z₀ : Circle)
    (C : Type v) [MeasurableSpace C] (mu : Measure C)
    (p : C → ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hFar : ∀ c, 1 < (p c).2.val)
    (hOff : ∀ c, ASDGeometry.openEndMap (K := K) (d := disk) side (p c) ∉
      Set.range (Completion.surfaceMap disk)) :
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
    let q := fun c => ASDGeometry.endPoint S.completion side (p c) (hOff c)
    let directions := fun c => actualEndMetricFrame S side (p c) (hOff c) z₀
    let color := fun c =>
      AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear S.bundle side (q c))
    ∀ (sigma : ℝ),
      (∀ c, (if 0 < ASDGeometry.orientationForm S.completion (q c) (directions c)
        then (1 : ℝ) else -1) = sigma) →
    ∀ (R0 : C → NativeZeroValue →ₗᵢ[ℝ] EndZero)
      (R2 : C → NativeTwoValue →ₗᵢ[ℝ] EndTwo),
      (∀ c (a : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4))
        (ASDAdjoint.Fiber S.bundle (q c))),
        R0 c (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q c) ASDDomains.coefficientBasis a) =
            WithLp.toLp 2 (fun α => color c (a (fun j => directions c (α j))))) →
      (∀ c (a : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4))
        (ASDAdjoint.Fiber S.bundle (q c))),
        R2 c (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q c) ASDDomains.coefficientBasis a) =
            WithLp.toLp 2 (fun α => color c (a (fun j => directions c (α j))))) →
      (∀ v : NativeZeroValue, AEStronglyMeasurable (fun c => R0 c v) mu) →
      (∀ v : NativeTwoValue, AEStronglyMeasurable (fun c => R2 c v) mu) →
    ∀ frame : C → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue,
      (∀ v, AEStronglyMeasurable (fun c => frame c v) mu) →
      (∀ᵐ c ∂mu, ∀ v, (WithLp.ofLp (frame c v)).2 ∈ nativeSelfDualValues S (q c)) →
      ∃ (F : C → EuclideanSpace ℝ (Fin 12) ≃ₗᵢ[ℝ] SU2OneForm.RealForm)
        (A : Lp (EuclideanSpace ℝ (Fin 12)) 2 mu ≃ₗᵢ[ℝ] Lp SU2OneForm.RealForm 2 mu),
        (∀ᵐ c ∂mu, ∀ v, F c v = pointTargetRead sigma (R0 c) (R2 c) (frame c v)) ∧
        AEStronglyMeasurable (fun c => (F c).toContinuousLinearEquiv.toContinuousLinearMap) mu ∧
        AEStronglyMeasurable (fun c => (F c).symm.toContinuousLinearEquiv.toContinuousLinearMap) mu ∧
        (∀ x, (fun c => A x c) =ᵐ[mu]
          fun c => pointTargetRead sigma (R0 c) (R2 c) (frame c (x c))) ∧
        (∀ y, (fun c => A.symm y c) =ᵐ[mu] fun c => (F c).symm (y c)) := by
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
  intro _P q directions color sigma hOrientation R0 R2 hR0 hR2 hMeas0 hMeas2 frame hFrameMeas hSD
  let L : C → EuclideanSpace ℝ (Fin 12) →ₗ[ℝ] SU2OneForm.RealForm :=
    fun c => (pointTargetRead sigma (R0 c) (R2 c)).comp (frame c).toLinearMap
  have hNorm : ∀ᵐ c ∂mu, ∀ v, ‖L c v‖ = ‖v‖ := by
    filter_upwards [hSD] with c hc
    obtain ⟨F,hF⟩ :=
      same_original_target_frame_has_its_actual_end_isometric_coordinate_inverse
        S hGeom hν side (p c) (hFar c) (hOff c) z₀
        (R0 c) (R2 c) (hR0 c) (hR2 c) (frame c) hc
    change (∀ v, F v = pointTargetRead
      (if 0 < ASDGeometry.orientationForm S.completion (q c) (directions c) then (1 : ℝ) else -1)
        (R0 c) (R2 c) (frame c v)) at hF
    rw [hOrientation c] at hF
    intro v
    change ‖pointTargetRead sigma (R0 c) (R2 c) (frame c v)‖ = ‖v‖
    rw [← hF v]
    exact F.norm_map v
  let split : NativeTargetValue ≃L[ℝ] (NativeZeroValue × NativeTwoValue) :=
    WithLp.prodContinuousLinearEquiv 2 ℝ NativeZeroValue NativeTwoValue
  let proj0 : NativeTargetValue →L[ℝ] NativeZeroValue :=
    (ContinuousLinearMap.fst ℝ NativeZeroValue NativeTwoValue).comp split.toContinuousLinearMap
  let proj2 : NativeTargetValue →L[ℝ] NativeTwoValue :=
    (ContinuousLinearMap.snd ℝ NativeZeroValue NativeTwoValue).comp split.toContinuousLinearMap
  have hColumns (v : EuclideanSpace ℝ (Fin 12)) :
      AEStronglyMeasurable (fun c => L c v) mu := by
    have hz0 := proj0.continuous.comp_aestronglyMeasurable (hFrameMeas v)
    have hz2 := proj2.continuous.comp_aestronglyMeasurable (hFrameMeas v)
    have h0 := same_finite_linear_columns_act_on_aestronglyMeasurable_inputs mu
      (fun c => (R0 c).toLinearMap) hMeas0 (fun c => proj0 (frame c v)) hz0
    have h2 := same_finite_linear_columns_act_on_aestronglyMeasurable_inputs mu
      (fun c => (R2 c).toLinearMap) hMeas2 (fun c => proj2 (frame c v)) hz2
    have hSlot (i : Fin 4) : AEStronglyMeasurable (fun c => L c v i) mu := by
      refine Fin.cases ?_ (fun j => ?_) i
      · have h0eval := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 0 → Fin 4 => SU2HilbertTrace.HilbertSU2)
          (fun j => Fin.elim0 j)).continuous.comp_aestronglyMeasurable h0
        exact h0eval.congr (Filter.Eventually.of_forall fun c =>
          (positiveTargetArrayRead_values sigma
            (R0 c (WithLp.ofLp (frame c v)).1 (fun j => Fin.elim0 j))
            (fun i j => R2 c (WithLp.ofLp (frame c v)).2 ![i,j])).1.symm)
      · have h2eval := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)
          ![0,j.succ]).continuous.comp_aestronglyMeasurable h2
        have hs := h2eval.const_smul (2*sigma)
        exact hs.congr (Filter.Eventually.of_forall fun c =>
          ((positiveTargetArrayRead_values sigma
            (R0 c (WithLp.ofLp (frame c v)).1 (fun j => Fin.elim0 j))
            (fun i j => R2 c (WithLp.ofLp (frame c v)).2 ![i,j])).2 j).symm)
    have hPi : AEStronglyMeasurable (fun c i => L c v i) mu :=
      (aemeasurable_pi_iff.mpr (fun i => (hSlot i).aemeasurable)).aestronglyMeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 =>
      SU2HilbertTrace.HilbertSU2)).comp_aestronglyMeasurable hPi
  have hColorDim : Module.finrank ℝ SU2HilbertTrace.HilbertSU2 = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  have hDim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 12)) =
      Module.finrank ℝ SU2OneForm.RealForm := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin 4 → SU2HilbertTrace.HilbertSU2)).finrank_eq]
    rw [Module.finrank_pi_fintype]
    simp [hColorDim]
  obtain ⟨F,A,hF,hRead,hInverse⟩ :=
    same_ae_literal_isometries_have_their_exact_L2_equivalence mu L hDim hNorm hColumns
  have hForward (v : EuclideanSpace ℝ (Fin 12)) :
      AEStronglyMeasurable (fun c => F c v) mu :=
    (hColumns v).congr (hF.mono fun c hc => (hc v).symm)
  have hInverseColumns :=
    same_isometric_family_inverse_columns_are_aestronglyMeasurable mu F hForward
  refine ⟨F,A,hF,?_,?_,hRead,hInverse⟩
  · exact same_finite_operator_columns_measure_the_actual_operator_field mu
      (fun c => (F c).toContinuousLinearEquiv.toContinuousLinearMap) hForward
  · exact same_finite_operator_columns_measure_the_actual_operator_field mu
      (fun c => (F c).symm.toContinuousLinearEquiv.toContinuousLinearMap) hInverseColumns

end Pro002V004.OriginalEndActualTargetL2Read

end -- original noncomputable section
end -- isolated original unit

section

noncomputable section
open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002Higher
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002HigherNativeFrame
open scoped Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace Pro002V004.OriginalGivenEndTargetFrameRead
universe u v

/-- The already supplied target equivalence, its literal frame equality and
the original target submodule supply the same measurable, self-dual frame
on the given measure-preserving end chart. No second target frame is chosen. -/
theorem same_given_end_chart_reads_the_original_target_columns
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let N := EuclideanSpace ℝ (Fin 12)
    let J0 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 0
    let J2 := CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 2 0
    let YT := ASDLinearization.TargetSpace S.measure 1
    ∀ (TY : Submodule ℝ YT),
      (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp N 2 S.measure ≃L[ℝ] TY)
      (frame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
      (∀ f : Lp N 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : YT)).1 0 q,
            (WithLp.ofLp (IY f : YT)).2 0 q)) =ᵐ[S.measure]
              fun q => frame q (f q)) →
    ∀ (C : Type v) [MeasurableSpace C] (mu : Measure C)
      (U : Set P) (j : C → P),
      MeasurePreserving j mu (S.measure.restrict U) →
        (∀ z : N, AEStronglyMeasurable (fun c => frame (j c) z) mu) ∧
        (∀ᵐ c ∂mu, ∀ z : N,
          (WithLp.ofLp (frame (j c) z)).2 ∈ nativeSelfDualValues S (j c)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  intro _P N J0 J2 YT TY hTY IY frame hRead C _ mu U j hMP
  have hColumns := original_target_frame_columns_are_aestronglyMeasurable
    S hGeom TY IY frame hRead
  have hSelfDual := original_target_frame_columns_have_same_selfdual_two_row
    S hGeom TY hTY IY frame hRead
  have hAll := original_target_frame_range_is_in_same_selfdual_fiber_ae
    S frame hSelfDual
  constructor
  · intro z
    have hRestricted : AEStronglyMeasurable (fun q => frame q z)
        (S.measure.restrict U) := (hColumns z).restrict
    simpa only [Function.comp_def] using
      hRestricted.comp_quasiMeasurePreserving hMP.quasiMeasurePreserving
  · exact hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae hAll)

end Pro002V004.OriginalGivenEndTargetFrameRead

end -- original noncomputable section
end -- isolated original unit

section

noncomputable section
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002HigherNativeTarget
open OriginalASDRegularSourcePRO002RealizationNativeTargetDimension
open Pro002V004.OriginalEndActualTargetPointIsometry
open Pro002V004.OriginalEndPositiveTargetPairing
open Pro002V004.OriginalMeasurableFiberL2Equivalence
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalActualSignedEndTargetPacket
universe u v

/-- The same supplied IY and targetFrame provide measurability and native
self-duality on the given physical end. The actual completion supplies its
own time sign. Thus the precise L2 inverse uses the original frame, with no
extra orientation or alternative-frame premise. The rank-zero and rank-two
slot maps are the same actual maps returned by SameFrameL2Reads. -/
theorem same_original_target_and_completion_supply_the_signed_end_isometry
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool) (z₀ : Circle)
    (C : Type v) [MeasurableSpace C] (mu : Measure C)
    (p : C → ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
    (hFar : ∀ c, 1 < (p c).2.val)
    (hOff : ∀ c, ASDGeometry.openEndMap (K := K) (d := disk) side (p c) ∉
      Set.range (Completion.surfaceMap disk)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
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
    let q := fun c => ASDGeometry.endPoint S.completion side (p c) (hOff c)
    let directions := fun c => actualEndMetricFrame S side (p c) (hOff c) z₀
    let color := fun c =>
      AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (originalActualAdjointEndCoefficientLinear S.bundle side (q c))
    let sigma := ASDGeometry.endTimeSign side
    ∀ (R0 : C → NativeZeroValue →ₗᵢ[ℝ] EndZero)
      (R2 : C → NativeTwoValue →ₗᵢ[ℝ] EndTwo),
      (∀ c (a : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4))
        (ASDAdjoint.Fiber S.bundle (q c))),
        R0 c (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q c) ASDDomains.coefficientBasis a) =
            WithLp.toLp 2 (fun α => color c (a (fun j => directions c (α j))))) →
      (∀ c (a : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin 4))
        (ASDAdjoint.Fiber S.bundle (q c))),
        R2 c (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (q c) ASDDomains.coefficientBasis a) =
            WithLp.toLp 2 (fun α => color c (a (fun j => directions c (α j))))) →
      (∀ v : NativeZeroValue, AEStronglyMeasurable (fun c => R0 c v) mu) →
      (∀ v : NativeTwoValue, AEStronglyMeasurable (fun c => R2 c v) mu) →
    ∀ (U : Set P), MeasurePreserving q mu (S.measure.restrict U) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (frame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativeTargetValue),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1 →
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun x => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 x,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 x))
          =ᵐ[S.measure] fun x => frame x (f x)) →
      ∃ (F : C → EuclideanSpace ℝ (Fin 12) ≃ₗᵢ[ℝ] SU2OneForm.RealForm)
        (A : Lp (EuclideanSpace ℝ (Fin 12)) 2 mu ≃ₗᵢ[ℝ] Lp SU2OneForm.RealForm 2 mu),
        (∀ᵐ c ∂mu, ∀ v, F c v = pointTargetRead sigma (R0 c) (R2 c) (frame (q c) v)) ∧
        AEStronglyMeasurable (fun c => (F c).toContinuousLinearEquiv.toContinuousLinearMap) mu ∧
        AEStronglyMeasurable (fun c => (F c).symm.toContinuousLinearEquiv.toContinuousLinearMap) mu ∧
        (∀ x, (fun c => A x c) =ᵐ[mu]
          fun c => pointTargetRead sigma (R0 c) (R2 c) (frame (q c) (x c))) ∧
        (∀ y, (fun c => A.symm y c) =ᵐ[mu] fun c => (F c).symm (y c)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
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
  intro _P q directions color sigma R0 R2 hR0 hR2 hMeas0 hMeas2
    U hMP TY IY frame hTY hRead
  obtain ⟨hColumns,hSelfDual⟩ :=
    Pro002V004.OriginalGivenEndTargetFrameRead.same_given_end_chart_reads_the_original_target_columns
      S hGeom TY hTY IY frame hRead C mu U q hMP
  have hOrientation (c : C) :
      (if 0 < ASDGeometry.orientationForm S.completion (q c) (directions c)
        then (1 : ℝ) else -1) = sigma :=
    OriginalASDMeasuredPRO002ActualEndOrientationSign.same_actual_end_metric_frame_has_the_original_end_time_orientation
      S hν side (p c) (hOff c) z₀
  exact Pro002V004.OriginalEndActualTargetL2Read.same_actual_target_frame_and_end_slot_reads_have_their_literal_L2_inverse
    S hGeom hν side z₀ C mu p hFar hOff sigma hOrientation
      R0 R2 hR0 hR2 hMeas0 hMeas2 (fun c => frame (q c)) hColumns hSelfDual

end Pro002V004.OriginalActualSignedEndTargetPacket

end -- original noncomputable section
end -- isolated original unit
end -- isolated proof unit

/- Exact preserved proof unit: Pro002V004.OriginalEndActualCylinderReturnTools -/
section
/- Original source unit: Pro002V004.OriginalEndScaledSpatialRows -/
section
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalEndSpatialTimeInvariance
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

open private jetAt_smul smooth_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace Pro002V004.OriginalEndScaledSpatialRows
universe u

/-- A scalar factor in the same original boundary slice gives the same
factor in every spatial first-jet row. Homogeneity is the pinned native
jet homogeneity, and the comparison uses the original metric connection. -/
theorem same_original_scaled_boundary_slice_scales_all_actual_spatial_first_jet_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (ν : ℝ)) :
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a a0 : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a0 →
    ∀ (side : Bool) (anchor : Circle) (tm tm0 : ↥Completion.PositiveTime),
      1 < tm.val → 1 < tm0.val →
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      let q := actualEndSlice S.completion side tm
      let q0 := actualEndSlice S.completion side tm0
      ∀ c : ℝ,
      (∀ y : B,
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (y,tm) =
          c • actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a0 (y,tm0)) →
      ∀ y : B,
        let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
        let hp0 := actual_boundary_cylinder_is_off_surface S.completion side (y,tm0)
        let V := fun v : TangentSpace (𝓡 3) y =>
          ASDGeometry.endVector S.completion side (y.val,tm) hp (v,0)
        let V0 := fun v : TangentSpace (𝓡 3) y =>
          ASDGeometry.endVector S.completion side (y.val,tm0) hp0 (v,0)
        let R := fun z : ASDAdjoint.Fiber S.bundle (q y) =>
          AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear S.bundle side (q y) z)
        let R0 := fun z : ASDAdjoint.Fiber S.bundle (q0 y) =>
          AdjointModelIdentification.modelIdentification.val
            (originalActualAdjointEndCoefficientLinear S.bundle side (q0 y) z)
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a 1 (q y)
        let J0 := CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val a0 1 (q0 y)
        (∀ v : TangentSpace (𝓡 3) y,
          R (J ![V v,ASDGeometry.endVector S.completion side (y.val,tm) hp (0,1)]) =
            c • R0 (J0 ![V0 v,ASDGeometry.endVector S.completion side (y.val,tm0) hp0 (0,1)])) ∧
        (∀ v w : TangentSpace (𝓡 3) y,
          R (J ![V v,V w]) = c • R0 (J0 ![V0 v,V0 w])) := by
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a a0 ha ha0 side anchor tm tm0 ht ht0 Kb B q q0 c hCoefficients
  have hScaledSmooth := smooth_smul S.bundle S.adjoint a0 ha0 c
  have hScaledRead (y : B) :
      actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor (c • a0) (y,tm0) =
        c • actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a0 (y,tm0) := by
    apply PiLp.ext
    intro i
    rw [PiLp.smul_apply,actualEndRankOneCoefficients_apply,actualEndRankOneCoefficients_apply]
    change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side _
        ((c • a0 (actualEndMap S.completion side (y,tm0))) _)) = _
    rw [ContinuousMultilinearMap.smul_apply,map_smul,map_smul]
    rfl
  have hSame (y : B) :
      actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (y,tm) =
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor (c • a0) (y,tm0) :=
    (hCoefficients y).trans (hScaledRead y).symm
  have hAll := same_original_boundary_slice_keeps_all_actual_spatial_first_jet_rows
    S hGeom hNu a (c • a0) ha hScaledSmooth side anchor tm tm0 ht ht0 hSame
  intro y hp hp0 V V0 R R0 J J0
  obtain ⟨hTemporal,hSpatial⟩ := hAll y
  have hJet (w : Fin 2 → TangentSpace (𝓡 4) (q0 y)) :
      R0 (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val (c • a0) 1 (q0 y) w) = c • R0 (J0 w) := by
    rw [jetAt_smul S.bundle S.adjoint S.metricData.metric S.reference.val.val
      S.nativeAdjoint a0 ha0 c 1 (q0 y) w]
    change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side (q0 y) (c • J0 w)) = _
    rw [map_smul,map_smul]
  constructor
  · intro v
    exact (hTemporal v).trans (hJet _)
  · intro v w
    exact (hSpatial v w).trans (hJet _)

end Pro002V004.OriginalEndScaledSpatialRows

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalEndEtaSpatialProduct -/
section
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalEndScaledSpatialRows
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndEtaSpatialProduct
universe u

/-- Keeping the spatial first slot retains exactly the twelve original
ordered spatial rows and zeroes the four temporal rows. -/
def originalSpatialRowArray {E : Type*} [Zero E] (J : Fin 4 → Fin 4 → E) :
    PiLp 2 (fun _ : Fin 2 → Fin 4 => E) :=
  WithLp.toLp 2 (fun a => if a 0 = 0 then 0 else J (a 0) (a 1))

theorem same_original_spatial_projection_keeps_exactly_the_twelve_rows
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : Fin 4 → Fin 4 → E) :
    OriginalCylinderNativeEnergyTools.sameFiniteSlotProjection
      (fun a : Fin 2 → Fin 4 => a 0 ≠ 0)
      (WithLp.toLp 2 (fun a => J (a 0) (a 1))) = originalSpatialRowArray J := by
  apply PiLp.ext
  intro a
  change (if a 0 ≠ 0 then J (a 0) (a 1) else 0) =
    if a 0 = 0 then 0 else J (a 0) (a 1)
  by_cases h : a 0 = 0 <;> simp [h]

theorem same_twelve_spatial_rows_give_the_same_scaled_array
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J J0 : Fin 4 → Fin 4 → E) (c : ℝ)
    (h : ∀ i : Fin 3, ∀ j : Fin 4, J i.succ j = c • J0 i.succ j) :
    originalSpatialRowArray J = c • originalSpatialRowArray J0 := by
  apply PiLp.ext
  intro a
  change (if a 0 = 0 then 0 else J (a 0) (a 1)) =
    c • (if a 0 = 0 then 0 else J0 (a 0) (a 1))
  generalize hi : a 0 = i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.succ_ne_zero,if_false,h j (a 1)]

/-- The actual spatial first jet of the fixed eta strip core is the
literal eta product of its smooth spatial read at the eta=1 slice.
All coefficients use the original metric frame and original end color.
The distinguished time is used only on this specified smooth tensor. -/
theorem same_actual_eta_strip_has_its_literal_spatial_jet_product
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (ν : ℝ)) :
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ∀ (side : Bool) (anchor : Circle),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      ∀ (eta : ℝ → ℝ) (z : B → SU2OneForm.RealForm)
        (tm0 : ↥Completion.PositiveTime), 1 < tm0.val → eta tm0.val = 1 →
      (∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (y,tm) =
          eta tm.val • z y) →
      let row := fun (y : B) (tm : ↥Completion.PositiveTime) (i j : Fin 4) =>
        let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
        let q := actualEndSlice S.completion side tm y
        let frame := actualEndMetricFrame S side (y.val,tm) hp anchor
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear S.bundle side q
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val a 1 q ![frame i,frame j]))
      ∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        originalSpatialRowArray (row y tm) = eta tm.val • originalSpatialRowArray (row y tm0) := by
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a ha side anchor Kb B eta z tm0 ht0 hEta0 hLiteral row y tm ht
  have hSame (b : B) :
      actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (b,tm) =
        eta tm.val • actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (b,tm0) := by
    rw [hLiteral b tm ht,hLiteral b tm0 ht0,hEta0,one_smul]
  obtain ⟨hTemporal,hSpatial⟩ :=
    same_original_scaled_boundary_slice_scales_all_actual_spatial_first_jet_rows
      S hGeom hNu a a ha ha side anchor tm tm0 ht ht0 (eta tm.val) hSame y
  apply same_twelve_spatial_rows_give_the_same_scaled_array
  intro i j
  let v := SphereIntegration.patchedConeFrame Kb (ν : ℝ) anchor y i
  refine Fin.cases ?_ (fun k => ?_) j
  · change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side _
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val a 1 _
          ![ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0),
            ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1)])) = _
    exact hTemporal v
  · let w := SphereIntegration.patchedConeFrame Kb (ν : ℝ) anchor y k
    change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side _
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val a 1 _
          ![ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0),
            ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (w,0)])) = _
    exact hSpatial v w

end Pro002V004.OriginalEndEtaSpatialProduct

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalFixedEtaBoundaryRead -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 700000

namespace Pro002V004.OriginalFixedEtaBoundaryRead

/-- The actual strip cutoff is supported in the original halfline, so
its subtype-comap L2 norm equals its full real-line norm. In particular
the positive norm used for the bounded retraction is the same norm. -/
theorem same_supported_eta_keeps_its_positive_norm_on_the_original_halfline
    (eta : ℝ → ℝ) (hEta : MemLp eta 2 (volume : Measure ℝ))
    (hSupport : tsupport eta ⊆ Set.Ioi (1 : ℝ))
    (hPositive : 0 < ‖hEta.toLp eta‖) :
    let Time := ↥(Set.Ioi (1 : ℝ))
    let tau := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
    ∃ hHalf : MemLp (fun t : Time => eta t.val) 2 tau,
      ‖hHalf.toLp (fun t : Time => eta t.val)‖ = ‖hEta.toLp eta‖ ∧
      0 < ‖hHalf.toLp (fun t : Time => eta t.val)‖ := by
  intro Time tau
  have hEmbed : MeasurableEmbedding (fun t : Time => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  have hMap : Measure.map (fun t : Time => (t : ℝ)) tau =
      (volume : Measure ℝ).restrict (Set.Ioi 1) := by
    dsimp [tau]
    rw [hEmbed.map_comap,Subtype.range_coe]
  have hRestricted : MemLp eta 2 ((volume : Measure ℝ).restrict (Set.Ioi 1)) :=
    hEta.mono_measure Measure.restrict_le_self
  have hHalf : MemLp (fun t : Time => eta t.val) 2 tau := by
    rw [← hMap] at hRestricted
    exact hEmbed.memLp_map_measure_iff.mp hRestricted
  have hRestrictNorm : eLpNorm eta 2 ((volume : Measure ℝ).restrict (Set.Ioi 1)) =
      eLpNorm eta 2 (volume : Measure ℝ) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict isOpen_Ioi.measurableSet]
    apply eLpNorm_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · exact Set.indicator_of_mem ht eta
    · have hZero : eta t = 0 := by
        by_contra hNonzero
        exact ht (hSupport (subset_tsupport eta hNonzero))
      simp only [Set.indicator_of_notMem ht,hZero]
  have hNorm : ‖hHalf.toLp (fun t : Time => eta t.val)‖ = ‖hEta.toLp eta‖ := by
    rw [Lp.norm_toLp,Lp.norm_toLp]
    congr 1
    calc
      eLpNorm (fun t : Time => eta t.val) 2 tau =
          eLpNorm eta 2 ((volume : Measure ℝ).restrict (Set.Ioi 1)) := by
        rw [← hMap]
        exact hEmbed.eLpNorm_map_measure.symm
      _ = _ := hRestrictNorm
  exact ⟨hHalf,hNorm,hNorm.symm ▸ hPositive⟩

/-- A literal eta-product that is already L2 on the original product
measure has its boundary L2 factor. A nonzero good slice is used only to
prove integrability of the specified function g; no value of an arbitrary
L2 equivalence class is used to define an operator or derivative. -/
theorem same_positive_eta_product_has_its_original_boundary_L2_factor
    {B T E : Type*} [MeasurableSpace B] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (mu : Measure B) (tau : Measure T) [SFinite mu] [SFinite tau]
    (eta : T → ℝ) (hEta : MemLp eta 2 tau) (hPositive : 0 < ‖hEta.toLp eta‖)
    (F : B × T → E) (hF : MemLp F 2 (mu.prod tau))
    (g : B → E) (hLiteral : ∀ b t, F (b,t) = eta t • g b) :
    ∃ hg : MemLp g 2 mu,
      ‖hF.toLp F‖ = ‖hEta.toLp eta‖ * ‖hg.toLp g‖ ∧
      ‖hg.toLp g‖ = ‖hEta.toLp eta‖⁻¹ * ‖hF.toLp F‖ := by
  classical
  have hSlices := (Pro002Resume.ProductL2Slices.literal_product_L2_has_boundary_slices hF).1
  obtain ⟨t,ht,hNonzero⟩ : ∃ t, MemLp (fun b => F (b,t)) 2 mu ∧ eta t ≠ 0 := by
    by_contra hNone
    have hZero : eta =ᵐ[tau] (fun _ => (0 : ℝ)) := by
      filter_upwards [hSlices] with t ht
      by_contra hne
      exact hNone ⟨t,ht,hne⟩
    have hClassZero : hEta.toLp eta = 0 := by
      apply Lp.ext
      exact hEta.coeFn_toLp.trans (hZero.trans (Lp.coeFn_zero ℝ 2 tau).symm)
    rw [hClassZero,norm_zero] at hPositive
    exact (lt_irrefl 0) hPositive
  have hg : MemLp g 2 mu := by
    have h := ht.const_smul ((eta t)⁻¹)
    have hFunction : (fun b => (eta t)⁻¹ • F (b,t)) = g := by
      funext b
      rw [hLiteral,smul_smul,inv_mul_cancel₀ hNonzero,one_smul]
    exact hFunction ▸ h
  obtain ⟨hp,hNorm⟩ :=
    OriginalFixedStripProductL2Norm.the_same_separated_strip_coefficient_has_the_exact_product_norm
      hg hEta
  have hClass : hp.toLp (fun p : B × T => eta p.2 • g p.1) = hF.toLp F := by
    apply Lp.ext
    filter_upwards [hp.coeFn_toLp,hF.coeFn_toLp] with p hpv hfv
    rw [hpv,hfv]
    exact (hLiteral p.1 p.2).symm
  have hFullNorm : ‖hF.toLp F‖ = ‖hEta.toLp eta‖ * ‖hg.toLp g‖ := by
    rw [← hClass]
    exact hNorm
  refine ⟨hg,hFullNorm,?_⟩
  rw [hFullNorm,← mul_assoc,inv_mul_cancel₀ (ne_of_gt hPositive),one_mul]

end Pro002V004.OriginalFixedEtaBoundaryRead

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalFixedEtaSpatialCompletion -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

namespace Pro002V004.OriginalFixedEtaSpatialCompletion

/-- The actual native strip return completes its literal boundary spatial
read on the unchanged graph norm. The boundary function is specified on
smooth cores; its L2 integrability follows from the existing native read.
The completed operator uses the bounded eta retraction on product L2. -/
theorem same_literal_eta_core_reads_define_the_bounded_boundary_spatial_operator
    {Core G X B Time E : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace B] [MeasurableSpace Time]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (mu : Measure B) (tau : Measure Time) [SFinite mu] [SFinite tau]
    (eta : Time → ℝ) (hEta : MemLp eta 2 tau) (hPositive : 0 < ‖hEta.toLp eta‖)
    (e : Core → G) (returnNative : G →L[ℝ] X)
    (nativeRead : X →L[ℝ] Lp E 2 (mu.prod tau))
    (coreSpatial : Core → B → E)
    (hCoreProduct : ∀ c,
      (fun p => nativeRead (returnNative (e c)) p) =ᵐ[mu.prod tau]
        fun p => eta p.2 • coreSpatial c p.1) :
    ∃ D : G →L[ℝ] Lp E 2 mu,
      (∀ c, ∃ hg : MemLp (coreSpatial c) 2 mu,
        D (e c) = hg.toLp (coreSpatial c)) ∧
      (∀ c, (fun b => D (e c) b) =ᵐ[mu] coreSpatial c) ∧
      (∀ g, ‖D g‖ ≤
        ‖hEta.toLp eta‖⁻¹ * (‖nativeRead‖ * ‖returnNative g‖)) := by
  classical
  obtain ⟨J,R,hJRead,_hJNorm,hLeft,hRBound⟩ :=
    OriginalFixedStripNativeProjection.same_positive_eta_has_its_bounded_native_spatial_projection
      (E := E) mu tau eta hEta hPositive
  have hMem (c : Core) : MemLp (coreSpatial c) 2 mu := by
    have hF : MemLp (fun p : B × Time => eta p.2 • coreSpatial c p.1) 2
        (mu.prod tau) :=
      MemLp.ae_eq (hCoreProduct c) (Lp.memLp (nativeRead (returnNative (e c))))
    exact (OriginalFixedEtaBoundaryRead.same_positive_eta_product_has_its_original_boundary_L2_factor
      mu tau eta hEta hPositive _ hF (coreSpatial c) (fun _ _ => rfl)).choose
  let D := R.comp (nativeRead.comp returnNative)
  have hCore (c : Core) : D (e c) = (hMem c).toLp (coreSpatial c) := by
    have hFirst : (fun p : B × Time => (hMem c).toLp (coreSpatial c) p.1) =ᵐ[mu.prod tau]
        fun p => coreSpatial c p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := mu) (ν := tau)).ae_eq_comp
        (hMem c).coeFn_toLp
    have hProduct : nativeRead (returnNative (e c)) = J ((hMem c).toLp (coreSpatial c)) := by
      apply Lp.ext
      filter_upwards [hCoreProduct c,hJRead ((hMem c).toLp (coreSpatial c)),hFirst]
        with p hp hJp hgp
      rw [hp,hJp,hgp]
    change R (nativeRead (returnNative (e c))) = (hMem c).toLp (coreSpatial c)
    rw [hProduct]
    exact DFunLike.congr_fun hLeft ((hMem c).toLp (coreSpatial c))
  refine ⟨D,fun c => ⟨hMem c,hCore c⟩,?_,?_⟩
  · intro c
    rw [hCore c]
    exact (hMem c).coeFn_toLp
  · intro g
    change ‖R (nativeRead (returnNative g))‖ ≤ _
    exact (hRBound _).trans
      (mul_le_mul_of_nonneg_left (nativeRead.le_opNorm _)
        (inv_nonneg.mpr (norm_nonneg _)))

end Pro002V004.OriginalFixedEtaSpatialCompletion

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalActualStripSpatialCompletion -/
section
noncomputable section
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalEndEtaSpatialProduct
open Pro002V004.OriginalFixedEtaBoundaryRead
open Pro002V004.OriginalFixedEtaSpatialCompletion
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalActualStripSpatialCompletion
universe u

/-- The same actual native eta-strip return supplies its bounded spatial
operator on the original boundary graph. Its core values are literal
spatial jets of the given smooth strip cores at eta=1. No point trace is
used on arbitrary L2 classes, and all tensors retain the supplied frame. -/
theorem same_actual_strip_return_completes_its_literal_native_spatial_operator
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (ν : ℝ)) :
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  let XT := ASDLinearization.SourceSpace S.measure 1
  let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 1
  ∀ (side : Bool) (anchor : Circle),
    let Kb := ASDGeometry.endKnot (K := K) side
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb
    let mu := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
    let Time := ↥(Set.Ioi (1 : ℝ))
    let tau := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
    let Slots := PiLp 2 (fun _ : Fin 2 → Fin 4 => SU2HilbertTrace.HilbertSU2)
    let pos := fun t : Time =>
      (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
    let row := fun (a : NativeCore) (y : B) (tm : ↥Completion.PositiveTime) (i j : Fin 4) =>
      let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
      let q := actualEndSlice S.completion side tm y
      let frame := actualEndMetricFrame S side (y.val,tm) hp anchor
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle side q
          (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val a.val.val 1 q ![frame i,frame j]))
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1),
    ∀ (Core G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
      (e : Core → G) (returnNative : G →L[ℝ] SX)
      (core : Core → NativeCore),
      (∀ c, returnNative (e c) = actualOriginalCoreInSourceSubmodule S 1 SX hSX (core c)) →
    ∀ (eta : ℝ → ℝ) (hEta : MemLp eta 2 (volume : Measure ℝ)),
      0 < ‖hEta.toLp eta‖ → tsupport eta ⊆ Set.Ioi (1 : ℝ) →
    ∀ (tm0 : ↥Completion.PositiveTime), 1 < tm0.val → eta tm0.val = 1 →
    ∀ (z : Core → B → SU2OneForm.RealForm),
      (∀ (c : Core) (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor (core c).val.val (y,tm) =
          eta tm.val • z c y) →
    ∀ (read1 : SX →L[ℝ] Lp Slots 2 (mu.prod tau)),
      (∀ a : NativeCore,
        (fun p => read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX a) p) =ᵐ[mu.prod tau]
          fun p => WithLp.toLp 2 (fun alpha : Fin 2 → Fin 4 =>
            row a p.1 (pos p.2) (alpha 0) (alpha 1))) →
    ∃ D : G →L[ℝ] Lp Slots 2 mu,
      (∀ c, ∃ hg : MemLp (fun y => originalSpatialRowArray (row (core c) y tm0)) 2 mu,
        D (e c) = hg.toLp (fun y => originalSpatialRowArray (row (core c) y tm0))) ∧
      (∀ c, (fun y => D (e c) y) =ᵐ[mu]
        fun y => originalSpatialRowArray (row (core c) y tm0)) := by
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro _P XT NativeCore side anchor Kb B mu Time tau Slots pos row SX hSX
    Core G _ _ e returnNative core hReturn eta hEta hPositive hSupport tm0 ht0 hCenter
    z hLiteral read1 hRead1
  classical
  letI : IsFiniteMeasure mu := SphereIntegration.patchedConeMeasure_isFinite Kb hNu
  have hTimeEmbedding : MeasurableEmbedding (fun t : Time => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  letI : SigmaFinite tau := by
    apply SigmaFinite.of_map tau hTimeEmbedding.measurable.aemeasurable
    have hMap : Measure.map (fun t : Time => (t : ℝ)) tau =
        (volume : Measure ℝ).restrict (Set.Ioi 1) := by
      dsimp [tau]
      rw [hTimeEmbedding.map_comap,Subtype.range_coe]
    rw [hMap]
    infer_instance
  obtain ⟨hHalf,_hHalfNorm,hHalfPositive⟩ :=
    same_supported_eta_keeps_its_positive_norm_on_the_original_halfline
      eta hEta hSupport hPositive
  let projection : Slots →L[ℝ] Slots :=
    OriginalCylinderNativeEnergyTools.sameFiniteSlotProjection
      (fun alpha : Fin 2 → Fin 4 => alpha 0 ≠ 0)
  let nativeRead : SX →L[ℝ] Lp Slots 2 (mu.prod tau) :=
    (projection.compLpL 2 (mu.prod tau)).comp read1
  let coreSpatial := fun (c : Core) (y : B) => originalSpatialRowArray (row (core c) y tm0)
  have hSpatial (c : Core) (y : B) (tm : ↥Completion.PositiveTime) (ht : 1 < tm.val) :
      originalSpatialRowArray (row (core c) y tm) = eta tm.val • coreSpatial c y :=
    same_actual_eta_strip_has_its_literal_spatial_jet_product
      S hGeom hNu (core c).val.val (core c).val.property.1 side anchor
        eta (z c) tm0 ht0 hCenter (hLiteral c) y tm ht
  have hProduct (c : Core) :
      (fun p => nativeRead (returnNative (e c)) p) =ᵐ[mu.prod tau]
        fun p => eta p.2.val • coreSpatial c p.1 := by
    rw [hReturn c]
    have hProjection := projection.coeFn_compLpL
      (read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX (core c)))
    filter_upwards [hProjection,hRead1 (core c)] with p hp hr
    change projection.compLpL 2 (mu.prod tau)
      (read1 (actualOriginalCoreInSourceSubmodule S 1 SX hSX (core c))) p = _
    rw [hp,hr]
    change OriginalCylinderNativeEnergyTools.sameFiniteSlotProjection
        (fun alpha : Fin 2 → Fin 4 => alpha 0 ≠ 0)
        (WithLp.toLp 2 (fun alpha => row (core c) p.1 (pos p.2) (alpha 0) (alpha 1))) = _
    rw [same_original_spatial_projection_keeps_exactly_the_twelve_rows]
    exact hSpatial c p.1 (pos p.2) p.2.property
  obtain ⟨D,hCore,hRead,_hBound⟩ :=
    same_literal_eta_core_reads_define_the_bounded_boundary_spatial_operator
      mu tau (fun t : Time => eta t.val) hHalf hHalfPositive
        e returnNative nativeRead coreSpatial hProduct
  exact ⟨D,hCore,hRead⟩

end Pro002V004.OriginalActualStripSpatialCompletion

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalCylinderWholeCoreNorm -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002V004.OriginalCylinderWholeCoreNorm

/-- The actual isometric end read has the full original norm whenever the
original coefficient is supported on that same end. This uses the given
measure-preserving chart and the given fiber read, in both directions. -/
theorem same_supported_literal_end_read_has_its_full_original_norm
    {P B V W : Type*} [MeasurableSpace P] [MeasurableSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (mu : Measure P) (tau : Measure B) (U : Set P) (hU : MeasurableSet U)
    (j : B → P) (hMap : MeasurePreserving j tau (mu.restrict U))
    (pointRead : B → V →ₗᵢ[ℝ] W)
    (x : Lp V 2 mu) (r : Lp W 2 tau)
    (hRead : (fun b => r b) =ᵐ[tau] fun b => pointRead b (x (j b)))
    (hSupport : ∀ᵐ q ∂mu, q ∉ U → x q = 0) : ‖r‖ = ‖x‖ := by
  have hMap' : MeasurePreserving j (tau.restrict Set.univ) (mu.restrict U) := by
    simpa only [Measure.restrict_univ] using hMap
  have hNorm : ∀ᵐ b ∂tau.restrict Set.univ, ‖x (j b)‖ = ‖r b‖ := by
    simp only [Measure.restrict_univ]
    filter_upwards [hRead] with b hb
    rw [hb,(pointRead b).norm_map]
  have hELp := OriginalSupportedEndReadNorm.same_supported_measured_read_has_the_same_global_eLpNorm
    tau mu Set.univ U MeasurableSet.univ hU j hMap' r x
      (Lp.aestronglyMeasurable r) (Lp.aestronglyMeasurable x)
      (Filter.Eventually.of_forall (fun b hb => (hb (Set.mem_univ b)).elim))
      hSupport hNorm 2
  simp only [Lp.norm_def,hELp]

/-- The same two original native source slots are bounded by their exact
supported end reads. The native Hilbert tuple and its supplied frame are
kept unchanged. -/
theorem same_two_supported_native_source_slots_have_their_original_end_norm_bound
    {P B : Type*} [MeasurableSpace P] [MeasurableSpace B]
    {V W : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    (mu : Measure P) (tau : Measure B) (U : Set P) (hU : MeasurableSet U)
    (j : B → P) (hMap : MeasurePreserving j tau (mu.restrict U))
    (pointRead : ∀ i : Fin 2, B → V i →ₗᵢ[ℝ] W i)
    (x : PiLp 2 (fun i : Fin 2 => Lp (V i) 2 mu))
    (r : ∀ i : Fin 2, Lp (W i) 2 tau)
    (hRead : ∀ i, (fun b => r i b) =ᵐ[tau] fun b => pointRead i b (x i (j b)))
    (hSupport : ∀ i, ∀ᵐ q ∂mu, q ∉ U → x i q = 0) :
    ‖x‖ ≤ ‖r 0‖ + ‖r 1‖ := by
  have hNorm (i : Fin 2) : ‖r i‖ = ‖x i‖ :=
    same_supported_literal_end_read_has_its_full_original_norm
      mu tau U hU j hMap (pointRead i) (x i) (r i) (hRead i) (hSupport i)
  calc
    ‖x‖ ≤ ∑ i : Fin 2, ‖x i‖ :=
      KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFiniteJetBound.same_finite_native_tuple_norm_le_sum x
    _ = ∑ i : Fin 2, ‖r i‖ := by simp only [hNorm]
    _ = ‖r 0‖ + ‖r 1‖ := Fin.sum_univ_two _

/-- A common original end support is preserved by the complete finite
linear combination. The argument uses only finitely many AE identities. -/
theorem same_finite_native_L2_sum_keeps_its_common_original_end_support
    {P V I : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (mu : Measure P) (U : Set P) (f : I → Lp V 2 mu)
    (hSupport : ∀ i, ∀ᵐ q ∂mu, q ∉ U → f i q = 0)
    (c : I →₀ ℝ) :
    ∀ᵐ q ∂mu, q ∉ U → (Finsupp.linearCombination ℝ f c) q = 0 := by
  have hAll : ∀ᵐ q ∂mu, ∀ i ∈ c.support, q ∉ U → f i q = 0 :=
    c.support.eventually_all.mpr (fun i _hi => hSupport i)
  filter_upwards [Lp.coeFn_linearCombination c f,hAll] with q hq hall
  intro hOutside
  rw [hq]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply]
  exact Finset.sum_eq_zero (fun i hi => by rw [hall i hi hOutside,smul_zero])

/-- Taking the pointwise norm keeps exactly the same L2 norm. -/
theorem same_scalar_norm_profile_has_its_original_L2_norm
    {T V : Type*} [MeasurableSpace T] [NormedAddCommGroup V]
    (tau : Measure T) (u : Lp V 2 tau) :
    ‖((Lp.memLp u).norm).toLp (fun t => ‖u t‖)‖ = ‖u‖ := by
  rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.aestronglyMeasurable u),Lp.norm_def]

/-- A pointwise estimate by the two unchanged L2 coefficient profiles
integrates with the sum of their norms. The estimate is on whole profiles;
there is no factor depending on any tensor-sum presentation. -/
theorem same_whole_L2_profile_is_controlled_by_its_two_original_slots
    {T G H : Type*} [MeasurableSpace T]
    [NormedAddCommGroup G] [NormedAddCommGroup H]
    (tau : Measure T) (f : Lp G 2 tau) (u b : Lp H 2 tau)
    (C : ℝ) (hC : 0 ≤ C)
    (hPoint : ∀ᵐ t ∂tau, ‖f t‖ ≤ C * (‖u t‖ + ‖b t‖)) :
    ‖f‖ ≤ C * (‖u‖ + ‖b‖) := by
  let un : Lp ℝ 2 tau := (Lp.memLp u).norm.toLp (fun t => ‖u t‖)
  let bn : Lp ℝ 2 tau := (Lp.memLp b).norm.toLp (fun t => ‖b t‖)
  have hDom : ∀ᵐ t ∂tau, ‖f t‖ ≤ C * ‖(un+bn) t‖ := by
    filter_upwards [hPoint,Lp.coeFn_add un bn,
      (Lp.memLp u).norm.coeFn_toLp,(Lp.memLp b).norm.coeFn_toLp] with t ht hs hu hb
    change un t = ‖u t‖ at hu
    change bn t = ‖b t‖ at hb
    rw [hs]
    change ‖f t‖ ≤ C * ‖un t + bn t‖
    rw [hu,hb,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ht
  calc
    ‖f‖ ≤ C * ‖un+bn‖ := Lp.norm_le_mul_norm_of_ae_le_mul hDom
    _ ≤ C * (‖un‖+‖bn‖) := mul_le_mul_of_nonneg_left (norm_add_le un bn) hC
    _ = C * (‖u‖+‖b‖) := by
      rw [same_scalar_norm_profile_has_its_original_L2_norm tau u,
        same_scalar_norm_profile_has_its_original_L2_norm tau b]

/-- The unchanged boundary graph norm is controlled by precisely its value
and Hessian slots, after passing to the same L2 time profile. -/
theorem same_boundary_graph_profile_keeps_its_original_two_slot_bound
    {T H : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (tau : Measure T) (G : Submodule ℝ (H × H)) (g : Lp G 2 tau)
    (u b : Lp H 2 tau)
    (hu : ∀ᵐ t ∂tau, (g t).val.1 = u t)
    (hb : ∀ᵐ t ∂tau, (g t).val.2 = b t) :
    ‖g‖ ≤ ‖u‖ + ‖b‖ := by
  have hPoint : ∀ᵐ t ∂tau, ‖g t‖ ≤ (1 : ℝ) * (‖u t‖+‖b t‖) := by
    filter_upwards [hu,hb] with t ht0 ht1
    change ‖((g t).val : H × H)‖ ≤ _
    rw [Prod.norm_def,ht0,ht1,one_mul]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  simpa only [one_mul] using
    same_whole_L2_profile_is_controlled_by_its_two_original_slots
      tau g u b 1 zero_le_one hPoint

/-- The actual completed spatial operator acts on the whole original
boundary graph profile. Its uniform cylinder bound has no summand count. -/
theorem same_completed_boundary_spatial_operator_controls_the_whole_time_profile
    {T H V : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tau : Measure T) (G : Submodule ℝ (H × H))
    (D : G →L[ℝ] V) (g : Lp G 2 tau) (u b : Lp H 2 tau)
    (hu : ∀ᵐ t ∂tau, (g t).val.1 = u t)
    (hb : ∀ᵐ t ∂tau, (g t).val.2 = b t) :
    ‖D.compLpL 2 tau g‖ ≤ ‖D‖ * (‖u‖ + ‖b‖) := by
  exact (D.norm_compLp_le g).trans
    (mul_le_mul_of_nonneg_left
      (same_boundary_graph_profile_keeps_its_original_two_slot_bound tau G g u b hu hb)
      (norm_nonneg D))


/-- Scalar product in the given L2 measure, with a bounded linear vector
parameter. With a Schwartz coefficient this is the pinned test tensor. -/
def sameScalarTensorL
    {T V : Type*} [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tau : Measure T) (eta : Lp ℝ 2 tau) : V →L[ℝ] Lp V 2 tau :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ V (ContinuousLinearMap.id ℝ ℝ)).compLpL₂
    2 tau).flip eta

theorem same_scalar_tensor_has_its_literal_coefficients
    {T V : Type*} [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tau : Measure T) (eta : Lp ℝ 2 tau) (v : V) :
    (fun t => sameScalarTensorL tau eta v t) =ᵐ[tau] fun t => eta t • v := by
  exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v).coeFn_compLpL eta

theorem same_scalar_tensor_commutes_with_the_given_bounded_linear_read
    {T V W : Type*} [MeasurableSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (tau : Measure T) (eta : Lp ℝ 2 tau) (v : V) (L : V →L[ℝ] W) :
    L.compLpL 2 tau (sameScalarTensorL tau eta v) = sameScalarTensorL tau eta (L v) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (sameScalarTensorL tau eta v),
    same_scalar_tensor_has_its_literal_coefficients tau eta v,
    same_scalar_tensor_has_its_literal_coefficients tau eta (L v)] with t hL hv hLv
  rw [hL,hv,hLv,map_smul]

/-- Integration of the original graph-valued finite tensor sum retains
both graph slots and yields one bound for its full completed spatial read.
The coefficient count and separate supports do not appear in the bound. -/
theorem same_whole_finite_graph_tensor_sum_has_its_uniform_spatial_L2_bound
    {T H V I : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (tau : Measure T) (G : Submodule ℝ (H × H)) (D : G →L[ℝ] V)
    (s : Finset I) (a : I → ℝ) (eta : I → Lp ℝ 2 tau) (c : I → G) :
    ‖∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (D (c i))‖ ≤
      ‖D‖ * (‖∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (c i).val.1‖ +
        ‖∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (c i).val.2‖) := by
  let g : Lp G 2 tau := ∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (c i)
  let u : Lp H 2 tau := ∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (c i).val.1
  let b : Lp H 2 tau := ∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (c i).val.2
  let F : G →L[ℝ] H := (ContinuousLinearMap.fst ℝ H H).comp G.subtypeL
  let B : G →L[ℝ] H := (ContinuousLinearMap.snd ℝ H H).comp G.subtypeL
  have hF : F.compLpL 2 tau g = u := by
    dsimp only [g,u]
    simp only [map_sum,map_smul,same_scalar_tensor_commutes_with_the_given_bounded_linear_read]
    rfl
  have hB : B.compLpL 2 tau g = b := by
    dsimp only [g,b]
    simp only [map_sum,map_smul,same_scalar_tensor_commutes_with_the_given_bounded_linear_read]
    rfl
  have hu : ∀ᵐ t ∂tau, (g t).val.1 = u t := by
    filter_upwards [F.coeFn_compLpL g] with t ht
    rw [hF] at ht
    exact ht.symm
  have hb : ∀ᵐ t ∂tau, (g t).val.2 = b t := by
    filter_upwards [B.coeFn_compLpL g] with t ht
    rw [hB] at ht
    exact ht.symm
  have hD : D.compLpL 2 tau g =
      ∑ i ∈ s, a i • sameScalarTensorL tau (eta i) (D (c i)) := by
    dsimp only [g]
    simp only [map_sum,map_smul,same_scalar_tensor_commutes_with_the_given_bounded_linear_read]
  have hBound := same_completed_boundary_spatial_operator_controls_the_whole_time_profile
    tau G D g u b hu hb
  rw [hD] at hBound
  exact hBound

end Pro002V004.OriginalCylinderWholeCoreNorm

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalCylinderWholeCoreReturnBound -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 700000

namespace Pro002V004.OriginalCylinderWholeCoreReturnBound


/-- The retained temporal return is constant on the full retained tail,
so its literal derivative also vanishes at the endpoint of that tail. -/
theorem same_retained_temporal_return_has_zero_derivative_on_the_whole_tail
    (rho : ℝ → ℝ) (hOne : ∀ t, 2 ≤ t → rho t = 1)
    (t : ℝ) (ht : 2 ≤ t) : deriv rho t = 0 := by
  have hWithin : HasDerivWithinAt rho 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr
      (fun s hs => hOne s (ht.trans hs)) (hOne t ht)
  exact hWithin.deriv_eq_zero (uniqueDiffWithinAt_Ici t)

/-- The actual retained end cutoff kills the auxiliary temporal-return
commutator exactly, including at the retained endpoint. -/
theorem same_retained_end_cutoff_annihilates_the_temporal_return_derivative
    {P : Type*} (rho : ℝ → ℝ) (hOne : ∀ t, 2 ≤ t → rho t = 1)
    (chi time : P → ℝ) (hStart : ∀ q, chi q ≠ 0 → 2 ≤ time q) :
    ∀ q, chi q * deriv rho (time q) = 0 := by
  intro q
  by_cases hq : chi q = 0
  · rw [hq,zero_mul]
  · rw [same_retained_temporal_return_has_zero_derivative_on_the_whole_tail
      rho hOne (time q) (hStart q hq),mul_zero]

/-- A literal bounded cutoff acts on the whole original time profile with
its stated scalar bound. The same statement applies to its derivative. -/
theorem same_literal_bounded_scalar_controls_the_whole_original_L2_profile
    {T H : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (tau : Measure T) (rho : T → ℝ) (C : ℝ)
    (hC : ∀ᵐ t ∂tau, ‖rho t‖ ≤ C)
    (u r : Lp H 2 tau)
    (hRead : (fun t => r t) =ᵐ[tau] fun t => rho t • u t) :
    ‖r‖ ≤ C * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hRead,hC] with t hr ht
  rw [hr,norm_smul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- Combining the exact temporal and spatial first rows bounds the native
source norm by the original cylinder triple. Every norm estimate acts on
the whole finite sum. The constant contains only the retained cutoff and
the actual completed boundary spatial operator. -/
theorem same_original_cylinder_rows_give_one_uniform_native_source_bound
    {T H V X : Type*} [MeasurableSpace T]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X]
    (tau : Measure T) (G : Submodule ℝ (H × H))
    (Tread : H →L[ℝ] V) (D : G →L[ℝ] V)
    (Cderiv : ℝ) (hCderiv : 0 ≤ Cderiv)
    (x : X) (w : Lp H 2 tau × Lp H 2 tau × Lp H 2 tau)
    (nativeValue : Lp H 2 tau) (nativeFirst : Lp V 2 tau)
    (timeProfile : Lp H 2 tau) (graphProfile : Lp G 2 tau)
    (hNative : ‖x‖ ≤ ‖nativeValue‖ + ‖nativeFirst‖)
    (hValue : ‖nativeValue‖ ≤ ‖w.1‖)
    (hTime : ‖timeProfile‖ ≤ Cderiv * ‖w.1‖ + ‖w.2.1‖)
    (hGraph : ‖graphProfile‖ ≤ ‖w.1‖ + ‖w.2.2‖)
    (hRows : nativeFirst = Tread.compLpL 2 tau timeProfile +
      D.compLpL 2 tau graphProfile) :
    0 < 1 + ‖Tread‖ * (Cderiv + 1) + 2 * ‖D‖ ∧
      ‖x‖ ≤ (1 + ‖Tread‖ * (Cderiv + 1) + 2 * ‖D‖) * ‖w‖ := by
  have hCoeff : 0 ≤ ‖Tread‖ * (Cderiv + 1) :=
    mul_nonneg (norm_nonneg _) (by linarith)
  have hCoeffD : 0 ≤ 2 * ‖D‖ := mul_nonneg (by norm_num) D.opNorm_nonneg
  refine ⟨by linarith,?_⟩
  have hU : ‖w.1‖ ≤ ‖w‖ := le_max_left _ _
  have hDU : ‖w.2.1‖ ≤ ‖w‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hBU : ‖w.2.2‖ ≤ ‖w‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hFirst : ‖nativeFirst‖ ≤
      ‖Tread‖ * (Cderiv * ‖w.1‖ + ‖w.2.1‖) +
        ‖D‖ * (‖w.1‖ + ‖w.2.2‖) := by
    rw [hRows]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Tread.norm_compLp_le _).trans
        (mul_le_mul_of_nonneg_left hTime (norm_nonneg _))
    · exact (D.norm_compLp_le _).trans
        (mul_le_mul_of_nonneg_left hGraph (norm_nonneg _))
  have hTimeTotal : Cderiv * ‖w.1‖ + ‖w.2.1‖ ≤ (Cderiv + 1) * ‖w‖ := by
    have h := add_le_add (mul_le_mul_of_nonneg_left hU hCderiv) hDU
    nlinarith
  have hGraphTotal : ‖w.1‖ + ‖w.2.2‖ ≤ 2 * ‖w‖ := by linarith
  have hT := mul_le_mul_of_nonneg_left hTimeTotal (norm_nonneg Tread)
  have hD := mul_le_mul_of_nonneg_left hGraphTotal (norm_nonneg D)
  nlinarith

end Pro002V004.OriginalCylinderWholeCoreReturnBound

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalActualCylinderCoreLift -/
section
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDSelectedSourceUsesItsActualFrames
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndRegionSmoothFrame
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalGivenEndRegionInverse
open Pro002V004.OriginalEndCompactCoreLinearLift
open Pro002V004.OriginalSignedEndCoefficientAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalActualCylinderCoreLift
universe u

/-- A compact coefficient cut off before the physical end is compact in
that same positive-time parameter. Its support is not enlarged to a new
end region. -/
theorem same_compact_temporal_coefficient_has_its_original_positive_time_set
    (eta : ℝ → ℝ) (hCompact : HasCompactSupport eta)
    (hSupport : tsupport eta ⊆ Ioi (1 : ℝ)) :
    ∃ J : Set ↥Completion.PositiveTime,
      IsCompact J ∧
      (∀ t : ↥Completion.PositiveTime, t ∉ J → eta t.val = 0) ∧
      (∀ t ∈ J, 1 < t.val) := by
  let J : Set ↥Completion.PositiveTime := Subtype.val ⁻¹' tsupport eta
  have hRange : tsupport eta ⊆ Set.range (Subtype.val : ↥Completion.PositiveTime → ℝ) := by
    intro t ht
    exact ⟨⟨t,lt_trans (by norm_num : (0 : ℝ) < 1) (hSupport ht)⟩,rfl⟩
  have hJ : IsCompact J :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hCompact hRange
  exact ⟨J,hJ,fun t ht => image_eq_zero_of_notMem_tsupport ht,fun t ht => hSupport ht⟩

/-- Multiplying a compact test coefficient by the one retained temporal
cutoff gives precisely the smooth compact coefficient admitted by the
original native core lift. -/
theorem same_retained_cutoff_preserves_each_compact_temporal_test
    (rho phi : ℝ → ℝ) (hRho : ContDiff ℝ ∞ rho) (hPhi : ContDiff ℝ ∞ phi)
    (hCompact : HasCompactSupport phi)
    (hSupport : tsupport rho ⊆ Ici (3/2 : ℝ)) :
    ContDiff ℝ ∞ (fun t => rho t * phi t) ∧
      HasCompactSupport (fun t => rho t * phi t) ∧
      tsupport (fun t => rho t * phi t) ⊆ Ioi (1 : ℝ) := by
  refine ⟨hRho.mul hPhi,hCompact.mul_left,?_⟩
  intro t ht
  have ht' : (3/2 : ℝ) ≤ t := hSupport (tsupport_mul_subset_left ht)
  change 1 < t
  linarith

/-- The compact original temporal coefficient and its genuine derivative
belong to full-line L2 and both vanish before the same physical end. -/
theorem same_compact_temporal_coefficient_keeps_its_full_L2_derivative_and_zero_extension
    (eta : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ eta)
    (hCompact : HasCompactSupport eta) (hSupport : tsupport eta ⊆ Ioi (1 : ℝ)) :
    MemLp eta 2 (volume : Measure ℝ) ∧
      MemLp (deriv eta) 2 (volume : Measure ℝ) ∧
      (∀ t, t ≤ 1 → eta t = 0) ∧ (∀ t, t ≤ 1 → deriv eta t = 0) := by
  have hNot (t : ℝ) (ht : t ≤ 1) : t ∉ tsupport eta :=
    fun h => not_lt_of_ge ht (hSupport h)
  exact ⟨hSmooth.continuous.memLp_of_hasCompactSupport hCompact,
    (hSmooth.continuous_deriv (by simp)).memLp_of_hasCompactSupport hCompact.deriv,
    fun t ht => image_eq_zero_of_notMem_tsupport (hNot t ht),
    fun t ht => deriv_of_notMem_tsupport (hNot t ht)⟩

/-- Every compact temporal tensor returns through the same actual end
chart and the original Borel frame to an original InputCore in the given
SourceSet. This is the generator used for the full cylinder return; its
coefficient and support are both literal. -/
theorem actual_frames_and_the_given_end_chart_lift_each_compact_cylinder_tensor
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : 0 < (nu : ℝ))
    (side : Bool) (anchor : Circle) (sigma : ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let B := KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side)
    let Core := FixedCone.compactSmoothCore
      (ASDGeometry.endKnot (K := K) side) (nu : ℝ) anchor
    let XT := ASDLinearization.SourceSpace S.measure 1
    let NativeCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    ∀ (U : TopologicalSpace.Opens P)
      (cyl : (B × ↥(Set.Ioi (1 : ℝ))) ≃ₜ U),
      (∀ p, ((cyl p).val).val =
        ASDGeometry.openEndMap (K := K) (d := disk) side
          (p.1.val,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) →
    ∀ (SX : Submodule ℝ XT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1),
    ∀ eta : ℝ → ℝ, ContDiff ℝ ∞ eta → HasCompactSupport eta →
      tsupport eta ⊆ Ioi (1 : ℝ) →
    ∃ (lift : Core →ₗ[ℝ] SX) (core : Core → NativeCore),
      (∀ u, lift u = actualOriginalCoreInSourceSubmodule S 1 SX hSX (core u)) ∧
      (∀ (u : Core) (p : B × ↥Completion.PositiveTime), 1 < p.2.val →
        actualEndRankOneCoefficients S.bundle side (nu : ℝ) anchor (core u).val.val p =
          eta p.2.val • temporalSignedRead sigma
            (FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) side)
              (nu : ℝ) anchor (FixedCone.smoothNativeField _ u.val) p.1)) ∧
      (∀ (u : Core) (q : P), q ∉ U → (core u).val.val q = 0) ∧
      (∃ J : Set ↥Completion.PositiveTime,
        IsCompact J ∧ (∀ t ∈ J, 1 < t.val) ∧
        ∀ (u : Core) (q : P),
          q ∉ actualEndMap S.completion side ''
            (tsupport (FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) side)
              (nu : ℝ) anchor (FixedCone.smoothNativeField _ u.val)) ×ˢ J) →
          (core u).val.val q = 0) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro B Core XT NativeCore U cyl hCylinder SX hSX eta hEta hCompact hSupport
  obtain ⟨J,hJ,hEtaZero,hTime⟩ :=
    same_compact_temporal_coefficient_has_its_original_positive_time_set eta hCompact hSupport
  let r := sameGivenEndRegionInverse S.completion side U cyl
  obtain ⟨hr,hInv,hFar,hOnCyl,hImage⟩ :=
    same_given_end_chart_has_its_actual_positive_cylinder_inverse
      S.completion side U cyl hCylinder
  have hJU (b : B) (t : ↥Completion.PositiveTime) (ht : t ∈ J) :
      actualEndMap S.completion side (b,t) ∈ U := by
    apply hImage (Set.univ ×ˢ J) (fun p hp => hTime p.2 hp.2)
    exact ⟨(b,t),⟨Set.mem_univ b,ht⟩,rfl⟩
  obtain ⟨lift,core,hLift,hRead,hOutside,hCoreSupport⟩ :=
    actual_source_frames_lift_the_same_compact_boundary_core_linearly
      S hFrame hGeom hNu side anchor U r hr hInv hFar 1 sigma eta hEta
        J hJ hEtaZero hJU SX hSX
  refine ⟨lift,core,hLift,?_,hOutside,J,hJ,hTime,hCoreSupport⟩
  intro u p hp
  let p' : B × ↥(Set.Ioi (1 : ℝ)) := (p.1,⟨p.2.val,hp⟩)
  let q : U := cyl p'
  have hForward : q.val = actualEndMap S.completion side p := by
    apply Subtype.ext
    exact hCylinder p'
  have hR : r q = p := hOnCyl p'
  apply PiLp.ext
  intro i
  have h := hRead u q i
  simp only [actualEndRegionDirection_value,hR] at h
  rw [hForward] at h
  rw [hR] at h
  exact h

end Pro002V004.OriginalActualCylinderCoreLift

end
end -- isolated original source unit

/- Original source unit: Pro002V004.OriginalActualCylinderCoreRows -/
section
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002V004.OriginalEndScaledSpatialRows
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

open Pro002V004.OriginalEndEtaSpatialProduct

namespace Pro002V004.OriginalActualCylinderCoreRows
universe u


/-- Insert the four actual temporal rows into the original sixteen slots. -/
def originalTemporalArrayL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    PiLp 2 (fun _ : Fin 4 => E) →L[ℝ] PiLp 2 (fun _ : Fin 2 → Fin 4 => E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun alpha => if alpha 0 = 0 then v (alpha 1) else 0)
      map_add' := by
        intro v w
        apply PiLp.ext
        intro alpha
        by_cases h : alpha 0 = 0 <;> simp [h]
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro alpha
        by_cases h : alpha 0 = 0 <;> simp [h] }

/-- The temporal insertion and the twelve spatial rows reconstruct exactly
the original first tensor, with its given sixteen ordered slots. -/
theorem same_temporal_and_spatial_rows_reconstruct_the_original_first_tensor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : Fin 4 → Fin 4 → E) :
    originalTemporalArrayL (WithLp.toLp 2 (fun i => J 0 i)) + originalSpatialRowArray J =
      WithLp.toLp 2 (fun alpha : Fin 2 → Fin 4 => J (alpha 0) (alpha 1)) := by
  apply PiLp.ext
  intro alpha
  change (if alpha 0 = 0 then J 0 (alpha 1) else 0) +
    (if alpha 0 = 0 then 0 else J (alpha 0) (alpha 1)) = J (alpha 0) (alpha 1)
  by_cases h : alpha 0 = 0 <;> simp [h]

/-- Exact temporal and spatial identities yield the full native first
array before any norm estimate is taken. -/
theorem same_literal_temporal_and_spatial_identities_give_the_whole_native_array
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J J0 : Fin 4 → Fin 4 → E) (v : PiLp 2 (fun _ : Fin 4 => E)) (eta : ℝ)
    (hTime : WithLp.toLp 2 (fun i => J 0 i) = v)
    (hSpatial : originalSpatialRowArray J = eta • originalSpatialRowArray J0) :
    (WithLp.toLp 2 (fun alpha : Fin 2 → Fin 4 => J (alpha 0) (alpha 1))) =
      originalTemporalArrayL v + eta • originalSpatialRowArray J0 := by
  rw [← same_temporal_and_spatial_rows_reconstruct_the_original_first_tensor J,hTime,hSpatial]

/-- The actual spatial first jet of a compact cylinder core is the
literal temporal product of the original fixed strip spatial read.
All coefficients use the original metric frame and original end color.
The distinguished time is used only on this specified smooth tensor. -/
theorem same_actual_compact_cylinder_core_uses_the_fixed_strip_spatial_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (ν : ℝ)) :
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a a0 : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a0 →
    ∀ (side : Bool) (anchor : Circle),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      ∀ (eta eta0 : ℝ → ℝ) (z : B → SU2OneForm.RealForm)
        (tm0 : ↥Completion.PositiveTime), 1 < tm0.val → eta0 tm0.val = 1 →
      (∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (y,tm) =
          eta tm.val • z y) →
      (∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a0 (y,tm) =
          eta0 tm.val • z y) →
      let row := fun (tensor : ASDAdjoint.CovariantTensor S.bundle 1) (y : B) (tm : ↥Completion.PositiveTime) (i j : Fin 4) =>
        let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
        let q := actualEndSlice S.completion side tm y
        let frame := actualEndMetricFrame S side (y.val,tm) hp anchor
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear S.bundle side q
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val tensor 1 q ![frame i,frame j]))
      ∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        originalSpatialRowArray (row a y tm) = eta tm.val • originalSpatialRowArray (row a0 y tm0) := by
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a a0 ha ha0 side anchor Kb B eta eta0 z tm0 ht0 hEta0 hLiteral hLiteral0 row y tm ht
  have hSame (b : B) :
      actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (b,tm) =
        eta tm.val • actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a0 (b,tm0) := by
    rw [hLiteral b tm ht,hLiteral0 b tm0 ht0,hEta0,one_smul]
  obtain ⟨hTemporal,hSpatial⟩ :=
    same_original_scaled_boundary_slice_scales_all_actual_spatial_first_jet_rows
      S hGeom hNu a a0 ha ha0 side anchor tm tm0 ht ht0 (eta tm.val) hSame y
  apply same_twelve_spatial_rows_give_the_same_scaled_array
  intro i j
  let v := SphereIntegration.patchedConeFrame Kb (ν : ℝ) anchor y i
  refine Fin.cases ?_ (fun k => ?_) j
  · change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side _
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val a 1 _
          ![ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0),
            ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (0,1)])) = _
    exact hTemporal v
  · let w := SphereIntegration.patchedConeFrame Kb (ν : ℝ) anchor y k
    change AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side _
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val a 1 _
          ![ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (v,0),
            ASDGeometry.endVector S.completion side (y.val,tm)
              (actual_boundary_cylinder_is_off_surface S.completion side (y,tm)) (w,0)])) = _
    exact hSpatial v w


/-- Both actual first-row computations reconstruct the original full
sixteen-slot native tensor of a compact cylinder lift. The same fixed
strip supplies its spatial coefficient and the original temporal factor
supplies its genuine derivative. -/
theorem same_actual_compact_cylinder_core_has_its_whole_literal_first_array
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hNu : 0 < (ν : ℝ)) :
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  ∀ (a a0 : ASDAdjoint.CovariantTensor S.bundle 1),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a0 →
    ∀ (side : Bool) (anchor : Circle),
      let Kb := ASDGeometry.endKnot (K := K) side
      let B := KnotHolonomy.Family.KnotComplement.Complement Kb
      ∀ (eta eta0 : ℝ → ℝ) (sigma : ℝ) (f : B → SU2OneForm.RealForm),
        ContDiff ℝ ∞ eta →
      ∀ (tm0 : ↥Completion.PositiveTime), 1 < tm0.val → eta0 tm0.val = 1 →
      (∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a (y,tm) =
          eta tm.val • OriginalSignedEndCoefficientAlgebra.temporalSignedRead sigma (f y)) →
      (∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        actualEndRankOneCoefficients S.bundle side (ν : ℝ) anchor a0 (y,tm) =
          eta0 tm.val • OriginalSignedEndCoefficientAlgebra.temporalSignedRead sigma (f y)) →
      let row := fun (tensor : ASDAdjoint.CovariantTensor S.bundle 1) (y : B) (tm : ↥Completion.PositiveTime) (i j : Fin 4) =>
        let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
        let q := actualEndSlice S.completion side tm y
        let frame := actualEndMetricFrame S side (y.val,tm) hp anchor
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear S.bundle side q
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
              S.nativeAdjoint.val tensor 1 q ![frame i,frame j]))
      ∀ (y : B) (tm : ↥Completion.PositiveTime), 1 < tm.val →
        (WithLp.toLp 2 (fun alpha : Fin 2 → Fin 4 => row a y tm (alpha 0) (alpha 1))) =
          deriv eta tm.val • originalTemporalArrayL
            (OriginalSignedEndCoefficientAlgebra.temporalSignedRead sigma (f y)) +
          eta tm.val • originalSpatialRowArray (row a0 y tm0) := by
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
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro _P a a0 ha ha0 side anchor Kb B eta eta0 sigma f hEta
    tm0 ht0 hEta0 hLiteral hLiteral0 row y tm ht
  have hSpatial := same_actual_compact_cylinder_core_uses_the_fixed_strip_spatial_read
    S hGeom hNu a a0 ha ha0 side anchor eta eta0
      (fun b => OriginalSignedEndCoefficientAlgebra.temporalSignedRead sigma (f b))
      tm0 ht0 hEta0 hLiteral hLiteral0 y tm ht
  have hTime := OriginalFixedStripNativeTimeRow.a_literal_fixed_strip_lift_has_the_same_native_temporal_first_row
    S hGeom (ne_of_gt hNu) side anchor a ha f eta hEta sigma
      (fun p hp => hLiteral p.1 p.2 hp) y tm ht
  change (WithLp.toLp 2 (fun i : Fin 4 => row a y tm 0 i) : SU2OneForm.RealForm) =
    deriv eta tm.val • OriginalSignedEndCoefficientAlgebra.temporalSignedRead sigma (f y) at hTime
  calc
    (WithLp.toLp 2 (fun alpha : Fin 2 → Fin 4 => row a y tm (alpha 0) (alpha 1))) =
        originalTemporalArrayL
          (deriv eta tm.val • OriginalSignedEndCoefficientAlgebra.temporalSignedRead sigma (f y)) +
        eta tm.val • originalSpatialRowArray (row a0 y tm0) :=
      same_literal_temporal_and_spatial_identities_give_the_whole_native_array
        (row a y tm) (row a0 y tm0) _ (eta tm.val) hTime hSpatial
    _ = _ := by rw [map_smul]

end Pro002V004.OriginalActualCylinderCoreRows

end
end -- isolated original source unit
end -- isolated proof unit

/- Exact preserved proof unit: Pro002V004.OriginalEndTargetCylinderReturn -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
open Pro002V004.OriginalMeasurableFiberL2Equivalence
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndTargetCylinderReturn

/-- The same measurable end chart has an actual zero-extension inverse.
Both directions use the literal chart and its inverse; the extension does
not select new target coordinates. -/
theorem same_original_measurable_end_chart_has_its_literal_L2_return
    {P C E : Type*} [MeasurableSpace P] [MeasurableSpace C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (mu : Measure P) (nu : Measure C) (U : Set P) (hU : MeasurableSet U)
    (ce : C ≃ U)
    (hEmbedding : MeasurableEmbedding (fun c => (ce c).val))
    (hMP : MeasurePreserving (fun c => (ce c).val) nu (mu.restrict U)) :
    ∃ (Read : Lp E 2 mu →L[ℝ] Lp E 2 nu)
      (Extend : Lp E 2 nu →ₗᵢ[ℝ] Lp E 2 mu),
      (∀ f, (fun c => Read f c) =ᵐ[nu] fun c => f (ce c).val) ∧
      (∀ v, (fun q => Extend v q) =ᵐ[mu]
        fun q => @dite E (q ∈ U) (Classical.propDecidable _)
          (fun hq => v (ce.symm ⟨q,hq⟩)) (fun _ => 0)) ∧
      (∀ v, Read (Extend v) = v) ∧
      (∀ f, (fun q => Extend (Read f) q) =ᵐ[mu] U.indicator f) ∧
      (∀ f v, inner ℝ (Read f) v = inner ℝ f (Extend v)) := by
  classical
  let j : C → P := fun c => (ce c).val
  let ext : (C → E) → P → E := fun v q =>
    if hq : q ∈ U then v (ce.symm ⟨q,hq⟩) else 0
  have hExtAt (v : C → E) (c : C) : ext v (j c) = v c := by
    simp only [ext,j,dif_pos (ce c).property,ce.symm_apply_apply]
  have hExtOff (v : C → E) (q : P) (hq : q ∉ U) : ext v q = 0 := by
    simp only [ext,dif_neg hq]
  have hIndicator (v : C → E) : U.indicator (ext v) = ext v := by
    funext q
    by_cases hq : q ∈ U
    · simp only [Set.indicator_of_mem hq]
    · simp only [Set.indicator_of_notMem hq,hExtOff v q hq]
  have hExtMem (v : Lp E 2 nu) : MemLp (ext v) 2 mu := by
    have hRestrict : MemLp (ext v) 2 (mu.restrict U) := by
      rw [←hMP.map_eq,hEmbedding.memLp_map_measure_iff]
      change MemLp (fun c => ext (v : C → E) (j c)) 2 nu
      simpa only [hExtAt] using Lp.memLp v
    have h := (memLp_indicator_iff_restrict hU).mpr hRestrict
    rwa [hIndicator] at h
  have hExtAE {f g : C → E} (hfg : f =ᵐ[nu] g) : ext f =ᵐ[mu] ext g := by
    have hOn : ext f =ᵐ[mu.restrict U] ext g := by
      rw [←hMP.map_eq]
      change ∀ᵐ q ∂Measure.map (fun c => (ce c).val) nu, ext f q = ext g q
      rw [hEmbedding.ae_map_iff]
      change ∀ᵐ c ∂nu, ext f (j c) = ext g (j c)
      filter_upwards [hfg] with c hc
      exact (hExtAt f c).trans (hc.trans (hExtAt g c).symm)
    filter_upwards [(ae_restrict_iff' hU).mp hOn] with q hq
    by_cases hm : q ∈ U
    · exact hq hm
    · rw [hExtOff f q hm,hExtOff g q hm]
  let raw : Lp E 2 nu → Lp E 2 mu := fun v => (hExtMem v).toLp (ext v)
  have hRaw (v : Lp E 2 nu) : (fun q => raw v q) =ᵐ[mu] ext v := (hExtMem v).coeFn_toLp
  have hNorm (v : Lp E 2 nu) : ‖raw v‖ = ‖v‖ := by
    change ‖(hExtMem v).toLp (ext v)‖ = ‖v‖
    rw [Lp.norm_toLp,Lp.norm_def]
    congr 1
    calc
      eLpNorm (ext v) 2 mu = eLpNorm (U.indicator (ext v)) 2 mu := by rw [hIndicator]
      _ = eLpNorm (ext v) 2 (mu.restrict U) := eLpNorm_indicator_eq_eLpNorm_restrict hU
      _ = eLpNorm ((ext v) ∘ j) 2 nu := by
        rw [←hMP.map_eq,hEmbedding.eLpNorm_map_measure]
      _ = eLpNorm v 2 nu := by congr 1; funext c; exact hExtAt v c
  let Extend : Lp E 2 nu →ₗᵢ[ℝ] Lp E 2 mu :=
    { toFun := raw
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [hRaw (v+w),hRaw v,hRaw w,Lp.coeFn_add (raw v) (raw w),
          hExtAE (Lp.coeFn_add v w)] with q hvw hv hw hsum he
        change raw (v+w) q = (raw v+raw w) q
        rw [hvw,hsum,Pi.add_apply,hv,hw,he]
        by_cases hq : q ∈ U <;> simp [ext,hq]
      map_smul' := by
        intro a v
        apply Lp.ext
        filter_upwards [hRaw (a•v),hRaw v,Lp.coeFn_smul a (raw v),
          hExtAE (Lp.coeFn_smul a v)] with q hav hv hsmul he
        change raw (a•v) q = (a•raw v) q
        rw [hav,hsmul,Pi.smul_apply,hv,he]
        by_cases hq : q ∈ U <;> simp [ext,hq]
      norm_map' := hNorm }
  obtain ⟨Read,hRead,_hReadNorm⟩ :=
    same_literal_fiber_read_has_its_bounded_region_L2_pullback mu nu U j hMP
      (fun _ => LinearIsometryEquiv.refl ℝ E) (fun _ => aestronglyMeasurable_const)
  have hRead' (f : Lp E 2 mu) : (fun c => Read f c) =ᵐ[nu] fun c => f (j c) := by
    exact hRead f
  have hLeft (v : Lp E 2 nu) : Read (Extend v) = v := by
    have hp := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae (hRaw v))
    apply Lp.ext
    filter_upwards [hRead' (Extend v),hp] with c hr he
    exact hr.trans (he.trans (hExtAt v c))
  have hRight (f : Lp E 2 mu) : (fun q => Extend (Read f) q) =ᵐ[mu] U.indicator f := by
    have he := hExtAE (hRead' f)
    filter_upwards [hRaw (Read f),he] with q hq heq
    refine hq.trans (heq.trans ?_)
    by_cases hq : q ∈ U
    · simp only [ext,dif_pos hq,Set.indicator_of_mem hq,j]
      exact congrArg f (congrArg Subtype.val (ce.apply_symm_apply ⟨q,hq⟩))
    · simp only [ext,dif_neg hq,Set.indicator_of_notMem hq]
  refine ⟨Read,Extend,hRead',hRaw,hLeft,hRight,?_⟩
  intro f v
  rw [L2.inner_def,L2.inner_def]
  calc
    (∫ c, inner ℝ (Read f c) (v c) ∂nu) =
        ∫ c, inner ℝ (f (j c)) (ext v (j c)) ∂nu := by
      apply integral_congr_ae
      filter_upwards [hRead' f] with c hc
      rw [hc,hExtAt]
    _ = ∫ q in U, inner ℝ (f q) (ext v q) ∂mu :=
      hMP.integral_comp hEmbedding (fun q : P => inner ℝ (f q) (ext v q))
    _ = ∫ q, inner ℝ (f q) (ext v q) ∂mu := by
      rw [←integral_indicator hU]
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by
        by_cases hq : q ∈ U
        · simp only [Set.indicator_of_mem hq]
        · simp only [Set.indicator_of_notMem hq,hExtOff v q hq,inner_zero_right]
    _ = ∫ q, inner ℝ (f q) (Extend v q) ∂mu := by
      apply integral_congr_ae
      filter_upwards [hRaw v] with q hq
      rw [show Extend v q = ext v q from hq]

/-- The actual product chart and actual two-way Borel target isometry give
bounded maps to and from the whole cylinder. The sole temporal retraction is
the Hilbert adjoint of the original zero-extension profile. -/
theorem same_actual_target_read_and_inverse_give_the_full_cylinder_pair
    {P C E V L : Type*} [MeasurableSpace P] [MeasurableSpace C]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (mu : Measure P) (nu : Measure C) (U : Set P) (hU : MeasurableSet U)
    (ce : C ≃ U)
    (hEmbedding : MeasurableEmbedding (fun c => (ce c).val))
    (hMP : MeasurePreserving (fun c => (ce c).val) nu (mu.restrict U))
    (F : C → E ≃ₗᵢ[ℝ] V)
    (A : Lp E 2 nu ≃ₗᵢ[ℝ] Lp V 2 nu)
    (hA : ∀ x, (fun c => A x c) =ᵐ[nu] fun c => F c (x c))
    (hAinv : ∀ y, (fun c => A.symm y c) =ᵐ[nu] fun c => (F c).symm (y c))
    (Profile : Lp V 2 nu →ₗᵢ[ℝ] L) :
    ∃ (T : Lp E 2 mu →L[ℝ] L) (N : L →L[ℝ] Lp E 2 mu)
      (half : Lp E 2 mu →L[ℝ] Lp V 2 nu)
      (ReturnTime : L →L[ℝ] Lp V 2 nu),
      (∀ y, (fun c => half y c) =ᵐ[nu] fun c => F c (y (ce c).val)) ∧
      (∀ y, T y = Profile (half y)) ∧
      (∀ y, ReturnTime (Profile y) = y) ∧
      (∀ f, (fun c => N f (ce c).val) =ᵐ[nu]
        fun c => (F c).symm (ReturnTime f c)) ∧
      (∀ f, ∀ᵐ q ∂mu, q ∉ U → N f q = 0) ∧
      (∀ y, (fun q => N (T y) q) =ᵐ[mu] U.indicator y) ∧
      (∀ y f, inner ℝ (T y) f = inner ℝ y (N f)) ∧
      (∀ y, T (N (Profile y)) = Profile y) := by
  classical
  obtain ⟨Read,Extend,hRead,hExtend,hLeft,hRight,hAdj⟩ :=
    same_original_measurable_end_chart_has_its_literal_L2_return (E := E)
      mu nu U hU ce hEmbedding hMP
  let ReturnTime : L →L[ℝ] Lp V 2 nu := Profile.toContinuousLinearMap.adjoint
  have hReturn (v : Lp V 2 nu) : ReturnTime (Profile v) = v := by
    apply ext_inner_left ℝ
    intro w
    exact (Profile.toContinuousLinearMap.adjoint_inner_right w (Profile v)).trans
      (Profile.inner_map_map w v)
  let half : Lp E 2 mu →L[ℝ] Lp V 2 nu :=
    A.toContinuousLinearEquiv.toContinuousLinearMap.comp Read
  let T : Lp E 2 mu →L[ℝ] L := Profile.toContinuousLinearMap.comp half
  let N : L →L[ℝ] Lp E 2 mu := Extend.toContinuousLinearMap.comp
    (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp ReturnTime)
  have hNT (y : Lp E 2 mu) : N (T y) = Extend (Read y) := by
    change Extend (A.symm (ReturnTime (Profile (A (Read y))))) = Extend (Read y)
    rw [hReturn,A.symm_apply_apply]
  refine ⟨T,N,half,ReturnTime,?_,fun _ => rfl,hReturn,?_,?_,?_,?_,?_⟩
  · intro y
    filter_upwards [hA (Read y),hRead y] with c ha hr
    change A (Read y) c = _
    rw [ha,hr]
  · intro f
    have hp := hMP.quasiMeasurePreserving.ae (ae_restrict_of_ae
      (hExtend (A.symm (ReturnTime f))))
    filter_upwards [hp,hAinv (ReturnTime f)] with c he ha
    change Extend (A.symm (ReturnTime f)) (ce c).val = _
    rw [he]
    simp only [dif_pos (ce c).property,ce.symm_apply_apply]
    exact ha
  · intro f
    filter_upwards [hExtend (A.symm (ReturnTime f))] with q hq
    intro ho
    change Extend (A.symm (ReturnTime f)) q = 0
    rw [hq,dif_neg ho]
  · intro y
    rw [hNT]
    exact hRight y
  · intro y f
    change inner ℝ (Profile (A (Read y))) f = inner ℝ y
      (Extend (A.symm (ReturnTime f)))
    calc
      inner ℝ (Profile (A (Read y))) f = inner ℝ (A (Read y)) (ReturnTime f) :=
        (Profile.toContinuousLinearMap.adjoint_inner_right (A (Read y)) f).symm
      _ = inner ℝ (Read y) (A.symm (ReturnTime f)) := by
        have h := A.inner_map_map (Read y) (A.symm (ReturnTime f))
        simpa only [A.apply_symm_apply] using h
      _ = inner ℝ y (Extend (A.symm (ReturnTime f))) := hAdj _ _
  · intro y
    change Profile (A (Read (Extend (A.symm (ReturnTime (Profile y)))))) = Profile y
    rw [hReturn,hLeft,A.apply_symm_apply]

/-- A literal scalar L2 cutoff is symmetric in the unchanged real Hilbert
pairing. No regularity or choice of representatives beyond its AE read is
required. -/
theorem same_literal_scalar_L2_cutoff_is_symmetric
    {P E : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (mu : Measure P) (chi : P → ℝ) (M : Lp E 2 mu →L[ℝ] Lp E 2 mu)
    (hM : ∀ x, (fun q => M x q) =ᵐ[mu] fun q => chi q • x q) :
    ∀ x y, inner ℝ (M x) y = inner ℝ x (M y) := by
  intro x y
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hM x,hM y] with q hx hy
  rw [hx,hy,real_inner_smul_left,real_inner_smul_right]

/-- Exact absorption on the same target entrance gives exact absorption on
its literal inverse return by the preserved Hilbert pairing. -/
theorem same_symmetric_cutoff_absorption_passes_to_the_actual_return
    {Y L : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (T : Y →L[ℝ] L) (N : L →L[ℝ] Y)
    (hAdj : ∀ y f, inner ℝ (T y) f = inner ℝ y (N f))
    (M : Y →L[ℝ] Y) (W : L →L[ℝ] L)
    (hM : ∀ y z, inner ℝ (M y) z = inner ℝ y (M z))
    (hW : ∀ f g, inner ℝ (W f) g = inner ℝ f (W g))
    (hAbsorb : ∀ y, W (T (M y)) = T (M y)) :
    M.comp (N.comp W) = M.comp N := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro y
  change inner ℝ y (M (N (W f))) = inner ℝ y (M (N f))
  calc
    inner ℝ y (M (N (W f))) = inner ℝ (M y) (N (W f)) := (hM y _).symm
    _ = inner ℝ (T (M y)) (W f) := (hAdj (M y) (W f)).symm
    _ = inner ℝ (W (T (M y))) f := (hW _ _).symm
    _ = inner ℝ (T (M y)) f := by rw [hAbsorb]
    _ = inner ℝ (M y) (N f) := hAdj _ _
    _ = inner ℝ y (M (N f)) := hM _ _

/-- The auxiliary time derivative killed by the same target entrance is
also killed after its literal return and the retained target cutoff. -/
theorem same_symmetric_cutoff_annihilation_passes_to_the_actual_return
    {Y L : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (T : Y →L[ℝ] L) (N : L →L[ℝ] Y)
    (hAdj : ∀ y f, inner ℝ (T y) f = inner ℝ y (N f))
    (M : Y →L[ℝ] Y) (W : L →L[ℝ] L)
    (hM : ∀ y z, inner ℝ (M y) z = inner ℝ y (M z))
    (hW : ∀ f g, inner ℝ (W f) g = inner ℝ f (W g))
    (hZero : ∀ y, W (T (M y)) = 0) :
    M.comp (N.comp W) = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℝ
  intro y
  change inner ℝ y (M (N (W f))) = inner ℝ y 0
  calc
    inner ℝ y (M (N (W f))) = inner ℝ (M y) (N (W f)) := (hM y _).symm
    _ = inner ℝ (T (M y)) (W f) := (hAdj (M y) (W f)).symm
    _ = inner ℝ (W (T (M y))) f := (hW _ _).symm
    _ = 0 := by rw [hZero,inner_zero_left]
    _ = inner ℝ y 0 := (inner_zero_right _).symm

end Pro002V004.OriginalEndTargetCylinderReturn
end
end -- isolated proof unit

/- Exact preserved proof unit: Pro002V004.OriginalEndNativeReferenceRows -/
section
noncomputable section
open Set Function Filter MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Pro002V004.OriginalEndNativeReferenceRows

/-- The reference row on actual compact cylinder tensors determines the
row on the same completed cylinder. Density is taken in that actual
cylinder carrier, and no new graph completion is introduced. -/
theorem same_dense_compact_native_rows_determine_the_original_completed_row
    {I E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (generator : I → E)
    (hDense : DenseRange (Finsupp.linearCombination ℝ generator))
    (left right : E →L[ℝ] F)
    (hCore : ∀ i, left (generator i) = right (generator i)) :
    left = right := by
  have hFinite (a : I →₀ ℝ) :
      left (Finsupp.linearCombination ℝ generator a) =
        right (Finsupp.linearCombination ℝ generator a) := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,hCore]
  exact DFunLike.ext' (hDense.equalizer left.continuous right.continuous (funext hFinite))

/-- The literal indicator target roundtrip fixes every actual reference
output supported in the same end. This support is later obtained on
original native cores and then passed through their dense return. -/
theorem same_supported_reference_output_has_its_actual_target_roundtrip
    {P V E F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure P) (U : Set P)
    (T : Lp V 2 mu →L[ℝ] F) (N : F →L[ℝ] Lp V 2 mu)
    (hNT : ∀ y, (fun q => N (T y) q) =ᵐ[mu] U.indicator y)
    (PRefR : E →L[ℝ] Lp V 2 mu)
    (hSupport : ∀ v, ∀ᵐ q ∂mu, q ∉ U → PRefR v q = 0) :
    N.comp (T.comp PRefR) = PRefR := by
  apply ContinuousLinearMap.ext
  intro v
  apply Lp.ext
  filter_upwards [hNT (PRefR v),hSupport v] with q hnt hs
  change N (T (PRefR v)) q = PRefR v q
  rw [hnt]
  by_cases hq : q ∈ U
  · exact Set.indicator_of_mem hq _
  · rw [Set.indicator_of_notMem hq,hs hq]

/-- The actual uncut entrance and return rows, with their literal
auxiliary temporal multiplier, yield both retained reference identities.
The cutoff commutator is the supplied one; its sharp factor is unchanged. -/
theorem same_actual_native_reference_rows_give_both_retained_intertwinings
    {X Y E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (PRef : X →L[ℝ] Y) (M : X →L[ℝ] X) (MY : Y →L[ℝ] Y)
    (I : X →L[ℝ] E) (R : E →L[ℝ] X)
    (T : Y →L[ℝ] F) (N : F →L[ℝ] Y) (Pi : E →L[ℝ] F)
    (W DW : F →L[ℝ] F) (V : X →L[ℝ] F) (VE : E →L[ℝ] F)
    (sigma : ℝ) (D : Y →L[ℝ] Y) (J : X →L[ℝ] Y)
    (hComm : PRef.comp M = MY.comp PRef + D.comp J)
    (hEntrance : ∀ x, Pi (I x) = W (T (PRef x)) + sigma • DW (V x))
    (hEntranceAbsorb : ∀ x, W (T (PRef (M x))) = T (PRef (M x)))
    (hEntranceZero : ∀ x, DW (V (M x)) = 0)
    (hReturn : ∀ v, T (PRef (R v)) = W (Pi v) + sigma • DW (VE v))
    (hReturnSupport : ∀ v, N (T (PRef (R v))) = PRef (R v))
    (hReturnAbsorb : MY.comp (N.comp W) = MY.comp N)
    (hReturnZero : MY.comp (N.comp DW) = 0) :
    (T.comp MY).comp PRef = Pi.comp (I.comp M) - (T.comp D).comp J ∧
    PRef.comp (M.comp R) = (MY.comp N).comp Pi + D.comp (J.comp R) := by
  have hCommAt (x : X) : PRef (M x) = MY (PRef x) + D (J x) :=
    congrArg (fun f => f x) hComm
  have hLeftNative (x : X) : Pi (I (M x)) = T (PRef (M x)) := by
    rw [hEntrance,hEntranceAbsorb,hEntranceZero,smul_zero,add_zero]
  have hRightNative (v : E) : MY (PRef (R v)) = MY (N (Pi v)) := by
    rw [←hReturnSupport v,hReturn,map_add,map_smul,map_add,map_smul]
    have hW : MY (N (W (Pi v))) = MY (N (Pi v)) :=
      congrArg (fun f => f (Pi v)) hReturnAbsorb
    have hDW : MY (N (DW (VE v))) = 0 :=
      congrArg (fun f => f (VE v)) hReturnZero
    rw [hW,hDW,smul_zero,add_zero]
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    change T (MY (PRef x)) = Pi (I (M x)) - T (D (J x))
    rw [hLeftNative,hCommAt,map_add,add_sub_cancel_right]
  · apply ContinuousLinearMap.ext
    intro v
    change PRef (M (R v)) = MY (N (Pi v)) + D (J (R v))
    rw [hCommAt,hRightNative]

/-- The same original cylinder source and target roundtrips, the native
reference identities and the supplied compact sharp factor give the
exact physical local packet consumed by global assembly. -/
theorem same_native_reference_rows_supply_the_exact_original_end_local_slot
    {P V X E F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (mu : Measure P) (value PRef : X →L[ℝ] Lp V 2 mu)
    (chi : P → ℝ) (K : Set P)
    (M : X →L[ℝ] X) (MY : Lp V 2 mu →L[ℝ] Lp V 2 mu)
    (I : X →L[ℝ] E) (R : E →L[ℝ] X)
    (T : Lp V 2 mu →L[ℝ] F) (N : F →L[ℝ] Lp V 2 mu)
    (Pi : E →L[ℝ] F)
    (W DW : F →L[ℝ] F) (V0 : X →L[ℝ] F) (VE : E →L[ℝ] F)
    (sigma : ℝ) (D : Lp V 2 mu →L[ℝ] Lp V 2 mu)
    (J : X →L[ℝ] Lp V 2 mu)
    (hM : ∀ x, (fun p => value (M x) p) =ᵐ[mu] fun p => chi p • value x p)
    (hMY : ∀ y, (fun p => MY y p) =ᵐ[mu] fun p => chi p • y p)
    (hRBS : R.comp (I.comp M) = M)
    (hNT : N.comp (T.comp MY) = MY)
    (hComm : PRef.comp M = MY.comp PRef + D.comp J)
    (hEntrance : ∀ x, Pi (I x) = W (T (PRef x)) + sigma • DW (V0 x))
    (hEntranceAbsorb : ∀ x, W (T (PRef (M x))) = T (PRef (M x)))
    (hEntranceZero : ∀ x, DW (V0 (M x)) = 0)
    (hReturn : ∀ v, T (PRef (R v)) = W (Pi v) + sigma • DW (VE v))
    (hReturnSupport : ∀ v, N (T (PRef (R v))) = PRef (R v))
    (hReturnAbsorb : MY.comp (N.comp W) = MY.comp N)
    (hReturnZero : MY.comp (N.comp DW) = 0)
    (hJ : IsCompactOperator J)
    (hJRead : ∀ x, (fun p => J x p) =ᵐ[mu] K.indicator (fun p => value x p)) :
    OriginalActualCutoffLocalSlot.LocalRows mu value PRef chi K Pi
      (I.comp M) (M.comp R) (T.comp MY) (MY.comp N)
      (value.comp R) N J (J.comp R) (T.comp D) D := by
  obtain ⟨hLeft,hRight⟩ :=
    same_actual_native_reference_rows_give_both_retained_intertwinings
      PRef M MY I R T N Pi W DW V0 VE sigma D J hComm
      hEntrance hEntranceAbsorb hEntranceZero hReturn hReturnSupport
      hReturnAbsorb hReturnZero
  exact OriginalActualCutoffLocalSlot.actual_return_and_same_cutoff_rows_make_the_local_slot
    mu value PRef chi K M MY (I.comp M) R T N Pi J D hM hMY hRBS hNT
      hLeft hRight hJ hJRead

end Pro002V004.OriginalEndNativeReferenceRows
end
end -- isolated proof unit

/- Exact preserved proof unit: Pro002V004.OriginalEndTimeGraphAssembly -/
section
/- Actual full-cylinder forward proof units, with unchanged original public statements. -/

/- Original namespace unit: OriginalProductL2WeakTime -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalProductL2WeakTime

open KnotHolonomy.ProofExecution20261021
open Pro002Resume.ProductL2Profile

variable {B E : Type} [MeasurableSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
  {μ : Measure B} [SFinite μ] [IsSeparable μ]

/-- The full-cylinder profile has exactly the original product L2 norm.
This permits graph bounds to be read in the original native jet norm after
the actual end pullback, without a new equivalent norm. -/
theorem same_boundary_profile_class_has_the_exact_original_product_norm
    {f : B × ℝ → E} (hf : MemLp f 2 (μ.prod volume))
    (U : Task0606TimeConvolution.TimeL2 (Lp E 2 μ))
    (hU : U =ᵐ[volume] boundaryProfile μ f) :
    ‖U‖ = (eLpNorm f 2 (μ.prod volume)).toReal := by
  have hProfile := literal_product_L2_has_its_same_boundary_profile hf
  have hClass : U = hProfile.1.toLp (boundaryProfile μ f) := by
    apply Lp.ext
    exact hU.trans hProfile.1.coeFn_toLp.symm
  have hSq : ‖U‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    rw [hClass,toLp_norm_sq hProfile.1,toLp_norm_sq hf]
    exact hProfile.2.2
  have hNorm : ‖U‖ = ‖hf.toLp f‖ := by
    nlinarith [norm_nonneg U,norm_nonneg (hf.toLp f)]
  exact hNorm.trans (Lp.norm_toLp f hf)

private theorem product_test_memLp (x : Lp E 2 μ)
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (volume : Measure ℝ)) :
    MemLp (fun p : B × ℝ => ψ p.2 • x p.1) 2 (μ.prod volume) := by
  have hMeas : AEStronglyMeasurable (fun p : B × ℝ => ψ p.2 • x p.1)
      (μ.prod volume) :=
    hψ.aestronglyMeasurable.comp_snd.smul (Lp.aestronglyMeasurable x).comp_fst
  apply (memLp_two_iff_integrable_sq_norm hMeas).mpr
  have hInt := (Lp.memLp x).norm.integrable_sq.mul_prod hψ.norm.integrable_sq
  apply hInt.congr
  exact Eventually.of_forall fun p => by
    simp only [norm_smul, mul_pow]
    ring

private theorem product_pair_integrable
    {f : B × ℝ → E} (hf : MemLp f 2 (μ.prod volume))
    (x : Lp E 2 μ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (volume : Measure ℝ)) :
    Integrable (fun p : B × ℝ => ψ p.2 * inner ℝ (f p) (x p.1))
      (μ.prod volume) := by
  have hTest := product_test_memLp x hψ
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f)
    (hTest.toLp (fun p : B × ℝ => ψ p.2 • x p.1))).congr ?_
  filter_upwards [hf.coeFn_toLp,hTest.coeFn_toLp] with p hfp htp
  rw [hfp,htp,real_inner_smul_right]

/-- Pointwise time derivatives of the same product coefficients give the
actual weak derivative of their boundary L2 profiles. Only the two first-order
product L2 hypotheses are needed: no bounded higher derivatives and no change
of the boundary measure or coefficient representative are introduced. -/
theorem literal_joint_time_derivative_gives_the_same_weak_profile
    {f df : B × ℝ → E}
    (hf : MemLp f 2 (μ.prod volume))
    (hdf : MemLp df 2 (μ.prod volume))
    (hDeriv : ∀ᵐ b ∂μ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => f (b,s)) (df (b,t)) t) :
    ∃ (U DU : Task0606TimeConvolution.TimeL2 (Lp E 2 μ)),
      (U =ᵐ[volume] boundaryProfile μ f) ∧
      (DU =ᵐ[volume] boundaryProfile μ df) ∧
      Task0606GenericRegularity.WeakTimeDerivative (Lp E 2 μ) U DU := by
  classical
  have hF := literal_product_L2_has_its_same_boundary_profile hf
  have hD := literal_product_L2_has_its_same_boundary_profile hdf
  let U : Task0606TimeConvolution.TimeL2 (Lp E 2 μ) :=
    hF.1.toLp (boundaryProfile μ f)
  let DU : Task0606TimeConvolution.TimeL2 (Lp E 2 μ) :=
    hD.1.toLp (boundaryProfile μ df)
  have hU : U =ᵐ[volume] boundaryProfile μ f := hF.1.coeFn_toLp
  have hDU : DU =ᵐ[volume] boundaryProfile μ df := hD.1.coeFn_toLp
  refine ⟨U,DU,hU,hDU,?_⟩
  intro φ hφ x
  have hφLp : MemLp (φ : ℝ → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport hφ
  have hφdLp : MemLp (deriv (φ : ℝ → ℝ)) 2 volume :=
    ((φ.smooth 1).continuous_deriv le_rfl).memLp_of_hasCompactSupport hφ.deriv
  have hTest0 := product_pair_integrable hf x hφLp
  have hTest1 := product_pair_integrable hf x hφdLp
  have hTest2 := product_pair_integrable hdf x hφLp
  have hParts : (fun b => ∫ t : ℝ,
      deriv (φ : ℝ → ℝ) t * inner ℝ (f (b,t)) (x b)) =ᵐ[μ]
      fun b => -(∫ t : ℝ, φ t * inner ℝ (df (b,t)) (x b)) := by
    filter_upwards [hDeriv,hTest0.prod_right_ae,hTest1.prod_right_ae,
      hTest2.prod_right_ae] with b hb h0 h1 h2
    have hProductDeriv (t : ℝ) :
        HasDerivAt (fun s : ℝ => φ s * inner ℝ (f (b,s)) (x b))
          (deriv (φ : ℝ → ℝ) t * inner ℝ (f (b,t)) (x b) +
            φ t * inner ℝ (df (b,t)) (x b)) t := by
      have hInner : HasDerivAt (fun s : ℝ => inner ℝ (f (b,s)) (x b))
          (inner ℝ (df (b,t)) (x b)) t := by
        simpa only [inner_zero_right,zero_add] using
          (hb t).inner ℝ (hasDerivAt_const t (x b))
      exact (φ.hasDerivAt t).mul hInner
    have hZero := integral_eq_zero_of_hasDerivAt_of_integrable
      hProductDeriv (h1.add h2) h0
    rw [integral_add h1 h2] at hZero
    exact eq_neg_of_add_eq_zero_left hZero
  have hReadU : ∀ᵐ t ∂(volume : Measure ℝ),
      inner ℝ (U t) x = ∫ b, inner ℝ (f (b,t)) (x b) ∂μ := by
    filter_upwards [hU,hF.2.1] with t ht hRead
    change U t = boundaryProfile μ f t at ht
    rw [ht,L2.inner_def]
    exact integral_congr_ae (hRead.mono fun b hb =>
      congrArg (fun v => inner ℝ v (x b)) hb)
  have hReadDU : ∀ᵐ t ∂(volume : Measure ℝ),
      inner ℝ (DU t) x = ∫ b, inner ℝ (df (b,t)) (x b) ∂μ := by
    filter_upwards [hDU,hD.2.1] with t ht hRead
    change DU t = boundaryProfile μ df t at ht
    rw [ht,L2.inner_def]
    exact integral_congr_ae (hRead.mono fun b hb =>
      congrArg (fun v => inner ℝ v (x b)) hb)
  calc
    (∫ t : ℝ, deriv (φ : ℝ → ℝ) t * inner ℝ (U t) x) =
        ∫ t : ℝ, ∫ b, deriv (φ : ℝ → ℝ) t * inner ℝ (f (b,t)) (x b) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hReadU] with t ht
      rw [ht,integral_const_mul]
    _ = ∫ p : B × ℝ, deriv (φ : ℝ → ℝ) p.2 * inner ℝ (f p) (x p.1)
        ∂μ.prod volume := (integral_prod_symm _ hTest1).symm
    _ = ∫ b, (∫ t : ℝ, deriv (φ : ℝ → ℝ) t * inner ℝ (f (b,t)) (x b)) ∂μ :=
      integral_prod _ hTest1
    _ = ∫ b, -(∫ t : ℝ, φ t * inner ℝ (df (b,t)) (x b)) ∂μ :=
      integral_congr_ae hParts
    _ = -(∫ b, (∫ t : ℝ, φ t * inner ℝ (df (b,t)) (x b)) ∂μ) := integral_neg _
    _ = -(∫ p : B × ℝ, φ p.2 * inner ℝ (df p) (x p.1) ∂μ.prod volume) := by
      rw [integral_prod _ hTest2]
    _ = -(∫ t : ℝ, ∫ b, φ t * inner ℝ (df (b,t)) (x b) ∂μ) := by
      rw [integral_prod_symm _ hTest2]
    _ = -(∫ t : ℝ, φ t * inner ℝ (DU t) x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hReadDU] with t ht
      rw [ht,integral_const_mul]

end Pro002V004.OriginalProductL2WeakTime

end -- noncomputable section for OriginalProductL2WeakTime


/- Original namespace unit: OriginalHalfLineCutoffWeakTime -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalHalfLineCutoffWeakTime

open KnotHolonomy.ProofExecution20261021
open Pro002Resume.ProductL2Profile
open Pro002V004.OriginalProductL2WeakTime

private theorem halfTime_embedding :
    MeasurableEmbedding (fun t : HalfTime => (t : ℝ)) :=
  MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet

private theorem halfTime_map :
    Measure.map (fun t : HalfTime => (t : ℝ)) halfTimeMeasure =
      (volume : Measure ℝ).restrict (Set.Ioi 1) := by
  rw [halfTimeMeasure,halfTime_embedding.map_comap,Subtype.range_coe]

private instance : SigmaFinite halfTimeMeasure := by
  apply SigmaFinite.of_map halfTimeMeasure halfTime_embedding.measurable.aemeasurable
  rw [halfTime_map]
  infer_instance

variable {B E : Type} [MeasurableSpace B] [NormedAddCommGroup E]
  {μ : Measure B} [SFinite μ]

/-- The zero extension uses exactly the original halfline subtype-comap
measure. This equality neither discards nor identifies the negative-time
part of an arbitrary full-cylinder function. -/
theorem same_halfline_product_Lp_has_its_literal_zero_extension
    (f : B × HalfTime → E) (p : ℝ≥0∞) :
    MemLp (literalZeroExtension f) p (μ.prod volume) ↔
      MemLp f p (μ.prod halfTimeMeasure) := by
  classical
  let j : B × HalfTime → B × ℝ := Prod.map id Subtype.val
  have hj : MeasurableEmbedding j :=
    MeasurableEmbedding.id.prodMap halfTime_embedding
  have hSet : {z : B × ℝ | 1 < z.2} = Set.univ ×ˢ Set.Ioi (1 : ℝ) := by
    ext z
    simp
  have hMap : Measure.map j (μ.prod halfTimeMeasure) =
      (μ.prod volume).restrict {z : B × ℝ | 1 < z.2} := by
    change Measure.map (Prod.map id (fun t : HalfTime => (t : ℝ))) _ = _
    rw [← Measure.map_prod_map μ halfTimeMeasure measurable_id
      halfTime_embedding.measurable,Measure.map_id,halfTime_map,hSet,
      ← Measure.prod_restrict,Measure.restrict_univ]
  have hIndicator : {z : B × ℝ | 1 < z.2}.indicator (literalZeroExtension f) =
      literalZeroExtension f := by
    funext z
    by_cases hz : 1 < z.2
    · simp [hz]
    · simp [hz,literalZeroExtension]
  have hComp : literalZeroExtension f ∘ j = f := by
    funext z
    change (if h : 1 < z.2.val then f (z.1,⟨z.2.val,h⟩) else 0) = f z
    rw [dite_eq_left (show 1 < z.2.val from z.2.property)]
  calc
    MemLp (literalZeroExtension f) p (μ.prod volume) ↔
        MemLp ({z : B × ℝ | 1 < z.2}.indicator (literalZeroExtension f)) p
          (μ.prod volume) := by rw [hIndicator]
    _ ↔ MemLp (literalZeroExtension f) p
        ((μ.prod volume).restrict {z : B × ℝ | 1 < z.2}) :=
      memLp_indicator_iff_restrict (measurableSet_lt measurable_const measurable_snd)
    _ ↔ MemLp (literalZeroExtension f ∘ j) p (μ.prod halfTimeMeasure) := by
      rw [← hMap]
      exact hj.memLp_map_measure_iff
    _ ↔ MemLp f p (μ.prod halfTimeMeasure) := by rw [hComp]

/-- Literal zero extension preserves the same extended Lp norm, including
the exact subtype-comap time measure. It adds no unconstrained negative-time
component to a native end read. -/
theorem same_halfline_product_norm_is_its_literal_zero_extension_norm
    (f : B × HalfTime → E) (p : ℝ≥0∞) :
    eLpNorm (literalZeroExtension f) p (μ.prod volume) =
      eLpNorm f p (μ.prod halfTimeMeasure) := by
  classical
  let j : B × HalfTime → B × ℝ := Prod.map id Subtype.val
  have hj : MeasurableEmbedding j :=
    MeasurableEmbedding.id.prodMap halfTime_embedding
  have hSet : {z : B × ℝ | 1 < z.2} = Set.univ ×ˢ Set.Ioi (1 : ℝ) := by
    ext z
    simp
  have hMap : Measure.map j (μ.prod halfTimeMeasure) =
      (μ.prod volume).restrict {z : B × ℝ | 1 < z.2} := by
    change Measure.map (Prod.map id (fun t : HalfTime => (t : ℝ))) _ = _
    rw [← Measure.map_prod_map μ halfTimeMeasure measurable_id
      halfTime_embedding.measurable,Measure.map_id,halfTime_map,hSet,
      ← Measure.prod_restrict,Measure.restrict_univ]
  have hIndicator : {z : B × ℝ | 1 < z.2}.indicator (literalZeroExtension f) =
      literalZeroExtension f := by
    funext z
    by_cases hz : 1 < z.2
    · simp [hz]
    · simp [hz,literalZeroExtension]
  have hComp : literalZeroExtension f ∘ j = f := by
    funext z
    change (if h : 1 < z.2.val then f (z.1,⟨z.2.val,h⟩) else 0) = f z
    rw [dite_eq_left (show 1 < z.2.val from z.2.property)]
  calc
    eLpNorm (literalZeroExtension f) p (μ.prod volume) =
        eLpNorm ({z : B × ℝ | 1 < z.2}.indicator (literalZeroExtension f)) p
          (μ.prod volume) := by rw [hIndicator]
    _ = eLpNorm (literalZeroExtension f) p
        ((μ.prod volume).restrict {z : B × ℝ | 1 < z.2}) :=
      eLpNorm_indicator_eq_eLpNorm_restrict
        (measurableSet_lt measurable_const measurable_snd)
    _ = eLpNorm (literalZeroExtension f ∘ j) p (μ.prod halfTimeMeasure) := by
      rw [← hMap]
      exact hj.eLpNorm_map_measure
    _ = eLpNorm f p (μ.prod halfTimeMeasure) := by rw [hComp]

variable [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [IsSeparable μ]

/-- A genuine end cutoff vanishing on `t ≤ 2` has no artificial boundary
derivative at `t = 1`. Its literal zero extension has the actual product-rule
weak derivative in the original full-cylinder Hilbert space. -/
theorem same_cutoff_halfline_coefficients_have_their_actual_full_time_graph
    {f df : B × HalfTime → E}
    (hf : MemLp f 2 (μ.prod halfTimeMeasure))
    (hdf : MemLp df 2 (μ.prod halfTimeMeasure))
    (hDeriv : ∀ᵐ b ∂μ, ∀ t : HalfTime,
      HasDerivAt (fun r => f (b,halfTimeCurve t r)) (df (b,t)) t.val)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχzero : ∀ t : ℝ, t ≤ 2 → χ t = 0)
    (C D : ℝ) (hχbound : ∀ t : ℝ, ‖χ t‖ ≤ C)
    (hχdbound : ∀ t : ℝ, ‖deriv χ t‖ ≤ D) :
    let F := fun p : B × HalfTime => χ p.2.val • f p
    let DF := fun p : B × HalfTime =>
      deriv χ p.2.val • f p + χ p.2.val • df p
    ∃ (U DU : Task0606TimeConvolution.TimeL2 (Lp E 2 μ)),
      (U =ᵐ[volume] boundaryProfile μ (literalZeroExtension F)) ∧
      (DU =ᵐ[volume] boundaryProfile μ (literalZeroExtension DF)) ∧
      Task0606GenericRegularity.WeakTimeDerivative (Lp E 2 μ) U DU := by
  classical
  intro F DF
  have hTimeMeas : Measurable (fun p : B × HalfTime => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have hF : MemLp F 2 (μ.prod halfTimeMeasure) := by
    apply hf.of_le_mul (c := C)
      ((hχ.continuous.measurable.comp hTimeMeas).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      dsimp [F]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχbound p.2.val) (norm_nonneg _)
  have hDfFirst : MemLp (fun p : B × HalfTime => deriv χ p.2.val • f p) 2
      (μ.prod halfTimeMeasure) := by
    apply hf.of_le_mul (c := D)
      (((hχ.continuous_deriv le_rfl).measurable.comp hTimeMeas).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change ‖deriv χ p.2.val • f p‖ ≤ D * ‖f p‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχdbound p.2.val) (norm_nonneg _)
  have hDfSecond : MemLp (fun p : B × HalfTime => χ p.2.val • df p) 2
      (μ.prod halfTimeMeasure) := by
    apply hdf.of_le_mul (c := C)
      ((hχ.continuous.measurable.comp hTimeMeas).aestronglyMeasurable.smul
        hdf.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change ‖χ p.2.val • df p‖ ≤ C * ‖df p‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχbound p.2.val) (norm_nonneg _)
  have hDF : MemLp DF 2 (μ.prod halfTimeMeasure) := hDfFirst.add hDfSecond
  have hFullF : MemLp (literalZeroExtension F) 2 (μ.prod volume) :=
    (same_halfline_product_Lp_has_its_literal_zero_extension F 2).mpr hF
  have hFullDF : MemLp (literalZeroExtension DF) 2 (μ.prod volume) :=
    (same_halfline_product_Lp_has_its_literal_zero_extension DF 2).mpr hDF
  apply literal_joint_time_derivative_gives_the_same_weak_profile hFullF hFullDF
  filter_upwards [hDeriv] with b hb
  intro t
  by_cases ht : 1 < t
  · let tm : HalfTime := ⟨t,ht⟩
    have hLocal : (fun r => literalZeroExtension F (b,r)) =ᶠ[𝓝 t]
        (fun r => χ r • f (b,halfTimeCurve tm r)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
      have hr' : 1 < r := hr
      simp only [literalZeroExtension,halfTimeCurve,F,dite_eq_left hr']
    have hProduct := (hχ.differentiable (by norm_num) t).hasDerivAt.smul (hb tm)
    have hCenter : halfTimeCurve tm t = tm := by
      simp [halfTimeCurve,tm,ht]
    have hAt : literalZeroExtension DF (b,t) =
        deriv χ t • f (b,tm) + χ t • df (b,tm) := by
      simp [literalZeroExtension,DF,ht,tm]
    rw [hAt]
    simpa only [hCenter,add_comm] using hProduct.congr_of_eventuallyEq hLocal
  · have ht2 : t < 2 := lt_of_le_of_lt (le_of_not_gt ht) (by norm_num)
    have hLocal : (fun r => literalZeroExtension F (b,r)) =ᶠ[𝓝 t]
        (fun _ => (0 : E)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht2] with r hr
      by_cases hr1 : 1 < r
      · simp [literalZeroExtension,F,hr1,hχzero r hr.le]
      · simp [literalZeroExtension,hr1]
    have hAt : literalZeroExtension DF (b,t) = 0 := by
      simp [literalZeroExtension,ht]
    rw [hAt]
    exact (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hLocal

end Pro002V004.OriginalHalfLineCutoffWeakTime

end -- noncomputable section for OriginalHalfLineCutoffWeakTime


/- Original namespace unit: OriginalHalfLineLinearProfile -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalHalfLineLinearProfile

open Pro002V004.OriginalHalfLineCutoffWeakTime

variable {B E : Type} [MeasurableSpace B] [NormedAddCommGroup E]
  {μ : Measure B} [SFinite μ]

/-- Almost-everywhere equality on the actual halfline product survives its
literal zero extension, with the same subtype-comap time measure. -/
theorem same_halfline_ae_read_has_the_same_literal_zero_extension
    {f g : B × HalfTime → E} (hfg : f =ᵐ[μ.prod halfTimeMeasure] g) :
    literalZeroExtension f =ᵐ[μ.prod volume] literalZeroExtension g := by
  classical
  let j : B × HalfTime → B × ℝ := Prod.map id Subtype.val
  have ht : MeasurableEmbedding (fun t : HalfTime => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  have hj : MeasurableEmbedding j := MeasurableEmbedding.id.prodMap ht
  have hTime : Measure.map (fun t : HalfTime => (t : ℝ)) halfTimeMeasure =
      (volume : Measure ℝ).restrict (Set.Ioi 1) := by
    rw [halfTimeMeasure,ht.map_comap,Subtype.range_coe]
  have hSet : {z : B × ℝ | 1 < z.2} = Set.univ ×ˢ Set.Ioi (1 : ℝ) := by
    ext z
    simp
  have hMap : Measure.map j (μ.prod halfTimeMeasure) =
      (μ.prod volume).restrict {z : B × ℝ | 1 < z.2} := by
    change Measure.map (Prod.map id (fun t : HalfTime => (t : ℝ))) _ = _
    rw [← Measure.map_prod_map μ halfTimeMeasure measurable_id ht.measurable,
      Measure.map_id,hTime,hSet,← Measure.prod_restrict,Measure.restrict_univ]
  have hMapped : literalZeroExtension f =ᵐ[Measure.map j (μ.prod halfTimeMeasure)]
      literalZeroExtension g := by
    apply hj.ae_map_iff.mpr
    filter_upwards [hfg] with z hz
    change (if h : 1 < z.2.val then f (z.1,⟨z.2.val,h⟩) else 0) =
      (if h : 1 < z.2.val then g (z.1,⟨z.2.val,h⟩) else 0)
    simpa only [dite_eq_left (show 1 < z.2.val from z.2.property)] using hz
  rw [hMap] at hMapped
  have hInside := (ae_restrict_iff'
    (measurableSet_lt measurable_const measurable_snd)).mp hMapped
  filter_upwards [hInside] with z hz
  by_cases h : 1 < z.2
  · exact hz h
  · simp [literalZeroExtension,h]

section NormedScalar
variable [NormedSpace ℝ E]

/-- The actual product L2 class extended by zero on `t ≤ 1`. -/
def zeroExtendLp (f : Lp E 2 (μ.prod halfTimeMeasure)) : Lp E 2 (μ.prod (volume : Measure ℝ)) :=
  ((same_halfline_product_Lp_has_its_literal_zero_extension f 2).mpr
    (Lp.memLp f)).toLp (literalZeroExtension f)

theorem zeroExtendLp_coefficients (f : Lp E 2 (μ.prod halfTimeMeasure)) :
    zeroExtendLp f =ᵐ[μ.prod volume] literalZeroExtension f :=
  ((same_halfline_product_Lp_has_its_literal_zero_extension f 2).mpr
    (Lp.memLp f)).coeFn_toLp

theorem zeroExtendLp_norm (f : Lp E 2 (μ.prod halfTimeMeasure)) :
    ‖zeroExtendLp f‖ = ‖f‖ := by
  rw [zeroExtendLp,Lp.norm_toLp,
    same_halfline_product_norm_is_its_literal_zero_extension_norm,Lp.norm_def]

theorem zeroExtendLp_add (f g : Lp E 2 (μ.prod halfTimeMeasure)) :
    zeroExtendLp (f + g) = zeroExtendLp f + zeroExtendLp g := by
  have hAdd := same_halfline_ae_read_has_the_same_literal_zero_extension
    (Lp.coeFn_add f g)
  apply Lp.ext
  filter_upwards [zeroExtendLp_coefficients (f + g),zeroExtendLp_coefficients f,
    zeroExtendLp_coefficients g,Lp.coeFn_add (zeroExtendLp f) (zeroExtendLp g),hAdd]
    with z hfg hf hg hz hRead
  rw [hfg,hz]
  change literalZeroExtension (fun p => (f + g) p) z =
    zeroExtendLp f z + zeroExtendLp g z
  rw [hf,hg,hRead]
  by_cases h : 1 < z.2 <;> simp [literalZeroExtension,h]

theorem zeroExtendLp_smul (c : ℝ) (f : Lp E 2 (μ.prod halfTimeMeasure)) :
    zeroExtendLp (c • f) = c • zeroExtendLp f := by
  have hSmul := same_halfline_ae_read_has_the_same_literal_zero_extension
    (Lp.coeFn_smul c f)
  apply Lp.ext
  filter_upwards [zeroExtendLp_coefficients (c • f),zeroExtendLp_coefficients f,
    Lp.coeFn_smul c (zeroExtendLp f),hSmul] with z hcf hf hz hRead
  rw [hcf,hz]
  change literalZeroExtension (fun p => (c • f) p) z = c • zeroExtendLp f z
  rw [hf,hRead]
  by_cases h : 1 < z.2 <;> simp [literalZeroExtension,h]

/-- The unchanged halfline product L2 space has an actual linear isometric
inclusion in the full product L2 space, with exactly zero negative-time data. -/
def zeroExtendLinear : Lp E 2 (μ.prod halfTimeMeasure) →ₗᵢ[ℝ]
    Lp E 2 (μ.prod (volume : Measure ℝ)) where
  toFun := zeroExtendLp
  map_add' := zeroExtendLp_add
  map_smul' := zeroExtendLp_smul
  norm_map' := zeroExtendLp_norm

end NormedScalar

variable [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [IsSeparable μ]

/-- The actual halfline product coefficients, extended by zero, read into
precisely the original full-cylinder boundary Hilbert space. -/
def fullCylinderLinearProfile : Lp E 2 (μ.prod halfTimeMeasure) →ₗᵢ[ℝ]
    KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2 (Lp E 2 μ) :=
  Pro002Resume.ProductL2LinearRead.linearRead.comp zeroExtendLinear

theorem fullCylinderLinearProfile_coefficients
    (f : Lp E 2 (μ.prod halfTimeMeasure)) :
    ∀ᵐ t : ℝ ∂volume, ∀ᵐ b ∂μ,
      fullCylinderLinearProfile f t b = literalZeroExtension f (b,t) := by
  have hRead := Pro002Resume.ProductL2LinearRead.read_coefficients (zeroExtendLp f)
  have hZero : ∀ᵐ t : ℝ ∂volume, ∀ᵐ b ∂μ,
      zeroExtendLp f (b,t) = literalZeroExtension f (b,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume) (ν := μ)).quasiMeasurePreserving.ae
        (zeroExtendLp_coefficients f))
  filter_upwards [hRead,hZero] with t ht hz
  filter_upwards [ht,hz] with b hb hzb
  exact hb.trans hzb

theorem fullCylinderLinearProfile_has_the_literal_profile
    (f : Lp E 2 (μ.prod halfTimeMeasure)) :
    fullCylinderLinearProfile f =ᵐ[volume]
      Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension f) := by
  have hLp := (same_halfline_product_Lp_has_its_literal_zero_extension f 2).mpr
    (Lp.memLp f)
  have hProfile := Pro002Resume.ProductL2Profile.literal_product_L2_has_its_same_boundary_profile hLp
  filter_upwards [fullCylinderLinearProfile_coefficients f,hProfile.2.1]
    with t hReadAt hProfileAt
  exact Lp.ext (Filter.EventuallyEq.trans hReadAt (Filter.EventuallyEq.symm hProfileAt))

theorem fullCylinderLinearProfile_norm (f : Lp E 2 (μ.prod halfTimeMeasure)) :
    ‖fullCylinderLinearProfile f‖ = ‖f‖ :=
  fullCylinderLinearProfile.norm_map f

end Pro002V004.OriginalHalfLineLinearProfile

end -- noncomputable section for OriginalHalfLineLinearProfile


/- Original namespace unit: OriginalHalfLineSpatialGraph -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 600000

namespace Pro002V004.OriginalHalfLineSpatialGraph

open KnotHolonomy.ProofExecution20261021
open Pro002Resume.ProductL2Profile
open Pro002V004.OriginalHalfLineCutoffWeakTime

variable {B E : Type} [MeasurableSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
  {μ : Measure B} [SFinite μ] [IsSeparable μ]

private theorem profile_of_cutoff_extension_at
    (f : B × HalfTime → E) (χ : ℝ → ℝ) (t : HalfTime)
    (hf : MemLp (fun b => f (b,t)) 2 μ) :
    boundaryProfile μ
        (literalZeroExtension (fun p : B × HalfTime => χ p.2.val • f p)) t.val =
      χ t.val • boundaryProfile μ f t := by
  classical
  have heq : (fun b => literalZeroExtension
      (fun p : B × HalfTime => χ p.2.val • f p) (b,t.val)) =
      fun b => χ t.val • f (b,t) := by
    funext b
    change (if h : 1 < t.val then χ t.val • f (b,⟨t.val,h⟩) else 0) = _
    rw [dite_eq_left (show 1 < t.val from t.property)]
  change (if h : MemLp (fun b => literalZeroExtension
      (fun p : B × HalfTime => χ p.2.val • f p) (b,t.val)) 2 μ
    then h.toLp _ else 0) = χ t.val • boundaryProfile μ f t
  have hScaled : MemLp (fun b => χ t.val • f (b,t)) 2 μ := hf.const_smul (χ t.val)
  rw [heq,dite_eq_left hScaled,boundaryProfile,dite_eq_left hf]
  exact MemLp.toLp_const_smul (χ t.val) hf

private theorem profile_of_zero_extension_outside
    (f : B × HalfTime → E) {t : ℝ} (ht : ¬ 1 < t) :
    boundaryProfile μ (literalZeroExtension f) t = 0 := by
  classical
  have heq : (fun b => literalZeroExtension f (b,t)) = (fun _ : B => (0 : E)) := by
    funext b
    simp only [literalZeroExtension,dite_eq_right ht]
  have hZero : MemLp (fun _ : B => (0 : E)) 2 μ := MemLp.zero'
  rw [boundaryProfile,heq,dite_eq_left hZero]
  apply Lp.ext
  exact hZero.coeFn_toLp.trans (Lp.coeFn_zero E 2 μ).symm

/-- The same closed boundary operator graph is preserved by the literal
time cutoff and zero extension. The negative-time value is the actual zero
pair, which belongs to the graph because the operator is linear. -/
theorem same_halfline_spatial_graph_survives_its_literal_cutoff_extension
    (T : (Lp E 2 μ) →ₗ.[ℝ] (Lp E 2 μ))
    {f g : B × HalfTime → E}
    (hf : MemLp f 2 (μ.prod halfTimeMeasure))
    (hg : MemLp g 2 (μ.prod halfTimeMeasure))
    (hGraph : ∀ᵐ t ∂halfTimeMeasure,
      (boundaryProfile μ f t,boundaryProfile μ g t) ∈ T.graph)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (C : ℝ)
    (hχbound : ∀ t : ℝ, ‖χ t‖ ≤ C)
    (U : Task0606TimeConvolution.TimeL2 (Lp E 2 μ))
    (hU : U =ᵐ[volume] boundaryProfile μ
      (literalZeroExtension (fun p : B × HalfTime => χ p.2.val • f p))) :
    ∃ UW : Task0606TimeConvolution.TimeL2 (Lp E 2 μ),
      (UW =ᵐ[volume] boundaryProfile μ
        (literalZeroExtension (fun p : B × HalfTime => χ p.2.val • g p))) ∧
      (∀ᵐ t : ℝ ∂volume, (U t,UW t) ∈ T.graph) := by
  classical
  have hTimeEmbedding : MeasurableEmbedding (fun t : HalfTime => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  have hTimeMap : Measure.map (fun t : HalfTime => (t : ℝ)) halfTimeMeasure =
      (volume : Measure ℝ).restrict (Set.Ioi 1) := by
    rw [halfTimeMeasure,hTimeEmbedding.map_comap,Subtype.range_coe]
  letI : SigmaFinite halfTimeMeasure := by
    apply SigmaFinite.of_map halfTimeMeasure hTimeEmbedding.measurable.aemeasurable
    rw [hTimeMap]
    infer_instance
  let G := fun p : B × HalfTime => χ p.2.val • g p
  have hGLp : MemLp G 2 (μ.prod halfTimeMeasure) := by
    apply hg.of_le_mul
      ((hχ.comp (measurable_subtype_coe.comp measurable_snd)).aestronglyMeasurable.smul
        hg.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      dsimp [G]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχbound p.2.val) (norm_nonneg _)
  have hFullG : MemLp (literalZeroExtension G) 2 (μ.prod volume) :=
    (same_halfline_product_Lp_has_its_literal_zero_extension G 2).mpr hGLp
  have hProfile := literal_product_L2_has_its_same_boundary_profile hFullG
  let UW : Task0606TimeConvolution.TimeL2 (Lp E 2 μ) :=
    hProfile.1.toLp (boundaryProfile μ (literalZeroExtension G))
  have hUW : UW =ᵐ[volume] boundaryProfile μ (literalZeroExtension G) :=
    hProfile.1.coeFn_toLp
  refine ⟨UW,hUW,?_⟩
  have hfSlices := (Pro002Resume.ProductL2Slices.literal_product_L2_has_boundary_slices hf).1
  have hgSlices := (Pro002Resume.ProductL2Slices.literal_product_L2_has_boundary_slices hg).1
  have hGood : ∀ᵐ t ∂halfTimeMeasure,
      MemLp (fun b => f (b,t)) 2 μ ∧ MemLp (fun b => g (b,t)) 2 μ ∧
        (boundaryProfile μ f t,boundaryProfile μ g t) ∈ T.graph := by
    filter_upwards [hfSlices,hgSlices,hGraph] with t hft hgt hgtGraph
    exact ⟨hft,hgt,hgtGraph⟩
  have hMapped : ∀ᵐ r ∂(Measure.map (fun t : HalfTime => (t : ℝ)) halfTimeMeasure),
      ∀ hr : 1 < r,
      MemLp (fun b => f (b,⟨r,hr⟩)) 2 μ ∧ MemLp (fun b => g (b,⟨r,hr⟩)) 2 μ ∧
        (boundaryProfile μ f ⟨r,hr⟩,boundaryProfile μ g ⟨r,hr⟩) ∈ T.graph := by
    apply hTimeEmbedding.ae_map_iff.mpr
    filter_upwards [hGood] with t ht
    intro _hr
    exact ht
  rw [hTimeMap] at hMapped
  have hWhole := (ae_restrict_iff' isOpen_Ioi.measurableSet).mp hMapped
  filter_upwards [hWhole,hU,hUW] with r hr hUr hWr
  change U r = _ at hUr
  change UW r = _ at hWr
  rw [hUr,hWr]
  by_cases hr1 : 1 < r
  · obtain ⟨hfr,hgr,hGraphR⟩ := hr hr1 hr1
    rw [profile_of_cutoff_extension_at f χ ⟨r,hr1⟩ hfr,
      profile_of_cutoff_extension_at g χ ⟨r,hr1⟩ hgr]
    exact T.graph.smul_mem (χ r) hGraphR
  · rw [profile_of_zero_extension_outside _ hr1,profile_of_zero_extension_outside _ hr1]
    exact T.graph.zero_mem

end Pro002V004.OriginalHalfLineSpatialGraph

end -- noncomputable section for OriginalHalfLineSpatialGraph


/- Original namespace unit: OriginalHalfLineInteriorCutoffGraph -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
open KnotHolonomy.ProofExecution20261021
open Pro002Resume.ProductL2Profile
open Pro002V004.OriginalProductL2WeakTime
open Pro002V004.OriginalHalfLineCutoffWeakTime
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1200000

namespace Pro002V004.OriginalHalfLineInteriorCutoffGraph

variable {B E : Type} [MeasurableSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]
  {μ : Measure B} [SFinite μ] [IsSeparable μ]

/-- An actual cutoff with a fixed positive gap from the end chart boundary
has the literal product-rule derivative after zero extension. The retained
return uses τ = 3/2; the original τ = 2 theorem is left unchanged. -/
theorem same_interior_cutoff_has_the_actual_full_time_graph
    {f df : B × HalfTime → E}
    (hf : MemLp f 2 (μ.prod halfTimeMeasure))
    (hdf : MemLp df 2 (μ.prod halfTimeMeasure))
    (hDeriv : ∀ᵐ b ∂μ, ∀ t : HalfTime,
      HasDerivAt (fun r => f (b,halfTimeCurve t r)) (df (b,t)) t.val)
    (τ : ℝ) (hτ : 1 < τ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχzero : ∀ t : ℝ, t ≤ τ → χ t = 0)
    (C D : ℝ) (hχbound : ∀ t : ℝ, ‖χ t‖ ≤ C)
    (hχdbound : ∀ t : ℝ, ‖deriv χ t‖ ≤ D) :
    let F := fun p : B × HalfTime => χ p.2.val • f p
    let DF := fun p : B × HalfTime =>
      deriv χ p.2.val • f p + χ p.2.val • df p
    ∃ (U DU : Task0606TimeConvolution.TimeL2 (Lp E 2 μ)),
      (U =ᵐ[volume] boundaryProfile μ (literalZeroExtension F)) ∧
      (DU =ᵐ[volume] boundaryProfile μ (literalZeroExtension DF)) ∧
      Task0606GenericRegularity.WeakTimeDerivative (Lp E 2 μ) U DU := by
  classical
  intro F DF
  have hTimeMeas : Measurable (fun p : B × HalfTime => p.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have hF : MemLp F 2 (μ.prod halfTimeMeasure) := by
    apply hf.of_le_mul (c := C)
      ((hχ.continuous.measurable.comp hTimeMeas).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      dsimp [F]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχbound p.2.val) (norm_nonneg _)
  have hDfFirst : MemLp (fun p : B × HalfTime => deriv χ p.2.val • f p) 2
      (μ.prod halfTimeMeasure) := by
    apply hf.of_le_mul (c := D)
      (((hχ.continuous_deriv le_rfl).measurable.comp hTimeMeas).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change ‖deriv χ p.2.val • f p‖ ≤ D * ‖f p‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχdbound p.2.val) (norm_nonneg _)
  have hDfSecond : MemLp (fun p : B × HalfTime => χ p.2.val • df p) 2
      (μ.prod halfTimeMeasure) := by
    apply hdf.of_le_mul (c := C)
      ((hχ.continuous.measurable.comp hTimeMeas).aestronglyMeasurable.smul
        hdf.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change ‖χ p.2.val • df p‖ ≤ C * ‖df p‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hχbound p.2.val) (norm_nonneg _)
  have hDF : MemLp DF 2 (μ.prod halfTimeMeasure) := hDfFirst.add hDfSecond
  have hFullF : MemLp (literalZeroExtension F) 2 (μ.prod volume) :=
    (same_halfline_product_Lp_has_its_literal_zero_extension F 2).mpr hF
  have hFullDF : MemLp (literalZeroExtension DF) 2 (μ.prod volume) :=
    (same_halfline_product_Lp_has_its_literal_zero_extension DF 2).mpr hDF
  apply literal_joint_time_derivative_gives_the_same_weak_profile hFullF hFullDF
  filter_upwards [hDeriv] with b hb
  intro t
  by_cases ht : 1 < t
  · let tm : HalfTime := ⟨t,ht⟩
    have hLocal : (fun r => literalZeroExtension F (b,r)) =ᶠ[𝓝 t]
        (fun r => χ r • f (b,halfTimeCurve tm r)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
      have hr' : 1 < r := hr
      simp only [literalZeroExtension,halfTimeCurve,F,dite_eq_left hr']
    have hProduct := (hχ.differentiable (by norm_num) t).hasDerivAt.smul (hb tm)
    have hCenter : halfTimeCurve tm t = tm := by
      simp [halfTimeCurve,tm,ht]
    have hAt : literalZeroExtension DF (b,t) =
        deriv χ t • f (b,tm) + χ t • df (b,tm) := by
      simp [literalZeroExtension,DF,ht,tm]
    rw [hAt]
    simpa only [hCenter,add_comm] using hProduct.congr_of_eventuallyEq hLocal
  · have ht2 : t < τ := lt_of_le_of_lt (le_of_not_gt ht) hτ
    have hLocal : (fun r => literalZeroExtension F (b,r)) =ᶠ[𝓝 t]
        (fun _ => (0 : E)) := by
      filter_upwards [isOpen_Iio.mem_nhds ht2] with r hr
      by_cases hr1 : 1 < r
      · simp [literalZeroExtension,F,hr1,hχzero r hr.le]
      · simp [literalZeroExtension,hr1]
    have hAt : literalZeroExtension DF (b,t) = 0 := by
      simp [literalZeroExtension,ht]
    rw [hAt]
    exact (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hLocal

end Pro002V004.OriginalHalfLineInteriorCutoffGraph

end

/- Original namespace unit: OriginalHalfLineContinuousGraphReads -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalHalfLineLinearProfile
open Pro002Resume.ProductL2Profile
open KnotHolonomy.ProofExecution20261021
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002V004.OriginalHalfLineContinuousGraphReads

/-- Multiplication by the actual bounded scalar function is a continuous
linear operator on the unchanged measured L2 space, with literal AE action. -/
theorem same_bounded_scalar_has_its_literal_L2_multiplier
    {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) (a : A → ℝ) (ha : AEStronglyMeasurable a μ)
    (C : ℝ) (hC : ∀ᵐ p ∂μ, ‖a p‖ ≤ C) :
    ∃ M : Lp E 2 μ →L[ℝ] Lp E 2 μ,
      ∀ x, (fun p => M x p) =ᵐ[μ] fun p => a p • x p := by
  letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let hLp : MemLp a ∞ μ := memLp_top_of_bound ha C hC
  let smul : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let M : Lp E 2 μ →L[ℝ] Lp E 2 μ := smul.holderL μ ∞ 2 2 (hLp.toLp a)
  refine ⟨M,?_⟩
  intro x
  filter_upwards [smul.coeFn_holder (r := 2) (hLp.toLp a) x,hLp.coeFn_toLp] with p hp ha
  change smul.holder 2 (hLp.toLp a) x p = _
  rw [hp,ha]
  rfl

/-- The continuous halfline profile agrees with every actual literal
profile for the same AE coefficient class. No representative is evaluated
at a single time. -/
theorem same_halfline_coefficient_class_has_the_given_full_profile
    {B E : Type} [MeasurableSpace B] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {μ : Measure B} [SFinite μ] [IsSeparable μ]
    (f : Lp E 2 (μ.prod halfTimeMeasure)) (F : B × HalfTime → E)
    (hf : (fun p => f p) =ᵐ[μ.prod halfTimeMeasure] F)
    (U : Task0606TimeConvolution.TimeL2 (Lp E 2 μ))
    (hU : U =ᵐ[volume] boundaryProfile μ (literalZeroExtension F)) :
    fullCylinderLinearProfile f = U := by
  have hF : MemLp F 2 (μ.prod halfTimeMeasure) := MemLp.ae_eq hf (Lp.memLp f)
  have hFullF : MemLp (literalZeroExtension F) 2 (μ.prod volume) :=
    (same_halfline_product_Lp_has_its_literal_zero_extension F 2).mpr hF
  have hProfile := literal_product_L2_has_its_same_boundary_profile hFullF
  have hZero : ∀ᵐ t : ℝ ∂volume, ∀ᵐ b ∂μ,
      literalZeroExtension (fun p => f p) (b,t) = literalZeroExtension F (b,t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := volume) (ν := μ)).quasiMeasurePreserving.ae
        (same_halfline_ae_read_has_the_same_literal_zero_extension hf))
  apply Lp.ext
  filter_upwards [fullCylinderLinearProfile_coefficients f,hZero,hU,hProfile.2.1]
    with t hRead hz hu hp
  rw [hu]
  apply Lp.ext
  filter_upwards [hRead,hz,hp] with b hr hzb hpb
  exact hr.trans (hzb.trans hpb.symm)

end Pro002V004.OriginalHalfLineContinuousGraphReads

end

/- Original namespace unit: OriginalEndTimeFirstJetNorm -/
noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointNativeDirections
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndRankOneFirstJet
open Pro002Resume.OriginalEndFirstDerivativeEnergy
open Pro002V004.OriginalEndFixedSpatialTimeGerms
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndFirstJetColorNorm
open OriginalASDRegularSourcePRO002RealizationFiniteJetBound
open OriginalASDRegularSourcePRO002HigherNativeVanishingJets
open Pro002V004.OriginalEndTimeFirstJetRow
open scoped Topology Manifold ContDiff Matrix BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace Pro002V004.OriginalEndTimeFirstJetNorm
universe u

/-- The four actual ordinary temporal coefficient derivatives are bounded
by four times the same native CFC first jet. No inverse output regularity,
extra end frame, or measurable-frame replacement is assumed. -/
theorem original_all_four_time_derivatives_use_the_same_native_first_jet_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) :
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
    ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
      ∀ (side : Bool) (z₀ : Circle) (tm : ↥Completion.PositiveTime), 1 < tm.val →
      ∀ y : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side),
        let q := actualEndSlice S.completion side tm y
        let c := actualEndRankOneCoefficients S.bundle side (ν : ℝ) z₀ a
        let read := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) a 1 q
        ‖mvfderiv Completion.ambientEndModel c (y,tm) (0,1)‖ ≤ 4 * ‖read‖ := by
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
  intro _P a ha side z₀ tm ht y q c read
  let JT := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1
  let J := JT q
  have hJ (w) : J w = CovariantSobolev.jetAt ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val a 1 q w :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a ha 1 q) w
  have hRead : read = CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) (p := 2) ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis J := by
    ext idx
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis q
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val a 1 q (fun j =>
          CovariantSobolev.metricFrame S.metricData.metric q (idx.1 j))) idx.2 =
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis q
        (J (fun j => CovariantSobolev.metricFrame S.metricData.metric q (idx.1 j))) idx.2
    rw [one_mul]
    exact congrArg (fun v : ASDAdjoint.Fiber S.bundle q =>
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis q v idx.2) (hJ _).symm
  let p := (y.val,tm)
  let hp := actual_boundary_cylinder_is_off_surface S.completion side (y,tm)
  let frame := actualEndMetricFrame S side p hp z₀
  have hFrame (i : Fin 4) : frame i =
      ASDGeometry.endVector S.completion side p hp
        (actualBoundaryCylinderDirection side (ν : ℝ) z₀ (y,tm) i) := by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hBound := (same_original_first_jet_colors_and_spatial_trace_use_the_native_norm
    S hGeom hν side p ht hp z₀ J).1
  let d := mvfderiv Completion.ambientEndModel c (y,tm) (0,1)
  have hd (i : Fin 4) : ‖d i‖ ≤ ‖read‖ := by
    have he := original_all_four_time_derivatives_are_the_same_native_first_jet
      S hGeom hν.ne' a ha side z₀ tm ht y i
    change d i = _ at he
    rw [he]
    have h := hBound 0 i
    dsimp only [frame] at hFrame
    rw [hFrame 0,hFrame i] at h
    have hTimeDirection : actualBoundaryCylinderDirection side (ν : ℝ) z₀ (y,tm) 0 = (0,1) := rfl
    rw [hTimeDirection] at h
    change ‖AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear S.bundle side q
        (J ![ASDGeometry.endVector S.completion side p hp (0,1),
          ASDGeometry.endVector S.completion side p hp
            (actualBoundaryCylinderDirection side (ν : ℝ) z₀ (y,tm) i)]))‖ ≤
      ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis J‖ at h
    have hValue := congrArg
      (fun v : ASDAdjoint.Fiber S.bundle q =>
        ‖AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear S.bundle side q v)‖)
      (hJ ![ASDGeometry.endVector S.completion side p hp (0,1),
        ASDGeometry.endVector S.completion side p hp
          (actualBoundaryCylinderDirection side (ν : ℝ) z₀ (y,tm) i)])
    have hReadNorm := congrArg norm hRead
    exact le_trans (le_of_eq hValue.symm)
      (le_trans h (le_of_eq hReadNorm.symm))
  calc
    ‖d‖ ≤ ∑ i : Fin 4, ‖d i‖ := same_finite_native_tuple_norm_le_sum d
    _ ≤ ∑ _i : Fin 4, ‖read‖ := Finset.sum_le_sum fun i _ => hd i
    _ = 4 * ‖read‖ := by simp

end Pro002V004.OriginalEndTimeFirstJetNorm

end -- noncomputable section for OriginalEndTimeFirstJetNorm


/- Original namespace unit: OriginalEndCoreTimeDerivativeL2 -/
noncomputable section
open Set Function Bundle Filter MeasureTheory Manifold
open scoped Manifold BigOperators Matrix ENNReal Topology ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002V004.OriginalEndTimeFirstJetNorm
open Pro002V004.OriginalEndJointCoefficientDerivatives
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndCoreTimeDerivativeL2
universe u

/-- Every original admitted rank-one core supplies its actual time
coefficient derivative in product L2, using the same native first jet and
original end measure. The derivative's measurability is proved from native
smoothness, and the original norm estimate supplies its integrability. -/
theorem same_original_InputCore_supplies_its_actual_time_coefficient_L2
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) :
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
    letI : MeasurableSpace P := borel P
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let μCyl := fun e : Bool =>
      (SphereIntegration.patchedConeMeasure (ASDGeometry.endKnot (K := K) e) (ν : ℝ)).prod
        (Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ))
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (e : Bool) (z₀ : Circle)
      (a : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1),
      let Kb := ASDGeometry.endKnot (K := K) e
      let μ : Measure (E e) := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
      let τ : Measure Time := Measure.comap (fun t : Time => (t : ℝ)) (volume : Measure ℝ)
      let d := fun p : E e × Time =>
        actualEndRankOneDirectionalDerivative S.bundle e (ν : ℝ) z₀ a.val.val 0
          (p.1,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)
      let jet := CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
        S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 1
      MemLp d 2 (μ.prod τ) ∧
        eLpNorm d 2 (μ.prod τ) ≤ 4 * eLpNorm jet 2 (S.measure.restrict (endRegion e)) ∧
        MemLp (Pro002Resume.ProductL2Profile.boundaryProfile μ d) 2 τ := by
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time E μCyl endMap endRegion readTime hOpen hMembership hTimeRead
  have hDominated :=
    (OriginalASDRegularSourcePRO002NativeEndCoreDominatedL2.same_original_InputCore_jets_control_their_actual_measured_end_reads
      (F := KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm)
        S hGeom endRegion readTime hOpen hMembership hTimeRead).choose_spec.2.2
  intro e z₀ a Kb μ τ d jet
  let pos : Time → ↥Completion.PositiveTime := fun t =>
    ⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩
  have hJoint := original_rank_one_directional_coefficients_are_jointly_smooth
    S.bundle S.adjoint e hν.ne' z₀ a.val.val a.val.property.1 0
  have hInclude : Continuous (fun p : E e × Time => (p.1,pos p.2)) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hdMeas : Measurable d := hJoint.continuous.measurable.comp hInclude.measurable
  have hPointBound (p : E e × Time) :
      ‖d p‖ ≤ 4 * ‖jet (actualEndMap S.completion e (p.1,pos p.2))‖ := by
    have h := original_all_four_time_derivatives_use_the_same_native_first_jet_norm
      S hGeom hν a.val.val a.val.property.1 e z₀ (pos p.2) p.2.property p.1
    exact h
  have hL2 := hDominated e 1 a (1 : Fin 2) 4 d
    hdMeas.aestronglyMeasurable hPointBound
  have hd : MemLp d 2 (μ.prod τ) := hL2.1
  have hTimeEmbedding : MeasurableEmbedding (fun t : Time => (t : ℝ)) :=
    MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet
  letI : SigmaFinite τ := by
    apply SigmaFinite.of_map τ hTimeEmbedding.measurable.aemeasurable
    have hmap : Measure.map (fun t : Time => (t : ℝ)) τ =
        (volume : Measure ℝ).restrict (Set.Ioi 1) := by
      dsimp [τ]
      rw [hTimeEmbedding.map_comap,Subtype.range_coe]
    rw [hmap]
    infer_instance
  letI : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
  have hProfile :=
    Pro002Resume.ProductL2Profile.literal_product_L2_has_its_same_boundary_profile hd
  refine ⟨hd,?_,hProfile.1⟩
  simpa only [jet,μ,τ,Kb,Fin.val_one,ENNReal.ofReal_ofNat] using hL2.2

end Pro002V004.OriginalEndCoreTimeDerivativeL2

end -- noncomputable section for OriginalEndCoreTimeDerivativeL2


/- Original namespace unit: OriginalEndCoreWeakTimeGraph -/
noncomputable section
open Set Function Bundle Filter MeasureTheory Manifold
open scoped Manifold BigOperators Matrix ENNReal Topology ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointRankOneCoefficients
open Pro002Resume.OriginalEndSmoothExtendedSlice
open Pro002V004.OriginalEndTimeFirstJetRow
open Pro002V004.OriginalEndCoreTimeDerivativeL2
open Pro002V004.OriginalHalfLineCutoffWeakTime
open Pro002V004.OriginalEndJointCoefficientDerivatives
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndCoreWeakTimeGraph
universe u

run_cmd Lean.logInfo "CORE_WEAK_DECL_BEGIN"

set_option trace.Elab.definition.header true in
set_option trace.Elab.definition.value true in
set_option trace.Elab.definition.body true in
set_option trace.Meta.letToHave true in
/-- The literal end read of every original admitted core, with a genuine
end cutoff, belongs to the original full-cylinder weak time graph. The two
coefficient functions and the boundary Hilbert space are exactly the original
ones; only the mandated zero extension across the unused halfline is taken. -/
theorem same_original_InputCore_cutoff_supplies_its_actual_full_time_graph
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) :
    let P := ASDGeometry.Complement S.completion
    let Time := ↥(Set.Ioi (1 : ℝ))
    let E := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    let endMap := fun e : Bool => ASDGeometry.openEndMap (K := K) (d := disk) e
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (e : Bool) (z₀ : Circle)
      (a : ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint 1)
      (χ : ℝ → ℝ), ContDiff ℝ 1 χ →
      (∀ t : ℝ, t ≤ 2 → χ t = 0) →
      ∀ (C D : ℝ), (∀ t : ℝ, ‖χ t‖ ≤ C) → (∀ t : ℝ, ‖deriv χ t‖ ≤ D) →
      let Kb := ASDGeometry.endKnot (K := K) e
      let μ : Measure (E e) := SphereIntegration.patchedConeMeasure Kb (ν : ℝ)
      let pos := fun t : Time =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ :
          ↥Completion.PositiveTime)
      let c := fun p : E e × Time =>
        Pro002Resume.OriginalEndJointRankOneCoefficients.actualEndRankOneCoefficients
          S.bundle e (ν : ℝ) z₀ a.val.val (p.1,pos p.2)
      let d := fun p : E e × Time =>
        actualEndRankOneDirectionalDerivative S.bundle e (ν : ℝ) z₀ a.val.val 0
          (p.1,pos p.2)
      let F := fun p : E e × Time => χ p.2.val • c p
      let DF := fun p : E e × Time => deriv χ p.2.val • c p + χ p.2.val • d p
      ∃ (U DU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
        (U =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension F)) ∧
        (DU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension DF)) ∧
        KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) U DU := by
  run_tac Lean.logInfo "CORE_WEAK_BODY_ENTERED"
  classical
  intro P Time E endMap endRegion readTime hOpen hMembership hTimeRead
  run_tac Lean.logInfo "CORE_WEAK_OUTER_INTRO_DONE"
  have hProfileFamily :=
    (OriginalASDRegularSourcePRO002NativeEndActualCoreProfile.same_original_InputCore_has_its_literal_end_L2_and_boundary_Hilbert_profile
      S hGeom hν endRegion readTime hOpen hMembership hTimeRead).choose_spec.2.2
  run_tac Lean.logInfo "CORE_WEAK_PROFILE_FAMILY_DONE"
  have hTimeFamily := same_original_InputCore_supplies_its_actual_time_coefficient_L2
    S hGeom hν endRegion readTime hOpen hMembership hTimeRead
  run_tac Lean.logInfo "CORE_WEAK_TIME_FAMILY_DONE"
  intro e z₀ a χ hχ hχzero C D hχbound hχdbound Kb μ pos c d F DF
  let instCoreFiniteMeasure : IsFiniteMeasure μ := SphereIntegration.patchedConeMeasure_isFinite Kb hν
  let instCoreSFinite : SFinite μ := inferInstance
  let instCoreSeparable : IsSeparable μ := inferInstance
  run_tac Lean.logInfo "CORE_WEAK_INNER_INTRO_AND_INSTANCES_DONE"
  have hc : MemLp c 2 (μ.prod halfTimeMeasure) := (hProfileFamily e z₀ a).1
  have hd : MemLp d 2 (μ.prod halfTimeMeasure) := (hTimeFamily e z₀ a).1
  run_tac Lean.logInfo "CORE_WEAK_NATIVE_MEMLP_DONE"
  have hDeriv : ∀ᵐ b ∂μ, ∀ t : HalfTime,
      HasDerivAt (fun r => c (b,halfTimeCurve t r)) (d (b,t)) t.val := by
    exact Eventually.of_forall fun b t =>
      original_joint_rank_one_coefficients_have_their_literal_halfline_time_derivative
        S.bundle S.adjoint e hν.ne' z₀ a.val.val a.val.property.1 b t
  run_tac Lean.logInfo "CORE_WEAK_LITERAL_DERIVATIVE_DONE"
  have hFullGraph :
      ∃ (U DU : KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ)),
        (U =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension F)) ∧
        (DU =ᵐ[(volume : Measure ℝ)] Pro002Resume.ProductL2Profile.boundaryProfile μ (literalZeroExtension DF)) ∧
        KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
          (Lp KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm 2 μ) U DU :=
    same_cutoff_halfline_coefficients_have_their_actual_full_time_graph
      (B := E e) (E := KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm.RealForm)
      (μ := μ) (f := c) (df := d) hc hd hDeriv χ hχ hχzero C D hχbound hχdbound
  run_tac Lean.logInfo "CORE_WEAK_GENERIC_GRAPH_DONE"
  run_tac do
    Lean.Elab.Tactic.withMainContext do
      let lctx ← Lean.getLCtx
      let dangling (value : Lean.Expr) : Lean.MetaM (Array Lean.Name) := do
        let value ← Lean.instantiateMVars value
        let mut missing : Array Lean.Name := #[]
        for id in (Lean.collectFVars {} value).fvarIds do
          if (lctx.find? id).isNone then
            missing := missing.push id.name
        return missing
      Lean.logInfo "CORE_WEAK_LCTX_MAP_BEGIN"
      let mut danglingCount := 0
      for decl in lctx do
        Lean.logInfo m!"CORE_WEAK_LCTX_FVAR {decl.fvarId.name} USER {decl.userName}"
        let missingType ← dangling decl.type
        unless missingType.isEmpty do
          danglingCount := danglingCount + missingType.size
          Lean.logInfo m!"CORE_WEAK_LCTX_DANGLING_TYPE {decl.userName} {missingType}"
        if let some value := decl.value? (allowNondep := true) then
          let missingValue ← dangling value
          unless missingValue.isEmpty do
            danglingCount := danglingCount + missingValue.size
            Lean.logInfo m!"CORE_WEAK_LCTX_DANGLING_VALUE {decl.userName} {missingValue}"
      let goal ← Lean.Elab.Tactic.getMainGoal
      let target ← goal.getType
      let missingTarget ← dangling target
      Lean.logInfo m!"CORE_WEAK_LCTX_DANGLING_TARGET {missingTarget}"
      Lean.logInfo m!"CORE_WEAK_LCTX_DANGLING_TOTAL {danglingCount + missingTarget.size}"
      Lean.logInfo "CORE_WEAK_LCTX_MAP_END"
      Lean.logInfo "CORE_WEAK_MISSING_PATHS_BEGIN"
      let target ← Lean.instantiateMVars target
      let hasMissing (term : Lean.Expr) : Bool :=
        (term.findExt? fun subterm =>
          if !subterm.hasFVar then .done else
          match subterm with
          | .fvar id => if (lctx.find? id).isNone then .found else .done
          | _ => .visit).isSome
      let mut pending : Array (String × Lean.Expr) := #[("TARGET", target)]
      let mut examined : Nat := 0
      let mut reported : Nat := 0
      while !pending.isEmpty && examined < 200000 && reported < 40 do
        let some (path, term) := pending.back? | break
        pending := pending.pop
        examined := examined + 1
        if hasMissing term then
          match term with
          | .fvar id =>
              reported := reported + 1
              Lean.logInfo m!"CORE_WEAK_MISSING_PATH {id.name} {path}"
          | .app _ _ =>
              let head := term.getAppFn
              let headLabel := match head with
                | .const name _ => toString name
                | .fvar id => "fvar:" ++ toString id.name
                | _ => "nonconstant"
              pending := pending.push (path ++ "/APP[" ++ headLabel ++ "].fn", head)
              let args := term.getAppArgs
              for i in [:args.size] do
                pending := pending.push
                  (path ++ "/APP[" ++ headLabel ++ "].arg[" ++ toString i ++ "]", args[i]!)
          | .forallE name domain body _ =>
              pending := pending.push (path ++ "/FORALL[" ++ toString name ++ "].type", domain)
              pending := pending.push (path ++ "/FORALL[" ++ toString name ++ "].body", body)
          | .lam name domain body _ =>
              pending := pending.push (path ++ "/LAMBDA[" ++ toString name ++ "].type", domain)
              pending := pending.push (path ++ "/LAMBDA[" ++ toString name ++ "].body", body)
          | .letE name type value body _ =>
              pending := pending.push (path ++ "/LET[" ++ toString name ++ "].type", type)
              pending := pending.push (path ++ "/LET[" ++ toString name ++ "].value", value)
              pending := pending.push (path ++ "/LET[" ++ toString name ++ "].body", body)
          | .mdata _ body =>
              pending := pending.push (path ++ "/MDATA", body)
          | .proj name index body =>
              pending := pending.push
                (path ++ "/PROJ[" ++ toString name ++ "," ++ toString index ++ "]", body)
          | _ => pure ()
      Lean.logInfo m!"CORE_WEAK_MISSING_PATHS_EXAMINED {examined}"
      Lean.logInfo m!"CORE_WEAK_MISSING_PATHS_REPORTED {reported}"
      Lean.logInfo m!"CORE_WEAK_MISSING_PATHS_PENDING {pending.size}"
      Lean.logInfo "CORE_WEAK_MISSING_PATHS_END"
  exact hFullGraph

run_cmd Lean.logInfo "CORE_WEAK_DECL_COMMAND_FINISHED"

/- Read-only diagnostics after the CoreWeak declaration. This creates no theorem,
changes no linter option, and is not a substitute for a successful full build. -/
open Lean Elab Command in
run_cmd do
  let target :=
    `Pro002V004.OriginalEndCoreWeakTimeGraph.same_original_InputCore_cutoff_supplies_its_actual_full_time_graph
  let env ← getEnv
  logInfo m!"CORE_WEAK_ENV_SKIP_KERNEL_TC {debug.skipKernelTC.get (← getOptions)}"
  logInfo m!"CORE_WEAK_ENV_ELAB_PRESENT {(env.find? target).isSome}"
  match env.checked.get.find? target with
  | some (.thmInfo info) =>
      logInfo "CORE_WEAK_ENV_CHECKED_THEOREM_PRESENT"
      logInfo m!"CORE_WEAK_ENV_TYPE_HAS_FVAR {info.type.hasFVar}"
      logInfo m!"CORE_WEAK_ENV_TYPE_HAS_MVAR {info.type.hasMVar}"
      logInfo m!"CORE_WEAK_ENV_TYPE_HAS_SORRY {info.type.hasSorry}"
      logInfo m!"CORE_WEAK_ENV_VALUE_HAS_FVAR {info.value.hasFVar}"
      logInfo m!"CORE_WEAK_ENV_VALUE_HAS_MVAR {info.value.hasMVar}"
      logInfo m!"CORE_WEAK_ENV_VALUE_HAS_SORRY {info.value.hasSorry}"
      logInfo m!"CORE_WEAK_ENV_REACHABLE_AXIOMS {← collectAxioms target}"
  | some _ =>
      logInfo "CORE_WEAK_ENV_CHECKED_PRESENT_BUT_NOT_THEOREM"
  | none =>
      logInfo "CORE_WEAK_ENV_CHECKED_ABSENT"

end Pro002V004.OriginalEndCoreWeakTimeGraph

end -- noncomputable section for OriginalEndCoreWeakTimeGraph
end -- isolated proof unit
end FrozenProofUnit1

/- Exact preserved component: Pro002V004.OriginalAllRankEndShiftAndNativeMatching -/
section FrozenProofUnit2
/- Exact preserved proof unit: OriginalASDMeasuredPRO002AllRankActualEndShift -/
section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/- The original theorem already has a proof for arbitrary tensor rank p
and order k. Its explicit disjunction restricting p/k is unused both in
the result type and in the entire proof expression (including all internal
types). We retain every other binder and every original term literally.

The following declaration construction is deliberately limited to that
one binder. It fails if the parent changes shape, if the binder is used,
if a universe is changed, or if the ordinary kernel rejects the resulting
proof. It does not install an axiom or bypass kernel type checking.

The complete types before and after the change and the precise unused
binder check are emitted into the immutable first-validation log. The
original parent source and serialized objects are not modified.
-/
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "The all-rank end-shift declaration requires kernel checking"
  let parent :=
    `KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover.the_actual_end_shift_reads_the_same_higher_forcing_and_connection_in_the_fixed_axis_chart
  let destination :=
    `KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankActualEndShift.same_actual_end_shift_reads_every_original_native_rank_and_order
  let info ← getConstInfo parent
  let .thmInfo original := info
    | throwError "The preserved parent must supply its original theorem proof"
  let rec removeUnusedBinder (depth : Nat) (e : Expr) : Except String Expr := do
    match depth,e with
    | 0,.forallE _ domain body _ | 0,.lam _ domain body _ =>
      unless domain.getAppFn.isConstOf ``Or do
        throw "The unique removed binder is not the original rank/order disjunction"
      if body.hasLooseBVar 0 then
        throw "The original rank/order binder is used; removal is not allowed"
      return body.lowerLooseBVars 1 1
    | n+1,.forallE name domain body bi =>
      return .forallE name domain (← removeUnusedBinder n body) bi
    | n+1,.lam name domain body bi =>
      return .lam name domain (← removeUnusedBinder n body) bi
    | n+1,.letE name type value body nondep =>
      return .letE name type value (← removeUnusedBinder n body) nondep
    | _,_ => throw "The preserved parent binder layout changed"
  let type ← match removeUnusedBinder 61 original.type with
    | .ok t => pure t
    | .error e => throwError "Original type: {e}"
  let value ← match removeUnusedBinder 61 original.value with
    | .ok v => pure v
    | .error e => throwError "Original proof: {e}"
  if type.hasLooseBVars || value.hasLooseBVars then
    throwError "Removing the unused binder left a free bound variable"
  logInfo m!"V004_ALL_RANK_SHIFT_PARENT {parent}"
  logInfo m!"V004_ALL_RANK_SHIFT_UNIVERSES {original.levelParams}"
  logInfo "V004_ALL_RANK_SHIFT_REMOVED_BINDER index=61, type_head=Or, type_used=false, proof_used=false"
  withOptions (fun o => ((o.setBool `pp.universes true).set `pp.maxDepth (10000 : Nat)).set `pp.maxSteps (2000000 : Nat)) do
    logInfo m!"V004_ALL_RANK_SHIFT_BEFORE_TYPE_BEGIN\n{← ppExpr original.type}\nV004_ALL_RANK_SHIFT_BEFORE_TYPE_END"
    logInfo m!"V004_ALL_RANK_SHIFT_AFTER_TYPE_BEGIN\n{← ppExpr type}\nV004_ALL_RANK_SHIFT_AFTER_TYPE_END"
  addDecl <| .thmDecl {
    name := destination
    levelParams := original.levelParams
    type := type
    value := value }
  let .thmInfo checked ← getConstInfo destination
    | throwError "The new result was not installed as a theorem"
  unless checked.type == type && checked.value == value &&
      checked.levelParams == original.levelParams do
    throwError "The kernel declaration changed the checked expected expression"
  logInfo "V004_ALL_RANK_SHIFT_KERNEL_DECLARATION_ADDED_WITH_IDENTICAL_EXPECTED_TYPE_AND_PROOF"

set_option pp.universes true in
#check KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankActualEndShift.same_actual_end_shift_reads_every_original_native_rank_and_order

#print axioms KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankActualEndShift.same_actual_end_shift_reads_every_original_native_rank_and_order
end -- isolated proof unit

/- Exact preserved proof unit: OriginalASDMeasuredPRO002AllRankNativeLocalMatching -/
section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/- The scalar-fixed parent proofs of local native matching are parametric
in the original tensor degree. This file forms explicit candidates for
arbitrary degree, preserving the original chart, original metric measure,
original finite native completion and original local Green operator.

Only the argument named `p` or `degree`, with domain literally Nat, of the
finite list of tensor/native/Green declarations below may be changed, and
only when that argument is literally the original degree zero. Jet-order
indices, zero functions, scalar zeros and every other term are unchanged.
The two previously generalized local helpers are replaced by their checked
new declarations applied to that same degree. There is no blanket zero
substitution and no reduction of the original final V004 contract.

Every new type and proof is installed through ordinary `addDecl` with
kernel checking explicitly enabled. The complete resulting types and the
actual per-constant replacement counts are recorded. The fixed parent
object is never changed. If an original rank-specific step remains, the
ordinary kernel must reject this candidate; such rejection is not worked
around by an axiom or a trust override.
-/

open private same_restricted_native_slot_norm zero_jet_on_the_same_smaller_chart from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeLocalMatching
open Lean Elab Command Meta

private def tensorDegreeConstants : Array Name := #[
    ``KnotHolonomy.FullContracts20261013.ASDAdjoint.OrbifoldSmoothTensor,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.JetSpace,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.OrbifoldCore,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.Sobolev,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.SobolevJetSet,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.coefficientDimension,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.corePseudoMetric,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.jetMap,
    ``KnotHolonomy.FullContracts20261013.ASDDomains.ofCore,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.JetIndex,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.JetL2._proof_1,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.JetValue,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothFiniteNormCore,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.SmoothTensor,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.Tensor,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.christoffel._proof_1,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.jetAt,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.tensorRank,
    ``KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet,
    ``KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets.smoothJetTensor,
    ``KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets.smoothJetTensor_full_value,
    ``KnotHolonomy.ProofExecution20261113.AdjointLocalCompletionGreen.sobolevLocalLp_green,
    ``KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion.coreLocalLp,
    ``KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion.coreLocal_memLp,
    ``KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion.sobolevLocalLp,
    ``KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion.sobolevLocalLp_lipschitz,
    ``KnotHolonomy.ProofExecution20261113.AdjointLocalCoreCompletion.sobolevLocalLp_ofCore,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen.chartAdjoint,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartGreen.chartAdjoint_smooth_compact_support,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.chartDomain,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.chartDomain._proof_1,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.chartDomain._proof_2,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.localReadout,
    ``KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout.localReadout_norm_oldCFC,
    ``KnotHolonomy.ProofExecution20261113.CFCMetricReadout.originalTensorReadout,
    ``KnotHolonomy.ProofExecution20261113.LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout]

private partial def namedDegreeArguments (type : Expr) (index : Nat := 0) : Array Nat :=
  match type with
  | .forallE name domain body _ =>
      (if (name == `p || name == `degree) && domain.isConstOf ``Nat then #[index] else #[]) ++
        namedDegreeArguments body (index+1)
  | .letE _ _ value body _ => namedDegreeArguments (body.instantiate1 value) index
  | .mdata _ body => namedDegreeArguments body index
  | _ => #[]

private def originalLiteralNatZero (e : Expr) : Bool :=
  match e with
  | .lit (.natVal 0) => true
  | _ => false

private def originalDegreeZero (e : Expr) : Bool :=
  e.isConstOf ``Nat.zero || originalLiteralNatZero e ||
    (e.getAppFn.isConstOf ``OfNat.ofNat && e.getAppArgs.size == 3 &&
      (e.getAppArgs[0]!).isConstOf ``Nat && originalLiteralNatZero (e.getAppArgs[1]!))

private structure TransformState where
  cache : Std.HashMap Expr Expr := {}
  hits : Std.HashMap Name Nat := {}
  aliases : Std.HashMap Name Nat := {}

private partial def transformDegree
    (degree : Expr) (positions : Std.HashMap Name (Array Nat))
    (renames : Std.HashMap Name Name) (e : Expr) : StateM TransformState Expr := do
  if let some result := (← get).cache[e]? then return result
  let result ← match e with
    | .const name levels =>
        if let some destination := renames[name]? then
          modify fun s => { s with aliases := s.aliases.insert name ((s.aliases[name]?.getD 0)+1) }
          pure (.app (.const destination levels) degree)
        else pure e
    | .app fn arg =>
        let fn' ← transformDegree degree positions renames fn
        let arg' ← transformDegree degree positions renames arg
        let out := Expr.app fn' arg'
        match out.getAppFn with
        | .const name _ =>
            let args := out.getAppArgs
            if let some indexes := positions[name]? then
              if indexes.contains (args.size-1) && originalDegreeZero arg' then
                modify fun s => { s with hits := s.hits.insert name ((s.hits[name]?.getD 0)+1) }
                pure (Expr.app fn' degree)
              else pure out
            else pure out
        | _ => pure out
    | .lam name domain body bi =>
        pure (.lam name (← transformDegree degree positions renames domain)
          (← transformDegree degree positions renames body) bi)
    | .forallE name domain body bi =>
        pure (.forallE name (← transformDegree degree positions renames domain)
          (← transformDegree degree positions renames body) bi)
    | .letE name type value body nondep =>
        pure (.letE name (← transformDegree degree positions renames type)
          (← transformDegree degree positions renames value)
          (← transformDegree degree positions renames body) nondep)
    | .mdata data body => pure (.mdata data (← transformDegree degree positions renames body))
    | .proj typeName index body => pure (.proj typeName index (← transformDegree degree positions renames body))
    | _ => pure e
  modify fun s => { s with cache := s.cache.insert e result }
  return result

run_cmd liftTermElabM do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "The all-rank local matching declaration requires ordinary kernel checking"
  let mut positions : Std.HashMap Name (Array Nat) := {}
  for name in tensorDegreeConstants do
    let info ← getConstInfo name
    let slots := namedDegreeArguments info.type
    unless slots.isEmpty do
      positions := positions.insert name slots
      logInfo m!"V004_TENSOR_DEGREE_ARGUMENTS {name} {slots}"
  let parents := #[
    (``same_restricted_native_slot_norm,
      `KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeLocalMatching.same_original_all_rank_restricted_native_slot_norm),
    (``zero_jet_on_the_same_smaller_chart,
      `KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeLocalMatching.same_original_all_rank_native_zero_read_determines_every_local_slot),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree,
      `KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeLocalMatching.same_original_all_rank_native_jets_agree_where_zero_reads_agree)]
  let mut renames : Std.HashMap Name Name := {}
  for (parent,destination) in parents do
    let .thmInfo original ← getConstInfo parent
      | throwError "The selected preserved parent must be an original theorem"
    let (type,value,stats) ← withLocalDeclD `degree (mkConst ``Nat) fun degree => do
      let (type,first) := (transformDegree degree positions renames original.type).run {}
      let (value,stats) := (transformDegree degree positions renames original.value).run first
      let closedType ← mkForallFVars #[degree] type
      let closedValue ← mkLambdaFVars #[degree] value
      return (closedType,closedValue,stats)
    if type.hasLooseBVars || value.hasLooseBVars || type.hasFVar || value.hasFVar ||
        type.hasMVar || value.hasMVar then
      throwError "The candidate retained a free variable or metavariable"
    if stats.hits.isEmpty then
      throwError "The parent did not use any named original tensor-degree argument"
    logInfo m!"V004_ALL_RANK_LOCAL_MATCHING_PARENT {parent}"
    logInfo m!"V004_ALL_RANK_LOCAL_MATCHING_UNIVERSES {original.levelParams}"
    for (name,count) in stats.hits.toList do
      logInfo m!"V004_ALL_RANK_LOCAL_MATCHING_REPLACEMENTS {name} {count}"
    for (name,count) in stats.aliases.toList do
      logInfo m!"V004_ALL_RANK_LOCAL_MATCHING_CHECKED_HELPER_USES {name} {count}"
    withOptions (fun o => ((o.setBool `pp.universes true).set `pp.maxDepth (10000 : Nat)).set `pp.maxSteps (2000000 : Nat)) do
      logInfo m!"V004_ALL_RANK_LOCAL_MATCHING_TYPE_BEGIN\n{← ppExpr type}\nV004_ALL_RANK_LOCAL_MATCHING_TYPE_END"
    addDecl <| .thmDecl {
      name := destination
      levelParams := original.levelParams
      type := type
      value := value }
    let .thmInfo checked ← getConstInfo destination
      | throwError "The result was not installed as a theorem"
    unless checked.type == type && checked.value == value &&
        checked.levelParams == original.levelParams do
      throwError "The checked theorem differs from the exact expected candidate"
    renames := renames.insert parent destination
    logInfo m!"V004_ALL_RANK_LOCAL_MATCHING_KERNEL_CHECKED {destination}"

#print axioms same_original_all_rank_restricted_native_slot_norm
#print axioms same_original_all_rank_native_zero_read_determines_every_local_slot
#print axioms same_original_all_rank_native_jets_agree_where_zero_reads_agree

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativeLocalMatching
end -- isolated proof unit
end FrozenProofUnit2

/- Exact preserved component: Pro002V004.OriginalGlobalAlgebraicAndNativeStepAssembly -/
section FrozenProofUnit3
section IntegrationUnit1
noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LowAlgebraicAssembly

universe u v
open OriginalASDSelectedSourceUsesItsActualFrames
open EndpointIndexContracts

def PhysicalLowAfterWeight {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (A : S.Solution)
    (hGeom : S.GeometryConditions) (isR : Bool → Prop) : Prop :=
  letI : ∀ e : Bool, Decidable (isR e) := fun _ => Classical.propDecidable _;
  ∀ (hν : 0 < (ν : ℝ)) (zEnd : Bool → Circle) (ηEnd : Bool → ℝ),
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S.boundary e).val (S.boundary e).property.1 (S.boundary e).property.2;
  let σEnd := ASDGeometry.endTimeSign;
  let shiftEnd := fun e : Bool => if isR e then -(σEnd e) * S.delta e else 0;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (isR e ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0) ∧
    (isR e → S.delta e < ηEnd e / 2)) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let g := S.metricData.metric;
  let E := S.bundle;
  let D := S.nativeAdjoint;
  let J := S.adjoint;
  let φ := S.weight;
  let m := S.order;
  let XT := fun k : ℕ => ASDLinearization.SourceSpace μ k;
  let YT := fun k : ℕ => ASDLinearization.TargetSpace μ k;
  let lowX (x : XT m) : XT 1 :=
    WithLp.toLp 2 (fun j : Fin (1 + 1) =>
      x (Fin.castLE (by
        have h := hGeom.order_admissible
        change 1 + 1 ≤ S.order + 1
        omega : 1 + 1 ≤ m + 1) j));
  let lowY (y : YT m) : YT 1 :=
    WithLp.toLp 2
      (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)),
       WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
        (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (m - 1))) j)));
  ∀ (a : ASDAdjoint.CovariantTensor E 1),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 (m-1) (fun _ => 1) A.val a →
  ∀ (aHigher : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 m),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
      1 m φ aHigher a →
  ∀ (X Xm Ym : Type v)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Xm] [InnerProductSpace ℝ Xm] [CompleteSpace Xm]
    [NormedAddCommGroup Ym] [InnerProductSpace ℝ Ym] [CompleteSpace Ym],
  let F := EuclideanSpace ℝ (Fin 12);
  let N := EuclideanSpace ℝ (Fin 12);
  let H := Lp F 2 μ;
  let Y := Lp N 2 μ;
  let J0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let J2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0;
  ∀ (D0 : Measure ℝ) (Kbody Kinput : Set P) (move : ℕ → ℝ → P → P)
    (b : ℕ → ℝ → P → F →L[ℝ] N) (Zlin : H →L[ℝ] Y)
    (Hzm HΩm : XT m →L[ℝ] YT m),
    MeasurableSet Kbody → MeasurableSet Kinput →
    IsCompact (closure ((fun p : P => p.val) '' Kbody)) →
    IsCompact (closure ((fun p : P => p.val) '' Kinput)) → IsFiniteMeasure D0 →
    ∀ (wmin wmax : ℝ) (moveBound matrixBound : ℕ → ℝ),
    0 < wmin → 0 < wmax →
    (∀ p ∈ Kbody, wmin ≤ φ p) → (∀ p ∈ Kinput, φ p ≤ wmax) →
    (∀ j, 0 ≤ moveBound j ∧ 0 ≤ matrixBound j) →
    Summable (fun j : ℕ => moveBound j * matrixBound j) →
    (∀ j, Measurable (fun y : ℝ × P => move j y.1 y.2)) →
    (∀ j, AEStronglyMeasurable (fun y : ℝ × P => b j y.1 y.2) (D0.prod μ)) →
    (∀ j t, Measure.map (move j t) (μ.restrict Kbody) ≤
      ENNReal.ofReal ((moveBound j)^2) • μ.restrict Kinput) →
    (∀ j t p, p ∈ Kbody → move j t p ∈ Kinput ∧ ‖b j t p‖ ≤ matrixBound j) →
    ∀ (signedR : P → ℝ) (tailNorm : ℝ → ℝ), Measurable signedR →
    Tendsto tailNorm atTop (𝓝 0) →
    (∀ R : ℝ, 0 < R → ∀ u : H,
      (∀ᵐ p ∂μ, |signedR p| ≤ R → u p = 0) →
      ‖Zlin u‖ ≤ tailNorm R * ‖u‖) →
    (∀ p, 0 < φ p) →
  ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (endRegion e)) →
    (∀ e, ∀ p ∈ endRegion e, signedR p = ASDGeometry.endTimeSign e * r e p) → Disjoint (endRegion false) (endRegion true) →
    (∀ e p, p ∈ endRegion e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = p) →
    (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
  ∀ (SX₁ : Submodule ℝ (XT 1)) (TY₁ : Submodule ℝ (YT 1))
    (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m))
    (IX : X ≃L[ℝ] SX₁) (IY : Y ≃L[ℝ] TY₁)
    (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm)
    (value : X →L[ℝ] H)
    (sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
    (targetFrame : P → N →ₗᵢ[ℝ] WithLp 2 (J0 × J2)),
    (SX₁ : Set (XT 1)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D 1 →
    (TY₁ : Set (YT 1)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D 1 →
    (SXm : Set (XT m)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D m →
    (TYm : Set (YT m)) = ASDLinearization.TargetSet E J S.atlas g μ S.reference D m →
    Function.Injective value →
    (∀ x : X, (fun p : P => value x p) =ᵐ[μ] fun p =>
      (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT 1) 0 p) (sourceIndex.symm j)) : F)) →
    (∀ f : Y, (fun p : P =>
      (WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 p,
        (WithLp.ofLp (IY f : YT 1)).2 0 p) : WithLp 2 (J0 × J2))) =ᵐ[μ]
        fun p => targetFrame p (f p)) →
    let body (j : ℕ) (u : H) (p : P) : N := by
      classical
      exact if p ∈ Kbody then
        ∫ t : ℝ, if move j t p ∈ Kinput then
          (φ (move j t p) / φ p) • b j t p (u (move j t p)) else 0 ∂D0 else 0;
    let restrictX₁ (k : ℕ) (hk : 1 ≤ k) (z : XT k) : XT 1 :=
      WithLp.toLp 2 (fun j : Fin (1 + 1) =>
        z (Fin.castLE (Nat.succ_le_succ hk) j));
    let restrictY₁ (k : ℕ) (y : YT k) : YT 1 :=
      WithLp.toLp 2
        (WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).1 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (k - 1))) j)),
         WithLp.toLp 2 (fun j : Fin (1 - 1 + 1) =>
          (WithLp.ofLp y).2 (Fin.castLE (Nat.succ_le_succ (Nat.zero_le (k - 1))) j)));
    (∀ (k : ℕ) (hk : 1 ≤ k), k < m →
      ∃ SXk : Submodule ℝ (XT k),
        (SXk : Set (XT k)) = ASDLinearization.SourceSet E J S.atlas g μ S.reference D k ∧
        ∃ (Zk Ωk : SXk →L[ℝ] YT (k + 1)),
          (∀ z : SXk,
            Zk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1) ∧
            Ωk z ∈ ASDLinearization.TargetSet E J S.atlas g μ S.reference D (k + 1)) ∧
          (∀ (z : SXk) (u : X), restrictX₁ k hk (z : XT k) = (IX u : XT 1) →
            restrictY₁ (k + 1) (Zk z) = (IY (Zlin (value u)) : YT 1) ∧
            ∃ f : Y, restrictY₁ (k + 1) (Ωk z) = (IY f : YT 1) ∧
              (fun p : P => f p) =ᵐ[μ] fun p => ∑' j : ℕ, body j (value u) p)) →
    (∀ x : Xm, (Hzm + HΩm) (IXm x : XT m) ∈ TYm) →
    (∀ (x : Xm) (u : X), lowX (IXm x : XT m) = (IX u : XT 1) →
      lowY (Hzm (IXm x : XT m)) = (IY (Zlin (value u)) : YT 1) ∧
      ∃ f : Y, lowY (HΩm (IXm x : XT m)) = (IY f : YT 1) ∧
        (fun p : P => f p) =ᵐ[μ] fun p => ∑' j : ℕ, body j (value u) p) →
    ∃ (T : ℝ) (freeze : P → ℝ),
      0 ≤ T ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze ∧
      (∀ p, 0 ≤ freeze p ∧ freeze p ≤ 1) ∧
      (∀ p, p ∉ endRegion false ∪ endRegion true → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, r e p ≤ T → freeze p = 1) ∧
      (∀ e, ∀ p ∈ endRegion e, T+1 ≤ r e p → freeze p = 0) ∧
    let a₀ : ASDAdjoint.CovariantTensor E 1 := fun p => freeze p • a p;
    ∃ (P₀ Pa : X →L[ℝ] Y) (Pam : Xm →L[ℝ] Ym),
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX₁ TY₁
        (IY.toContinuousLinearMap.comp (P₀.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX₁ TY₁
        (IY.toContinuousLinearMap.comp (Pa.comp IX.symm.toContinuousLinearMap)) ∧
      ASDLinearization.Realizes E J S.atlas g μ S.reference D m φ a SXm TYm
        (IYm.toContinuousLinearMap.comp (Pam.comp IXm.symm.toContinuousLinearMap)) ∧
      ∃ (core : Set X) (corem : Set Xm),
        Dense core ∧ Dense corem ∧
        (∀ x : X, x ∈ core ↔ ∃ f : Y,
          ((IX x : XT 1), (IY f : YT 1)) ∈
            ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ a₀) ∧
        (∀ x : Xm, x ∈ corem ↔ ∃ f : Ym,
          ((IXm x : XT m), (IYm f : YT m)) ∈
            ASDLinearization.CoreGraph E J S.atlas g μ S.reference D m φ a) ∧
      ∃ (Dfreeze : X →L[ℝ] Y) (Omega : ℕ → X →L[ℝ] Y),
        Pa - P₀ = Dfreeze ∧
        (∀ (j : ℕ) (x : X), (fun p : P => Omega j x p) =ᵐ[μ] body j (value x)) ∧
        Summable (fun j : ℕ => ‖Omega j‖) ∧
      let C : X →L[ℝ] Y := Dfreeze + Zlin.comp value + ∑' j : ℕ, Omega j;
      let Q : X →L[ℝ] Y := Pa + Zlin.comp value + ∑' j : ℕ, Omega j;
      Q - P₀ = C ∧ IsCompactOperator (C : X → Y) ∧
      ∃ (Tmh : Xm →L[ℝ] Ym),
        (∀ x : Xm, (IYm (Tmh x) : YT m) =
          (Hzm + HΩm) (IXm x : XT m)) ∧
      let Qm := Pam + Tmh;
      ∃ (q : ℕ) (V : Fin q → Set P)
        (χ : (Fin q ⊕ Bool) → P → ℝ),
      let I := Fin q ⊕ Bool;
        (∀ j : Fin q, IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
        (∀ p : P, (∃ j : Fin q, p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
        (∀ i : I, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ i) ∧ ∀ p : P, 0 ≤ χ i p ∧ χ i p ≤ 1) ∧
        (∀ p : P, ∑ i : I, χ i p ^ 2 = 1) ∧
        (∀ j : Fin q, tsupport (χ (.inl j)) ⊆ V j) ∧
        (∀ e : Bool, tsupport (χ (.inr e)) ⊆ endRegion e) ∧
        (∀ e : Bool, ∀ p ∈ endRegion e, T+2 ≤ r e p →
          χ (.inr e) p = 1 ∧ ∀ i : I, i ≠ .inr e → χ i p = 0) ∧
      let chart : I → Set P := Sum.elim V endRegion;
      ∃ (νloc : ∀ i, Measure (↥(chart i))),
        (∀ i, νloc i = Measure.comap (fun p : ↥(chart i) => p.val) μ) ∧
        (∀ i, MeasurePreserving (fun p : ↥(chart i) => p.val) (νloc i) (μ.restrict (chart i))) ∧
      ∃ (XL YL : I → Type v)
        (gxl : ∀ i, NormedAddCommGroup (XL i)) (gyl : ∀ i, NormedAddCommGroup (YL i)),
      letI : ∀ i, NormedAddCommGroup (XL i) := gxl;
      letI : ∀ i, NormedAddCommGroup (YL i) := gyl;
      ∃ (sxl : ∀ i, NormedSpace ℝ (XL i)) (syl : ∀ i, NormedSpace ℝ (YL i)),
      letI : ∀ i, NormedSpace ℝ (XL i) := sxl;
      letI : ∀ i, NormedSpace ℝ (YL i) := syl;
      ∃ (coreL : ∀ i, Set (XL i))
        (Pᵢ : ∀ i, XL i →L[ℝ] YL i)
        (sIn : ∀ i, X →L[ℝ] XL i) (sOut : ∀ i, XL i →L[ℝ] X)
        (tIn : ∀ i, Y →L[ℝ] YL i) (tOut : ∀ i, YL i →L[ℝ] Y)
        (Aᵢ Bᵢ : ∀ i, YL i →L[ℝ] XL i)
        (readL : ∀ i, XL i →L[ℝ] H) (readN : ∀ i, YL i →L[ℝ] Y)
        (Kcut : I → Set P)
        (Jg : ∀ i, X →L[ℝ] H) (Jh : ∀ i, XL i →L[ℝ] H)
        (Dg : ∀ i, H →L[ℝ] YL i) (Dh : ∀ i, H →L[ℝ] Y),
        (∀ i, Dense (coreL i)) ∧
        (∀ i, MeasurableSet (Kcut i) ∧ IsCompact (closure ((fun p : P => p.val) '' Kcut i))) ∧
        (∀ i x, (fun p : P => Jg i x p) =ᵐ[μ] (Kcut i).indicator (fun p => value x p)) ∧
        (∀ i x, (fun p : P => Jh i x p) =ᵐ[μ] (Kcut i).indicator (fun p => readL i x p)) ∧
        (∀ i x, (fun p : P => readL i (sIn i x) p) =ᵐ[μ] (fun p => χ i p • value x p)) ∧
        (∀ i x, (fun p : P => value (sOut i x) p) =ᵐ[μ] (fun p => χ i p • readL i x p)) ∧
        (∀ i f, (fun p : P => readN i (tIn i f) p) =ᵐ[μ] (fun p => χ i p • f p)) ∧
        (∀ i f, (fun p : P => tOut i f p) =ᵐ[μ] (fun p => χ i p • readN i f p)) ∧
        (∀ i x, x ∈ core → (fun p => value (sOut i (sIn i x)) p) =ᵐ[μ]
          fun p => χ i p ^ 2 • value x p) ∧
        (∀ i f, (fun p => tOut i (tIn i f) p) =ᵐ[μ] fun p => χ i p ^ 2 • f p) ∧
        (∀ i x, x ∈ core → tIn i (P₀ x) = Pᵢ i (sIn i x) - Dg i (Jg i x)) ∧
        (∀ i x, x ∈ coreL i → P₀ (sOut i x) = tOut i (Pᵢ i x) + Dh i (Jh i x)) ∧
        (∀ i, IsCompactOperator (Jg i : X → H) ∧ IsCompactOperator (Jh i : XL i → H)) ∧
      let EX := fun i => ContinuousLinearMap.id ℝ (XL i) - (Aᵢ i).comp (Pᵢ i);
      let EY := fun i => ContinuousLinearMap.id ℝ (YL i) - (Pᵢ i).comp (Bᵢ i);
        (∀ j : Fin q, IsCompactOperator (EX (.inl j) : XL (.inl j) → XL (.inl j)) ∧
          IsCompactOperator (EY (.inl j) : YL (.inl j) → YL (.inl j))) ∧
        (∀ e : Bool,
          let LE := KnotHolonomy.ProofExecution20261021.Task0606TimeConvolution.TimeL2 (EndH e);
          ∃ XE : ClosedSubmodule ℝ (LE × LE × LE),
            (∀ v : LE × LE × LE, v ∈ XE.toSubmodule ↔
              KnotHolonomy.ProofExecution20261021.Task0606GenericRegularity.WeakTimeDerivative
                (EndH e) v.1 v.2.1 ∧
              (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (v.1 t, v.2.2 t) ∈ (EndT e).graph)) ∧
            ∃ (ix : XE ≃L[ℝ] XL (.inr e)) (iy : LE ≃L[ℝ] YL (.inr e)),
              ∀ x : XE, let j := (x : LE × LE × LE);
                iy.symm (Pᵢ (.inr e) (ix x)) = σEnd e • j.2.1 + j.2.2 + shiftEnd e • j.1) ∧
        (∀ e : Bool, Aᵢ (.inr e) = Bᵢ (.inr e) ∧
          (Aᵢ (.inr e)).comp (Pᵢ (.inr e)) = ContinuousLinearMap.id ℝ (XL (.inr e)) ∧
          (Pᵢ (.inr e)).comp (Bᵢ (.inr e)) = ContinuousLinearMap.id ℝ (YL (.inr e))) ∧
      ∃ (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
        (∀ x : Xm, (IX (iX x) : XT 1) = lowX (IXm x : XT m)) ∧
        (∀ y : Ym, (IY (iY y) : YT 1) = lowY (IYm y : YT m)) ∧
        Function.Injective iX ∧ Function.Injective iY ∧ DenseRange iY ∧
        iY.comp Qm = Q.comp iX ∧
        (∀ (x : X) (f : Ym), Q x = iY f → ∃ u : Xm, iX u = x)

def PhysicalLowOnMeasuredFrame : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    ActualSourceFrameReads S → ∀ (A : S.Solution) (hGeom : S.GeometryConditions),
      S.BoundaryIsFlat →
      ∀ (isR : Bool → Prop), isR false → KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
        PhysicalLowAfterWeight.{u,v} S A hGeom isR

/-- Internal algebraic assembly only. The premise retains the full actual
body/end local reads and inverses, both sharp core commutator equations and
the same higher lift. It is not a proof of the public Low contract until
those physical obligations are supplied for the same Raw and operators. -/
theorem same_physical_local_data_supplies_the_full_low_postconditions
    (hPhysical : PhysicalLowOnMeasuredFrame.{u,v}) :
    OriginalASDMeasuredSourceRegularCaller.LowOnMeasuredFrame.{u,v} := by
  run_tac Lean.logInfo "V004_LOW_ASSEMBLY_BEGIN"
  intro K disk ν omega S hFrame A hGeom hFlat isR hR hWeights
    hν zEnd ηEnd EndK EndH EndT σEnd shiftEnd hEnd P
    μ g E D J φ m XT YT lowX lowY a ha aHigher haHigher X Xm Ym
    iNGX iIPX iCX iNGXm iIPXm iCXm iNGYm iIPYm iCYm F N H Y J0 J2
    D0 Kbody Kinput move b Zlin Hzm HΩm hKbody hKinput hcBody hcInput ifin
    wmin wmax moveBound matrixBound hwmin hwmax hwminBound hwmaxBound hBoundPos hSummable
    hMoveMeas hBMeas hMap hMoveBody signedR tailNorm hsignedR hTailLim hTailEstimate hphi
    endRegion r hOpen hSignedR hDisjoint hEndRegion hRValue
    SX₁ TY₁ SXm TYm IX IY IXm IYm value sourceIndex targetFrame hSX₁ hTY₁ hSXm hTYm
    hValueInjective hValue hTarget body restrictX₁ restrictY₁ hHigherSteps hHigherMem hHigherComp
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let nextGoal ← goal.withContext do
      let h ← Lean.Meta.getLocalDeclFromUserName `hPhysical
      let mut args : Array Lean.Expr := #[]
      for decl in (← Lean.getLCtx) do
        if h.index < decl.index && !(decl.isLet (allowNondep := true)) then
          args := args.push decl.toExpr
      Lean.Meta.forallTelescopeReducing (← Lean.Meta.inferType h.toExpr) fun xs _ => do
        unless xs.size == args.size do
          Lean.throwError "Low/Higher telescope count differs: {xs.size} versus {args.size}"
      let val := Lean.mkAppN h.toExpr args
      let (_, nextGoal) ← goal.note `hData val
      pure nextGoal
    Lean.Elab.Tactic.replaceMainGoal [nextGoal]
  run_tac do
    let names : Array Lean.Name := #[`T, `freeze, `hT, `hSmooth, `hBounds, `hOff, `hNear, `hFar, `P₀, `Pa, `Pam, `hP₀, `hPa, `hPam, `core, `corem, `hcore, `hcorem, `hCoreIff, `hCoremIff, `Dfreeze, `Omega, `hDiff, `hOmega, `hSum, `hQDiff, `hCCompact, `Tmh, `hTmh, `q, `V, `χ, `hV, `hCover, `hChi, `hSquare, `hBodySupp, `hEndSupp, `hFarChi, `νloc, `hνloc, `hMP, `XL, `YL, `gxl, `gyl, `sxl, `syl, `coreL, `Pi, `sIn, `sOut, `tIn, `tOut, `Ai, `Bi, `readL, `readN, `Kcut, `Jg, `Jh, `Dg, `Dh, `hcoreL, `hKcut, `hJg, `hJh, `hsIn, `hsOut, `htIn, `htOut, `hsInOut, `htInOut, `hLeftCore, `hRightCore, `hJCompact, `hBodyDefect, `hEndModel, `hEndInverse, `iX, `iY, `hiXValue, `hiYValue, `hiX, `hiY, `hd, `hc, `hlift]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `hData).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"pro002_tail_{i}"
        let h := Lean.mkFVar cursor
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        if ty.isAppOfArity ``Exists 2 then
          let a := ty.getAppArgs[0]!
          let p := ty.getAppArgs[1]!
          let u ← Lean.Meta.getLevel a
          let target ← goal.getType
          -- The witness is a local parameter of the ordinary Exists.elim
          -- continuation, so no selected-space instance unfolds a choose chain.
          let continuationType ← Lean.Meta.withLocalDeclD name a fun witness => do
            Lean.Meta.withLocalDeclD tailName ((Lean.mkApp p witness).headBeta) fun spec => do
              Lean.Meta.mkForallFVars #[witness, spec] target
          let continuation ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
            continuationType (← goal.getTag)
          goal.assign (Lean.mkAppN (Lean.mkConst ``Exists.elim [u])
            #[a, p, target, h, continuation])
          let (_, g1) ← continuation.mvarId!.intro1P
          let (hid, g2) ← g1.intro1P
          pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let b := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, b, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, b, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some b)
          pure (g2, hid)
        else
          unless name == `hlift do
            Lean.throwError "Unexpected original output shape at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  run_tac Lean.logInfo "V004_LOW_ASSEMBLY_PHYSICAL_WITNESSES_EXTRACTED"

  letI : ∀ i, NormedAddCommGroup (XL i) := gxl
  letI : ∀ i, NormedAddCommGroup (YL i) := gyl
  letI : ∀ i, NormedSpace ℝ (XL i) := sxl
  letI : ∀ i, NormedSpace ℝ (YL i) := syl
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  let C := Dfreeze + Zlin.comp value + ∑' j : ℕ, Omega j
  let Q := Pa + Zlin.comp value + ∑' j : ℕ, Omega j
  let L := ∑ i : Fin q ⊕ Bool, (sOut i).comp ((Ai i).comp (tIn i))
  let R := ∑ i : Fin q ⊕ Bool, (sOut i).comp ((Bi i).comp (tIn i))
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_BEFORE_LITERAL_FREDHOLM raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  -- This replaces only the obtain immediately after BEFORE_LITERAL_FREDHOLM.
  -- It applies the existing theorem to exactly the same arguments. The normal
  -- compiler kernel still checks the complete final proof and every projection.
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.withContext do
      Lean.logInfo "V004_LOW_ASSEMBLY_LITERAL_FREDHOLM_EXPLICIT_APPLICATION_BEGIN"
      let localExpr (name : Lean.Name) : Lean.MetaM Lean.Expr := do
        return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
      -- Reduce only literal lets and metadata at the current type head.
      -- Do not delta-reduce a chosen space, its instances, or its operators.
      let headOnly (fuel : Nat) (type : Lean.Expr) : Lean.MetaM Lean.Expr := do
        let mut current := type
        for _ in [:fuel] do
          match current with
          | .letE _ _ value body _ => current := body.instantiate1 value
          | .mdata _ body => current := body
          | _ => return current
        Lean.throwError "Literal Fredholm type has an unexpected let spine"
      let m ← localExpr `P
      let mu ← localExpr `μ
      let f ← localExpr `F
      let x ← localExpr `X
      let muTypeRaw ← headOnly 32 (← Lean.Meta.getLocalDeclFromUserName `μ).type
      -- Raw.measure is declared as ASDGeometry.VolumeMeasure. Unfold only
      -- that exact original definition, retaining its original borel instance.
      let muType ← if muTypeRaw.isAppOfArity ``MeasureTheory.Measure 2 then
          pure muTypeRaw
        else if muTypeRaw.isAppOfArity
            ``KnotHolonomy.FullContracts20261013.ASDGeometry.VolumeMeasure 3 then do
          let measureInfo ← Lean.getConstInfo
            ``KnotHolonomy.FullContracts20261013.ASDGeometry.VolumeMeasure
          let some measureValue := measureInfo.value?
            | Lean.throwError "The original VolumeMeasure definition has no reducible value"
          let measureValue := measureValue.instantiateLevelParams
            measureInfo.levelParams muTypeRaw.getAppFn.constLevels!
          headOnly 32 (Lean.mkAppN measureValue muTypeRaw.getAppArgs).headBeta
        else
          Lean.throwError "Unexpected type head for the original measure: {muTypeRaw.getAppFn}"
      unless muType.isAppOfArity ``MeasureTheory.Measure 2 do
        Lean.throwError "The original measure did not retain its literal measurable space"
      let measurableM := muType.getAppArgs[1]!
      Lean.logInfo "V004_LOW_ASSEMBLY_LITERAL_FREDHOLM_MEASURE_INSTANCE_READY"
      -- Read the fixed F dictionaries from the original parent's exact
      -- telescope. mkAppM does not fill trailing implicit class parameters.
      let levelM ← Lean.Meta.getDecLevel m
      let levelF ← Lean.Meta.getDecLevel f
      let levelX ← Lean.Meta.getDecLevel x
      let xlType ← headOnly 32 (← Lean.Meta.getLocalDeclFromUserName `XL).type
      let .forallE _ _ range _ := xlType
        | Lean.throwError "The original local-space family did not retain its dependent type"
      let .sort (.succ levelLocal) ← headOnly 32 range
        | Lean.throwError "The original local-space family has an unexpected universe"
      let parentName :=
        ``KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LiteralFredholmAssembly.same_literal_partition_and_core_commutators_assemble_the_given_Q
      let info ← Lean.getConstInfo parentName
      let levels ← info.levelParams.mapM fun name =>
        if name == `u then pure levelM
        else if name == `v then pure levelX
        else if name == `w then pure levelF
        else if name == `z then pure levelLocal
        else Lean.throwError "Unexpected universe parameter in original LiteralFredholm: {name}"
      let mut args : Array Lean.Expr := #[m, measurableM, mu, f]
      let mut classTelescope := info.type.instantiateLevelParams info.levelParams levels
      for argument in args do
        let .forallE _ _ body _ ← headOnly 32 classTelescope
          | Lean.throwError "The fixed F prefix is missing from the original Fredholm telescope"
        classTelescope := body.instantiate1 argument
      for expectedClass in #[``NormedAddCommGroup, ``InnerProductSpace, ``CompleteSpace] do
        let .forallE _ classType body binderInfo ← headOnly 32 classTelescope
          | Lean.throwError "A fixed F dictionary is missing from the original Fredholm telescope"
        unless binderInfo == .instImplicit && classType.getAppFn.isConstOf expectedClass do
          Lean.throwError "Unexpected fixed F dictionary in the original Fredholm telescope"
        let instanceValue ← Lean.Meta.synthInstance classType
        args := args.push instanceValue
        classTelescope := body.instantiate1 instanceValue
        Lean.logInfo m!"V004_LOW_ASSEMBLY_LITERAL_FREDHOLM_FIXED_F_INSTANCE_READY {expectedClass}"
      args := args.push x
      Lean.logInfo "V004_LOW_ASSEMBLY_LITERAL_FREDHOLM_FIXED_F_INSTANCES_READY"
      for name in #[`iNGX, `iIPX, `iCX, `q, `XL, `YL,
          `gxl, `sxl, `gyl, `syl,
          `value, `core, `coreL, `hValueInjective, `hcore, `hcoreL, `χ, `hSquare,
          `P₀, `Q, `C, `hQDiff, `Pi, `sIn, `sOut, `tIn, `tOut, `Ai, `Bi,
          `Jg, `Jh, `Dg, `Dh, `hsInOut, `htInOut, `hLeftCore, `hRightCore,
          `hJCompact, `hCCompact, `hBodyDefect, `hEndInverse] do
        args := args.push (← localExpr name)
      unless args.size == 49 do
        Lean.throwError "Original LiteralFredholm application has {args.size} arguments, expected 49"
      Lean.logInfo "V004_LOW_ASSEMBLY_LITERAL_FREDHOLM_ARGUMENTS_READY"
      -- Instantiating the declaration telescope gives its exact result type;
      -- inferType/mkAppM over the large dependent application is unnecessary.
      let mut resultType := info.type.instantiateLevelParams info.levelParams levels
      for i in [:args.size] do
        let .forallE _ _ body _ ← headOnly 32 resultType
          | Lean.throwError "Original LiteralFredholm telescope ended before argument {i}"
        resultType := body.instantiate1 args[i]!
      Lean.logInfo "V004_LOW_ASSEMBLY_LITERAL_FREDHOLM_TYPE_INSTANTIATED"
      let result := Lean.mkAppN (Lean.mkConst parentName levels) args
      let result ← Lean.instantiateMVars result
      let finalResultType ← Lean.instantiateMVars resultType
      if result.hasMVar || result.hasLooseBVars || finalResultType.hasMVar || finalResultType.hasLooseBVars then
        Lean.throwError "An unresolved expression remained in the literal Fredholm application"
      let (first, firstGoal) ← goal.note `hLiteralFredholmData result (some finalResultType)
      Lean.logInfo "V004_LOW_ASSEMBLY_LITERAL_FREDHOLM_APPLICATION_NOTED"
      let names : Array Lean.Name :=
        #[`hComm, `hSourceSum, `hTargetSum, `hDL, `hDR, `hDLcompact, `hDRcompact, `hQFred]
      let mut currentGoal := firstGoal
      let mut cursor := first
      let mut cursorType := finalResultType
      for i in [:names.size] do
        let name := names[i]!
        let (nextGoal, nextCursor, nextType) ← currentGoal.withContext do
          let type ← headOnly 32 cursorType
          let h := Lean.mkFVar cursor
          if i+1 == names.size then
            let (id, nextGoal) ← currentGoal.note name h (some type)
            pure (nextGoal, id, type)
          else
            unless type.isAppOfArity ``And 2 do
              Lean.throwError "Original LiteralFredholm result has an unexpected clause at {name}"
            let leftType := type.getAppArgs[0]!
            let rightType := type.getAppArgs[1]!
            let left := Lean.mkAppN (Lean.mkConst ``And.left) #[leftType, rightType, h]
            let right := Lean.mkAppN (Lean.mkConst ``And.right) #[leftType, rightType, h]
            let (_, nextGoal) ← currentGoal.note name left (some leftType)
            let (tail, nextGoal) ← nextGoal.note
              (Lean.Name.mkSimple s!"literal_fredholm_tail_{i}") right (some rightType)
            pure (nextGoal, tail, rightType)
        currentGoal := nextGoal
        cursor := nextCursor
        cursorType := nextType
      let hbLiteralContext ← (read : Lean.CoreM Lean.Core.Context)
      let hbLiteralNow ← IO.getNumHeartbeats
      let hbLiteralUsed := hbLiteralNow - hbLiteralContext.initHeartbeats
      Lean.logInfo m!"V004_LOW_ASSEMBLY_LITERAL_FREDHOLM_EXPLICIT_APPLICATION_BUILT raw_used={hbLiteralUsed} raw_remaining={hbLiteralContext.maxHeartbeats - hbLiteralUsed} user_remaining={(hbLiteralContext.maxHeartbeats - hbLiteralUsed) / 1000} raw_max={hbLiteralContext.maxHeartbeats}"
      pure currentGoal
    Lean.Elab.Tactic.replaceMainGoal [goal]
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_BEFORE_ORIGINAL_WEIGHT_APPLICATION raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  have hOriginalWeightData :=
    OriginalASDRegularSourcePRO002Realizations.regular_source_has_the_actual_all_order_weight_and_reciprocal_bounds
      S hGeom isR hWeights endRegion hOpen hEndRegion
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_ORIGINAL_WEIGHT_APPLICATION_ELABORATED raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  -- Read the same two conjunction clauses and the same two smoothness
  -- witnesses; the final all-order jet bound remains the original fifth clause.
  run_tac do
    let names : Array Lean.Name := #[`hEndWeights, `_hPositive, `hSmoothWeight, `_hSmoothReciprocal, `_hJetBounds]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `hOriginalWeightData).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"original_weight_tail_{i}"
        let h := Lean.mkFVar cursor
        -- whnf also resolves assigned type metavariables from the inferred have.
        -- The original physical-witness extraction uses this same outer-head step.
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        let head := ty.getAppFn
        let headName := if head.isConst then head.constName! else Lean.Name.anonymous
        Lean.logInfo m!"V004_LOW_ASSEMBLY_ORIGINAL_WEIGHT_CLAUSE_CURSOR index={i} witness={name} head={headName} isForall={ty.isForall}"
        if ty.isAppOfArity ``Exists 2 then
          let a := ty.getAppArgs[0]!
          let p := ty.getAppArgs[1]!
          let level ← Lean.Meta.getLevel a
          let target ← goal.getType
          let continuationType ← Lean.Meta.withLocalDeclD name a fun witness => do
            Lean.Meta.withLocalDeclD tailName ((Lean.mkApp p witness).headBeta) fun spec => do
              Lean.Meta.mkForallFVars #[witness, spec] target
          let continuation ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
            continuationType (← goal.getTag)
          goal.assign (Lean.mkAppN (Lean.mkConst ``Exists.elim [level])
            #[a, p, target, h, continuation])
          let (_, g1) ← continuation.mvarId!.intro1P
          let (hid, g2) ← g1.intro1P
          pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let b := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, b, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, b, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some b)
          pure (g2, hid)
        else
          unless name == `_hJetBounds do
            Lean.throwError m!"Unexpected actual original output at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_ORIGINAL_WEIGHT_CLAUSES_EXTRACTED raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_BEFORE_WEIGHTED_CARRIERS raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  have hWeightedCarrierData :=
    OriginalASDMeasuredPRO002WeightedCarrierRead.same_weight_has_actual_graph_carriers_and_the_two_conjugated_defects
      μ φ hSmoothWeight.continuous.measurable (fun p => hEndWeights.1.2.1 p) X value
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_WEIGHTED_CARRIER_APPLICATION_ELABORATED raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  -- Keep these actual carrier witnesses as ordinary Exists.elim parameters.
  -- Normalize only the outer type head before selecting the same constructor.
  run_tac do
    let names : Array Lean.Name := #[`Xw, `Yw, `gxw, `gyw, `sxw, `syw, `cxw, `cyw, `SX, `TY, `readSource, `readTarget, `hReadSource, `hReadTarget, `hWeighted]
    let mut goal ← Lean.Elab.Tactic.getMainGoal
    let mut cursor ← goal.withContext do
      return (← Lean.Meta.getLocalDeclFromUserName `hWeightedCarrierData).fvarId
    for i in [:names.size] do
      let (nextGoal, nextCursor) ← goal.withContext do
        let name := names[i]!
        let tailName := Lean.Name.mkSimple s!"weighted_carrier_tail_{i}"
        let h := Lean.mkFVar cursor
        -- whnf also resolves assigned type metavariables from the inferred have.
        -- The original physical-witness extraction uses this same outer-head step.
        let ty ← Lean.Meta.whnf (← Lean.Meta.inferType h)
        let head := ty.getAppFn
        let headName := if head.isConst then head.constName! else Lean.Name.anonymous
        Lean.logInfo m!"V004_LOW_ASSEMBLY_WEIGHTED_CARRIER_CURSOR index={i} witness={name} head={headName} isForall={ty.isForall}"
        if ty.isAppOfArity ``Exists 2 then
          let a := ty.getAppArgs[0]!
          let p := ty.getAppArgs[1]!
          let level ← Lean.Meta.getLevel a
          let target ← goal.getType
          let continuationType ← Lean.Meta.withLocalDeclD name a fun witness => do
            Lean.Meta.withLocalDeclD tailName ((Lean.mkApp p witness).headBeta) fun spec => do
              Lean.Meta.mkForallFVars #[witness, spec] target
          let continuation ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar
            continuationType (← goal.getTag)
          goal.assign (Lean.mkAppN (Lean.mkConst ``Exists.elim [level])
            #[a, p, target, h, continuation])
          let (_, g1) ← continuation.mvarId!.intro1P
          let (hid, g2) ← g1.intro1P
          pure (g2, hid)
        else if ty.isAppOfArity ``And 2 then
          let a := ty.getAppArgs[0]!
          let b := ty.getAppArgs[1]!
          let left := Lean.mkAppN (Lean.mkConst ``And.left) #[a, b, h]
          let right := Lean.mkAppN (Lean.mkConst ``And.right) #[a, b, h]
          let (_, g1) ← goal.note name left (some a)
          let (hid, g2) ← g1.note tailName right (some b)
          pure (g2, hid)
        else
          unless name == `hWeighted do
            Lean.throwError m!"Unexpected actual original output at {name}: {ty}"
          let (hid, g1) ← goal.note name h (some ty)
          pure (g1, hid)
      goal := nextGoal
      cursor := nextCursor
    Lean.Elab.Tactic.replaceMainGoal [goal]
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_WEIGHTED_CARRIERS_EXTRACTED raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  letI : NormedAddCommGroup Xw := gxw
  letI : NormedAddCommGroup Yw := gyw
  letI : NormedSpace ℝ Xw := sxw
  letI : NormedSpace ℝ Yw := syw
  letI : CompleteSpace Xw := cxw
  letI : CompleteSpace Yw := cyw
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_WEIGHTED_INSTANCES_INSTALLED raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  obtain ⟨hDLw,hDRw,hDLwcompact,hDRwcompact,_hQFredAgain,hQwFred,hIndex⟩ :=
    hWeighted Q L R hDLcompact hDRcompact
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_WEIGHTED_DEFECTS_EXTRACTED raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  run_tac do
    let hbContext ← (read : Lean.CoreM Lean.Core.Context)
    let hbNow ← IO.getNumHeartbeats
    let hbUsed := hbNow - hbContext.initHeartbeats
    Lean.logInfo m!"V004_LOW_ASSEMBLY_BEFORE_OUTPUT_CONSTRUCTORS raw_used={hbUsed} raw_remaining={hbContext.maxHeartbeats - hbUsed} user_remaining={(hbContext.maxHeartbeats - hbUsed) / 1000} raw_max={hbContext.maxHeartbeats}"
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let names : Array Lean.Name := #[`T, `freeze, `hT, `hSmooth, `hBounds, `hOff, `hNear, `hFar, `P₀, `Pa, `Pam, `hP₀, `hPa, `hPam, `core, `corem, `hcore, `hcorem, `hCoreIff, `hCoremIff, `Dfreeze, `Omega, `hDiff, `hOmega, `hSum, `hQDiff, `hCCompact, `Tmh, `hTmh, `q, `V, `χ, `hV, `hCover, `hChi, `hSquare, `hBodySupp, `hEndSupp, `hFarChi, `νloc, `hνloc, `hMP, `XL, `YL, `gxl, `gyl, `sxl, `syl, `coreL, `Pi, `sIn, `sOut, `tIn, `tOut, `Ai, `Bi, `readL, `readN, `Kcut, `Jg, `Jh, `Dg, `Dh, `hcoreL, `hKcut, `hJg, `hJh, `hsIn, `hsOut, `htIn, `htOut, `hsInOut, `htInOut, `hLeftCore, `hRightCore, `hJCompact, `hComm, `hSourceSum, `hTargetSum, `hBodyDefect, `hEndModel, `hEndInverse, `hDL, `hDR, `hDLcompact, `hDRcompact, `hQFred, `Xw, `Yw, `gxw, `gyw, `sxw, `syw, `SX, `TY, `readSource, `readTarget, `hReadSource, `hReadTarget, `hDLw, `hDRw, `hDLwcompact, `hDRwcompact, `hQwFred, `hIndex, `iX, `iY, `hiXValue, `hiYValue, `hiX, `hiY, `hd, `hc, `hlift]
      let values ← names.toList.mapM fun name => do
        return (← Lean.Meta.getLocalDeclFromUserName name).toExpr
      -- Construct the same existing witnesses with exact Exists/And constructors.
      -- The normal compiler kernel checks the complete resulting declaration.
      -- Keep the exact witness order and constructor arguments, but avoid a
      -- local recursive auxiliary inside immediately evaluated run_tac.
      let witnesses := values.toArray
      if witnesses.isEmpty then
        Lean.throwError "Missing V004 output witness"
      let mut expected ← goal.getType
      let mut frames : Array (Lean.Expr × Array Lean.Expr) := #[]
      for i in [:(witnesses.size - 1)] do
        let witness := witnesses[i]!
        let target ← Lean.Meta.whnf expected
        if target.isAppOfArity ``Exists 2 then
          let alpha := target.getAppArgs[0]!
          let predicate := target.getAppArgs[1]!
          let level ← Lean.Meta.getLevel alpha
          frames := frames.push
            (Lean.mkConst ``Exists.intro [level], #[alpha, predicate, witness])
          expected := (Lean.mkApp predicate witness).headBeta
        else if target.isAppOfArity ``And 2 then
          let left := target.getAppArgs[0]!
          let right := target.getAppArgs[1]!
          frames := frames.push
            (Lean.mkConst ``And.intro, #[left, right, witness])
          expected := right
        else
          Lean.throwError "Unexpected V004 output spine: {target}"
      let mut constructed := witnesses[witnesses.size - 1]!
      for frame in frames.reverse do
        constructed := Lean.mkAppN frame.1 (frame.2.push constructed)
      let value ← Lean.instantiateMVars constructed
      if value.hasMVar || value.hasLooseBVars then
        Lean.throwError "An unresolved expression remained in the V004 output proof"
      goal.assign value
      Lean.logInfo "V004_LOW_ASSEMBLY_OUTPUT_CONSTRUCTORS_BUILT"
    Lean.Elab.Tactic.replaceMainGoal []

#print axioms same_physical_local_data_supplies_the_full_low_postconditions

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002LowAlgebraicAssembly
end -- original noncomputable section
end IntegrationUnit1

section IntegrationUnit2
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDMeasuredPRO002NativeHigherPatchAssembly
open OriginalASDMeasuredPRO002ActualHigherForcingAssembly
open OriginalASDRegularSourcePRO002HigherSameSolutionLift
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Pro002V004.OriginalActualNativeStepsLiftTheGivenSolution
universe u v

/-- Internal composition of the actual local regularity obligation with
the supplied smoothing maps and the original native zero-jet uniqueness.
The one-order premise must be discharged by the same retained body and
both actual ends before this lemma can close the public contract. Neither
the given iX nor the low solution is replaced. -/
theorem same_actual_native_steps_lift_the_given_Q_solution
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let N := EuclideanSpace ℝ (Fin 12)
    let Y := Lp N 2 S.measure
    let XT := fun k => ASDLinearization.SourceSpace S.measure k
    let YT := fun k => ASDLinearization.TargetSpace S.measure k
    let Native := fun p k => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
    ∀ (m : ℕ) (hm : 1 ≤ m)
      (X Xm Ym : Type v)
      [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Xm] [NormedSpace ℝ Xm]
      [NormedAddCommGroup Ym] [NormedSpace ℝ Ym]
      (SX : Submodule ℝ (XT 1)) (TY : Submodule ℝ (YT 1))
      (SXm : Submodule ℝ (XT m)) (TYm : Submodule ℝ (YT m))
      (IX : X ≃L[ℝ] SX) (IY : Y ≃L[ℝ] TY)
      (IXm : Xm ≃L[ℝ] SXm) (IYm : Ym ≃L[ℝ] TYm),
      (SX : Set (XT 1)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
      (SXm : Set (XT m)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
      (TYm : Set (YT m)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint m →
    ∀ (value Pa : X →L[ℝ] Y) (Zraw : Y →L[ℝ] Y)
      (Omega : ℕ → X →L[ℝ] Y) (body : ℕ → X → P → N),
      (∀ j x,(fun p => Omega j x p) =ᵐ[S.measure] body j x) →
      Summable (fun j => ‖Omega j‖) →
      (∀ (k : ℕ) (hk : 1 ≤ k),k < m →
        ∃ SXk : Submodule ℝ (XT k),
          (SXk : Set (XT k)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
            S.metricData.metric S.measure S.reference S.nativeAdjoint k ∧
          ∃ Zk Ok : SXk →L[ℝ] YT (k+1),
            (∀ z : SXk,
              Zk z ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
                S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1) ∧
              Ok z ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
                S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1)) ∧
            (∀ (z : SXk) (x : X),
              actualOriginalJetRestriction S 1 1 k hk z.val = (IX x : XT 1) →
              actualOriginalTargetJetRestriction S 1 (k+1) (by omega) (Zk z) =
                (IY (Zraw (value x)) : YT 1) ∧
              ∃ fO : Y,
                actualOriginalTargetJetRestriction S 1 (k+1) (by omega) (Ok z) =
                  (IY fO : YT 1) ∧
                (fun p => fO p) =ᵐ[S.measure] fun p => ∑' j,body j x p)) →
    ∀ (iX : Xm →L[ℝ] X) (iY : Ym →L[ℝ] Y),
      (∀ v : Xm,(IX (iX v) : XT 1) =
        actualOriginalJetRestriction S 1 1 m hm (IXm v : XT m)) →
      (∀ f : Ym,(IY (iY f) : YT 1) =
        actualOriginalTargetJetRestriction S 1 m hm (IYm f : YT m)) →
      (∀ (k : ℕ) (hk : 1 ≤ k),k < m →
        ∀ (old : Native 1 k) (x : X),
          actualOriginalJetRestriction S 1 1 k hk old.val = (IX x : XT 1) →
        ∀ (f0 : Native 0 k) (f2 : Native 2 k),
          (IY (Pa x) : YT 1) = WithLp.toLp 2
            (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
             actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
          ∃ high : Native 1 (k+1),
            (high : XT (k+1)) 0 = (old : XT k) 0) →
      ∀ (x : X) (f : Ym),(Pa + Zraw.comp value + ∑' j,Omega j) x = iY f →
        ∃ u : Xm,iX u = x := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro N Y XT YT Native m hm X Xm Ym _ _ _ _ _ _
    SX TY SXm TYm IX IY IXm IYm hSX hSXm hTYm
    value Pa Zraw Omega body hOmega hSum hSmoothing iX iY hIX hIY hStep x f hEquation
  have hLowMem : (IX x : XT 1) ∈
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 1 := by
    change (IX x : XT 1) ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint 1
    rw [← hSX]
    exact (IX x).property
  let low : Native 1 1 := ⟨IX x,hLowMem⟩
  have hFm : (IYm f : YT m) ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint m := by
    rw [← hTYm]
    exact (IYm f).property
  obtain ⟨high,hHigh⟩ :=
    same_native_one_order_returns_keep_the_original_solution_at_every_order
      S m hm low (by
        intro k hk hkm old hZero
        obtain ⟨f0,f2,hRestriction,hForcing⟩ :=
          same_actual_Q_solution_supplies_original_forcing_for_each_native_step
            S hGeom m k hk hkm X SX TY IX IY hSX
              value Pa (Zraw.comp value) Zraw rfl Omega body hOmega hSum
              (hSmoothing k hk hkm) x (IYm f) (iY f) hFm (hIY f).symm
              hEquation old hZero
        exact hStep k hk hkm old x hRestriction f0 f2 hForcing)
  obtain ⟨u,_hNative,hu⟩ :=
    same_original_native_high_zero_slot_lifts_through_the_given_iX
      S hGeom m hm X Xm SX SXm IX IXm hSX hSXm iX hIX x high hHigh
  exact ⟨u,hu⟩

#print axioms same_actual_native_steps_lift_the_given_Q_solution
end Pro002V004.OriginalActualNativeStepsLiftTheGivenSolution
end
end IntegrationUnit2
end FrozenProofUnit3

/- Exact preserved component: KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualHigherReferenceForcing -/
section FrozenProofUnit4
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationConnectionSpan
open OriginalASDRegularSourcePRO002HigherOrientationMeasurability
open OriginalASDRegularSourcePRO002HigherNativeSlotReindex
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open OriginalASDRegularSourcePRO002HigherNativeTargetProjection
open OriginalASDRegularSourcePRO002HigherNativeProjectionReads
open OriginalASDRegularSourcePRO002HigherNativePhysicalTraceJets
open OriginalASDRegularSourcePRO002HigherHodgeWeightedJets
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002HigherCompletedLowRows
open OriginalASDMeasuredPRO002SameNativePhysicalRepresentative
open Pro002V004.OriginalAsymmetricNativeBracketClosure
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualHigherReferenceForcing
universe u

/-- The fixed all-order trace and Hodge projector lands in the original
closed target set itself. No auxiliary choice of a higher target submodule
is needed at an intermediate bootstrap order. -/
theorem same_actual_hodge_projector_enters_the_original_higher_target_set
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    ∀ k : ℕ,
      ∃ R : originalNativeSobolevSubmodule S 2 k →L[ℝ]
          ASDLinearization.TargetSpace S.measure (k+1),
        (∀ x, R x ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1)) ∧
        (∀ x,
          (fun q => WithLp.toLp 2 ((WithLp.ofLp (R x)).1 0 q,
            (WithLp.ofLp (R x)).2 0 q)) =ᵐ[S.measure]
              fun q => nativeFirstRows (preferredOrientationSign G q)
                ((x : ASDDomains.JetSpace S.measure 2 k) 0 q)) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro TY hTY IY targetFrame hRead k
  let sign := preferredOrientationSign G
  have hSignMeas : AEStronglyMeasurable sign S.measure :=
    same_original_IY_forces_original_orientation_sign_aestronglyMeasurable
      S hGeom TY hTY IY targetFrame hRead
  have hSign : ∀ᵐ q ∂S.measure, sign q = 1 ∨ sign q = -1 := by
    exact Eventually.of_forall fun q => by
      dsimp [sign,preferredOrientationSign]
      split <;> simp
  obtain ⟨L,hL⟩ := same_native_trace_and_signed_hodge_have_a_bounded_jet_action
    S k sign hSignMeas hSign
  let up := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 2 k
  have hCore (b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 2 k) :
      L (up b) ∈ ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint (k+1) := by
    apply same_actual_projected_tensor_jets_enter_the_original_target_core
      S hGeom (k+1) b.val.val b.val.property.1 b.property (L (up b))
    · intro j
      filter_upwards [(hL (up b) j).1,(b.val.property.2 j).coeFn_toLp] with q hl hb
      change up b j q = _ at hb
      rw [hb] at hl
      exact hl.trans (same_physical_trace_has_all_original_native_contraction_rows
        S hGeom b.val.val b.val.property.1 j.val q).symm
    · intro j
      filter_upwards [(hL (up b) j).2,(b.val.property.2 j).coeFn_toLp] with q hl hb
      change up b j q = _ at hb
      rw [hb] at hl
      exact hl.trans (same_physical_selfdual_antisym_has_all_original_weighted_jet_rows
        S hGeom b.val.val b.val.property.1 j.val q).symm
  let Z := originalNativeSobolevSubmodule S 2 k
  let R : Z →L[ℝ] ASDLinearization.TargetSpace S.measure (k+1) := L.comp Z.subtypeL
  refine ⟨R,?_,?_⟩
  · intro x
    have hCoreMap : Set.range up ⊆ L ⁻¹' closure
        (ASDLinearization.TargetCoreSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint (k+1)) := by
      rintro _ ⟨b,rfl⟩
      exact subset_closure (hCore b)
    have hx : (x : ASDDomains.JetSpace S.measure 2 k) ∈ closure (Set.range up) := by
      change (x : ASDDomains.JetSpace S.measure 2 k) ∈
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k
      rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 k]
      exact x.property
    exact closure_minimal hCoreMap (isClosed_closure.preimage L.continuous) hx
  · intro x
    exact same_native_jet_projector_has_the_original_zero_row S (k+1) sign L hL x.val

/-- At the low order the two literal native zero rows determine the entire
original target. This is equality in the original target space. -/
private theorem low_target_eq_of_actual_zero_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts;
    letI := S.completion.ambientManifold;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ y z : ASDLinearization.TargetSpace S.measure 1,
      (fun q => WithLp.toLp 2 ((WithLp.ofLp y).1 0 q,(WithLp.ofLp y).2 0 q)) =ᵐ[S.measure]
        (fun q => WithLp.toLp 2 ((WithLp.ofLp z).1 0 q,(WithLp.ofLp z).2 0 q)) → y = z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro y z h
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply PiLp.ext
    intro j
    have hj : j = 0 := by
      apply Fin.ext
      have hlt := j.isLt
      omega
    subst j
    apply Lp.ext
    filter_upwards [h] with q hq
    exact congrArg (fun v => (WithLp.ofLp v).1) hq
  · apply PiLp.ext
    intro j
    have hj : j = 0 := by
      apply Fin.ext
      have hlt := j.isLt
      omega
    subst j
    apply Lp.ext
    filter_upwards [h] with q hq
    exact congrArg (fun v => (WithLp.ofLp v).2) hq

/-- The actual order-s connection and the given order-k solution produce
the genuine higher native Pa-Pref forcing. Its low restriction is exactly
the difference of the two supplied realizations on that same solution. -/
theorem same_original_connection_bracket_is_the_actual_higher_reference_difference
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (q₀ : ASDGeometry.Complement S.completion) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let XT := ASDLinearization.SourceSpace S.measure 1;
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
    let Native := fun p k => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ (YT 1)),
      (TY : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 q,
          (WithLp.ofLp (IY f : YT 1)).2 0 q)) =ᵐ[S.measure]
            fun q => targetFrame q (f q)) →
    ∀ (s k : ℕ),4 ≤ s → ∀ hk : 1 ≤ k,k < s →
    ∀ (aNative : Native 1 s) (a : ASDAdjoint.CovariantTensor S.bundle 1),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 s (fun _ => 1) aNative a →
    ∀ (Pa Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight a SX TY Pa →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (old : Native 1 k) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
      ∃ g : YT (k+1),
        g ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint (k+1) ∧
        actualOriginalTargetJetRestriction S 1 (k+1) (by omega) g =
          (Pa x : YT 1) - (Pref x : YT 1) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro XT YT Native isR hRegular endRegion hOpen hRegion SX TY hTY
    IY targetFrame hRead s k hs hk hks aNative a ha Pa Pref hPa hPref old x hLow
  obtain ⟨B,block,hBlock,hCore,hPhysical⟩ :=
    same_original_asymmetric_bracket_has_its_core_and_physical_values S hGeom q₀ 1 1 s k hs hks
  let X := fun p j => originalNativeSobolevSubmodule S p j
  let aX : X 1 s := ⟨aNative.val,by
    exact (Set.ext_iff.mp
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 s)
        aNative.val).mpr aNative.property⟩
  let oldX : X 1 k := ⟨old.val,by
    exact (Set.ext_iff.mp
      (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k)
        old.val).mpr old.property⟩
  obtain ⟨b,hb,hbRead⟩ := same_original_native_vector_has_its_literal_physical_tensor
    S 1 k (fun _ => 1) old
  have hProduct := hPhysical aX oldX a b ha hb
  let product : Native 2 k := ⟨(B aX oldX).val,by
    rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 k]
    exact (B aX oldX).property⟩
  have hProductRead := same_original_unweighted_physical_realization_has_its_actual_zero_read
    S 2 k product (block a b) hProduct
  obtain ⟨R,hRTarget,hRRead⟩ :=
    same_actual_hodge_projector_enters_the_original_higher_target_set
      S hGeom TY hTY IY targetFrame hRead k
  let g : YT (k+1) := R (B aX oldX)
  refine ⟨g,hRTarget (B aX oldX),?_⟩
  have hPaRows := same_original_realized_low_solution_has_its_actual_native_three_term_rows
    S hGeom isR hRegular endRegion hOpen hRegion SX TY hTY IY targetFrame hRead a Pa hPa x
  have hPrefRows := same_original_realized_low_solution_has_its_actual_native_three_term_rows
    S hGeom isR hRegular endRegion hOpen hRegion SX TY hTY IY targetFrame hRead 0 Pref hPref x
  have hOldZero : (x : XT) 0 = (old : ASDDomains.JetSpace S.measure 1 k) 0 := by
    exact congrArg (fun z : XT => z 0) hLow
  have hReadZero (q : P) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
        ASDDomains.coefficientBasis ((0 : ASDAdjoint.CovariantTensor S.bundle 1) q) = 0 := by
    apply PiLp.ext
    intro idx
    simp [CFCMetricReadout.originalTensorReadout]
  apply low_target_eq_of_actual_zero_rows S
  have hR0 := hRRead (B aX oldX)
  filter_upwards [hR0,hProductRead,hPaRows,hPrefRows,
    Lp.coeFn_sub ((WithLp.ofLp (Pa x : YT 1)).1 0) ((WithLp.ofLp (Pref x : YT 1)).1 0),
    Lp.coeFn_sub ((WithLp.ofLp (Pa x : YT 1)).2 0) ((WithLp.ofLp (Pref x : YT 1)).2 0)]
      with q hg hp hpa href hsub0 hsub2
  change WithLp.toLp 2 ((WithLp.ofLp g).1 0 q,(WithLp.ofLp g).2 0 q) = _
  rw [hg]
  change nativeFirstRows (preferredOrientationSign G q) (product.val 0 q) = _
  rw [hp]
  refine (same_original_bracket_block_has_the_same_actual_native_point_rows
    S block hBlock a b q).trans ?_
  have hbq := hbRead q
  rw [one_smul,← hOldZero] at hbq
  change actualOriginalBracketRows (preferredOrientationSign G q)
    (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (a q))
    (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (b q)) = _
  refine (congrArg (actualOriginalBracketRows (preferredOrientationSign G q)
    (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q
      ASDDomains.coefficientBasis (a q))) hbq).trans ?_
  have hZeroRow := congrArg
    (fun b0 => nativeFirstRows (preferredOrientationSign G q) ((x : XT) 1 q) +
      actualOriginalCutoffRows (preferredOrientationSign G q)
        (fun i => ((S.weight q)⁻¹ • mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q)
          (CovariantSobolev.metricFrame S.metricData.metric q i)) ((x : XT) 0 q) +
      actualOriginalBracketRows (preferredOrientationSign G q) b0 ((x : XT) 0 q))
    (hReadZero q)
  have href0 := href.trans hZeroRow
  simp only [map_zero,ContinuousLinearMap.zero_apply,add_zero] at href0
  have hPairSub :
      WithLp.toLp 2 ((WithLp.ofLp ((Pa x : YT 1)-(Pref x : YT 1))).1 0 q,
        (WithLp.ofLp ((Pa x : YT 1)-(Pref x : YT 1))).2 0 q) =
      WithLp.toLp 2 ((WithLp.ofLp (Pa x : YT 1)).1 0 q,
        (WithLp.ofLp (Pa x : YT 1)).2 0 q) -
      WithLp.toLp 2 ((WithLp.ofLp (Pref x : YT 1)).1 0 q,
        (WithLp.ofLp (Pref x : YT 1)).2 0 q) := by
    change WithLp.toLp 2
      (((WithLp.ofLp (Pa x : YT 1)).1 0-(WithLp.ofLp (Pref x : YT 1)).1 0) q,
       ((WithLp.ofLp (Pa x : YT 1)).2 0-(WithLp.ofLp (Pref x : YT 1)).2 0) q) = _
    simpa only [hsub0,hsub2,Pi.sub_apply,Prod.mk_sub_mk] using
      (WithLp.toLp_sub (p := 2)
        ((WithLp.ofLp (Pa x : YT 1)).1 0 q,(WithLp.ofLp (Pa x : YT 1)).2 0 q)
        ((WithLp.ofLp (Pref x : YT 1)).1 0 q,(WithLp.ofLp (Pref x : YT 1)).2 0 q))
  rw [hPairSub,hpa,href0]
  dsimp only [G]
  exact (add_sub_cancel_left _ _).symm

/-- Subtracting the actual bracket target yields the original reference
forcing at the full current order. Both returned tensors belong to the
original native Sobolev carriers, and their low value is exactly Pref x. -/
theorem same_actual_higher_Pa_forcing_supplies_original_higher_reference_forcing
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (q₀ : ASDGeometry.Complement S.completion) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let XT := ASDLinearization.SourceSpace S.measure 1;
    let YT := fun m => ASDLinearization.TargetSpace S.measure m;
    let Native := fun p k => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ (YT 1)),
      (TY : Set (YT 1)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2 ((WithLp.ofLp (IY f : YT 1)).1 0 q,
          (WithLp.ofLp (IY f : YT 1)).2 0 q)) =ᵐ[S.measure]
            fun q => targetFrame q (f q)) →
    ∀ (s k : ℕ),4 ≤ s → ∀ hk : 1 ≤ k,k < s →
    ∀ (aNative : Native 1 s) (a : ASDAdjoint.CovariantTensor S.bundle 1),
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 s (fun _ => 1) aNative a →
    ∀ (Pa Pref : SX →L[ℝ] TY),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight a SX TY Pa →
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint 1 S.weight 0 SX TY Pref →
    ∀ (old : Native 1 k) (x : SX),
      x.val = actualOriginalJetRestriction S 1 1 k hk old.val →
    ∀ (f0 : Native 0 k) (f2 : Native 2 k),
      (Pa x : YT 1) = WithLp.toLp 2
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) →
      ∃ (g0 : Native 0 k) (g2 : Native 2 k),
        (Pref x : YT 1) = WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) g0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) g2.val) := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro XT YT Native isR hRegular endRegion hOpen hRegion SX TY hTY
    IY targetFrame hRead s k hs hk hks aNative a ha Pa Pref hPa hPref old x hLow f0 f2 hForce
  obtain ⟨g,hg,hgLow⟩ :=
    same_original_connection_bracket_is_the_actual_higher_reference_difference
      S hGeom q₀ isR hRegular endRegion hOpen hRegion SX TY hTY IY targetFrame hRead
        s k hs hk hks aNative a ha Pa Pref hPa hPref old x hLow
  let b0 : Native 0 k := ⟨(WithLp.ofLp g).1,
    actual_original_target_scalar_jet_mem_sobolev_set S (k+1) g hg⟩
  let b2 : Native 2 k := ⟨(WithLp.ofLp g).2,
    actual_original_target_two_form_jet_mem_sobolev_set S (k+1) g hg⟩
  have hSub (p : ℕ) (v w : Native p k) : v.val-w.val ∈
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k := by
    have hCarrier := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k
    have hv : v.val ∈ (originalNativeSobolevSubmodule S p k : Set _) :=
      (Set.ext_iff.mp hCarrier v.val).mpr v.property
    have hw : w.val ∈ (originalNativeSobolevSubmodule S p k : Set _) :=
      (Set.ext_iff.mp hCarrier w.val).mpr w.property
    exact (Set.ext_iff.mp hCarrier (v.val-w.val)).mp
      ((originalNativeSobolevSubmodule S p k).sub_mem hv hw)
  let g0 : Native 0 k := ⟨f0.val-b0.val,hSub 0 f0 b0⟩
  let g2 : Native 2 k := ⟨f2.val-b2.val,hSub 2 f2 b2⟩
  have hLowG : WithLp.toLp 2
      (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) b0.val,
       actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) b2.val) =
        (Pa x : YT 1)-(Pref x : YT 1) := hgLow
  refine ⟨g0,g2,?_⟩
  calc
    (Pref x : YT 1) = (Pa x : YT 1)-((Pa x : YT 1)-(Pref x : YT 1)) := by abel
    _ = WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) -
        WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) b0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) b2.val) := by
      rw [← hLowG,hForce]
    _ = WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) g0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) g2.val) := by
      change WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val) -
        WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) b0.val,
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) b2.val) =
        WithLp.toLp 2
          (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) (f0.val-b0.val),
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) (f2.val-b2.val))
      apply (WithLp.equiv 2 _).injective
      change
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) f0.val -
           actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) b0.val,
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) f2.val -
           actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) b2.val) =
        (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k) (f0.val-b0.val),
         actualOriginalJetRestriction S 2 0 k (Nat.zero_le k) (f2.val-b2.val))
      exact Prod.ext
        (map_sub (actualOriginalJetRestriction S 0 0 k (Nat.zero_le k)) f0.val b0.val).symm
        (map_sub (actualOriginalJetRestriction S 2 0 k (Nat.zero_le k)) f2.val b2.val).symm

#print axioms same_actual_hodge_projector_enters_the_original_higher_target_set
#print axioms same_original_connection_bracket_is_the_actual_higher_reference_difference
#print axioms same_actual_higher_Pa_forcing_supplies_original_higher_reference_forcing

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualHigherReferenceForcing
end -- original noncomputable section
end FrozenProofUnit4
