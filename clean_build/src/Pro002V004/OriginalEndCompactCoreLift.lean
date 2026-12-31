import Pro002V004.OriginalSignedEndCoefficientAlgebra
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Pro002V004.OriginalEndNativeDualColumns
import Pro002V004.OriginalCompactLocalTensorReturn
import Pro002Resume.OriginalEndRegionSmoothFrame
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import Pro002V004.OriginalBoundaryCompactStripCoefficients
import Pro002V004.OriginalEndCompactTensorLift

/- V004 source unit: OriginalEndCompactCoreLift -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Manifold ContDiff Topology BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndRegionSmoothFrame
open Pro002Resume.OriginalEndInverseSmoothness
open Pro002V004.OriginalEndColorSmoothInverse
open Pro002V004.OriginalEndNativeDualColumns
open Pro002V004.OriginalCompactLocalTensorReturn
open OriginalASDSelectedSourceUsesItsActualFrames
open Pro002V004.OriginalEndCompactTensorLift
open Pro002V004.OriginalBoundaryCompactStripCoefficients
open Pro002V004.OriginalSignedEndCoefficientAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndCompactCoreLift
universe u

/-- The same original compact boundary Hessian core has its actual signed
fixed-strip lift in every original rank-one core order. This supplies a
concrete dense-core lift, not a separate native return hypothesis. -/
theorem actual_source_frames_lift_the_same_compact_boundary_hessian_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hν : 0 < (ν : ℝ))
    (side : Bool) (z₀ : Circle) :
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
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    let I := AdjointModelIdentification.modelIdentification.val
    let color := fun q : P => I.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear S.bundle side q)
    ∀ (U : TopologicalSpace.Opens P) (r : U → B × ↥Completion.PositiveTime),
      Continuous r →
      (∀ q, actualEndMap S.completion side (r q) = q.val) →
      (∀ q, 1 < (r q).2.val) →
      let W := actualEndRegionDirection S.completion side (ν : ℝ) z₀ U r
      ∀ (k : ℕ) (σ : ℝ)
        (u : FixedCone.compactSmoothCore (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀)
        (η : ℝ → ℝ), ContDiff ℝ ∞ η →
        ∀ (J : Set ↥Completion.PositiveTime), IsCompact J →
          (∀ t : ↥Completion.PositiveTime, t ∉ J → η t.val = 0) →
          let f := FixedCone.fieldCoordinates (ASDGeometry.endKnot (K := K) side)
            (ν : ℝ) z₀ (FixedCone.smoothNativeField _ u.val)
          (actualEndMap S.completion side '' (tsupport f ×ˢ J)) ⊆ U →
          ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 k,
            (∀ (q : U) (i : Fin 4),
              color q.val (b.val.val q.val (fun _ => W i q.val)) =
                η (r q).2.val • temporalSignedRead σ (f (r q).1) i) ∧
            (∀ q ∉ actualEndMap S.completion side '' (tsupport f ×ˢ J), b.val.val q = 0) := by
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
  intro _P B I color U r hr hInv hFar W k σ u η hη J hJ hZero f hCU
  obtain ⟨hz,hC,hzZero⟩ :=
    same_original_compact_boundary_core_has_its_smooth_compact_strip_coefficients
      (ASDGeometry.endKnot (K := K) side) hν.ne' z₀ σ u η hη J hJ hZero
  obtain ⟨b,hRead,hSupport⟩ :=
    actual_source_frames_lift_every_same_compact_smooth_end_coefficient
      S hFrame hGeom hν side z₀ U r hr hInv hFar 1 k
      (sameCompactStripCoefficients (ASDGeometry.endKnot (K := K) side)
        (ν : ℝ) z₀ σ u.val η) hz (tsupport f ×ˢ J) hC hzZero hCU
  refine ⟨b,?_,hSupport⟩
  intro q i
  exact hRead q (fun _ : Fin 1 => i)

end Pro002V004.OriginalEndCompactCoreLift

end -- noncomputable section for OriginalEndCompactCoreLift
