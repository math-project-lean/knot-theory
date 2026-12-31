import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndRankOneMetricNorm
import Pro002Resume.OriginalEndJointRankOneCoefficients

noncomputable section
open Set Function Bundle
open scoped Manifold BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndJointNativeDirections
open Pro002Resume.OriginalEndJointRankOneCoefficients
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndJointNorm
universe u

/-- The literal four original joint end coefficients have exactly the
original rank-one CFC norm at every point on either far end. This is a
pointwise identity for the given native tensor, without a measurability or
native inverse-admission hypothesis. -/
theorem same_original_joint_end_coefficients_have_the_exact_native_metric_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool) (z₀ : Circle)
    (T : ASDAdjoint.CovariantTensor S.bundle 1)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥(Set.Ioi (1 : ℝ))) :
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
    let pos : ↥Completion.PositiveTime :=
      ⟨p.2.val, lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩
    let q := actualEndMap S.completion side (p.1,pos)
    ‖actualEndRankOneCoefficients S.bundle side (ν : ℝ) z₀ T (p.1,pos)‖ =
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 1)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (T q)‖ := by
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
  let pos : ↥Completion.PositiveTime :=
    ⟨p.2.val, lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩
  let q := actualEndMap S.completion side (p.1,pos)
  let pe : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime := (p.1.val,pos)
  have hp : ASDGeometry.openEndMap (K := K) (d := disk) side pe ∉
      Set.range (Completion.surfaceMap disk) :=
    actual_boundary_cylinder_is_off_surface S.completion side (p.1,pos)
  have ht : 1 < pe.2.val := p.2.property
  obtain ⟨R, hTime, hSpatial, hInverse, hNorm⟩ :=
    OriginalASDRegularSourcePRO002NativeEndRankOneMetricNorm.same_original_rank_one_end_read_preserves_its_exact_metric_norm
      S hGeom hν side pe ht hp
  have hCoords :
      FixedCone.fiberCoordinates (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀
        (ASDGeometry.endBoundaryPoint S.completion side pe hp) (R (T q)) =
      actualEndRankOneCoefficients S.bundle side (ν : ℝ) z₀ T (p.1,pos) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hTime (T q)
    · exact hSpatial (T q) (SphereIntegration.patchedConeFrame
        (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀ p.1 0)
    · exact hSpatial (T q) (SphereIntegration.patchedConeFrame
        (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀ p.1 1)
    · exact hSpatial (T q) (SphereIntegration.patchedConeFrame
        (ASDGeometry.endKnot (K := K) side) (ν : ℝ) z₀ p.1 2)
  exact (congrArg norm hCoords).symm.trans (hNorm (T q) z₀).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndJointNorm
