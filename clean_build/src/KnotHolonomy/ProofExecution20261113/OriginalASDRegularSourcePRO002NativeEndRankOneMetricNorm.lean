import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualSmoothMetricFrameNorm
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section
open Set Function Bundle
open scoped Manifold BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndRankOneMetricNorm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
universe u

/-- The same full original rank-one end tensor, with its exact read and
inverse, has exactly the original CFC norm in the same boundary Hilbert
coordinates. This is pointwise; no native inverse admission is claimed. -/
theorem same_original_rank_one_end_read_preserves_its_exact_metric_norm
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hν : 0 < (ν : ℝ)) (side : Bool)
    (p : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (K := K) (d := disk) side p ∉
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
    let q := ASDGeometry.endPoint S.completion side p hp
    let I := AdjointModelIdentification.modelIdentification.val
    let L := originalActualAdjointEndCoefficientLinear S.bundle side q
    let V := EuclideanSpace ℝ (Fin 4)
    let F := ASDAdjoint.Fiber S.bundle q
    let A1 := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) F
    let Kb := ASDGeometry.endKnot (K := K) side
    let b := ASDGeometry.endBoundaryPoint S.completion side p hp
    ∃ R : A1 ≃L[ℝ] FixedCone.ExtendedFiber Kb b,
      (∀ a, (R a).1 = I (L (a (fun _ =>
        ASDGeometry.endVector S.completion side p hp (0,1))))) ∧
      (∀ a v, (R a).2 v = I (L (a (fun _ =>
        ASDGeometry.endVector S.completion side p hp (v,0))))) ∧
      (∀ c u, I (L ((R.symm c) (fun _ =>
        ASDGeometry.endVector S.completion side p hp u))) = u.2 • c.1 + c.2 u.1) ∧
      (∀ (a : A1) (z₀ : Circle),
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 1) ASDAdjoint.AdjointModel S.metricData.metric
          q ASDDomains.coefficientBasis a‖ =
        ‖FixedCone.fiberCoordinates Kb (ν : ℝ) z₀ b (R a)‖) := by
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
  let I := AdjointModelIdentification.modelIdentification.val
  let L := originalActualAdjointEndCoefficientLinear S.bundle side q
  let Kb := ASDGeometry.endKnot (K := K) side
  let b := ASDGeometry.endBoundaryPoint S.completion side p hp
  obtain ⟨R, hTime, hSpatial, hInverse, _, _⟩ :=
    OriginalASDRegularSourcePRO002NativeEndBoundaryRankOneRead.same_original_full_end_tensor_has_its_boundary_extended_fiber_read
      S hν side p hp
  obtain ⟨C, hC, _, _⟩ :=
    OriginalASDRegularSourcePRO002NativeEndFiberRead.same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
      S side p hp
  refine ⟨R, hTime, hSpatial, hInverse, ?_⟩
  intro a z₀
  let frame := actualEndMetricFrame S side p hp z₀
  have hFrame := same_original_full_end_frame_is_orthonormal S hGeom hν side p ht hp z₀
  have hNative :
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 1) ASDAdjoint.AdjointModel S.metricData.metric
        q ASDDomains.coefficientBasis a‖ ^ 2 =
      ∑ i : Fin 4, ‖a (fun _ => frame i)‖ ^ 2 := by
    calc
      _ = ∑ v : Fin 1 → Fin 4, ‖a (fun j => frame (v j))‖ ^ 2 :=
        OriginalASDRegularSourcePRO002ActualSmoothMetricFrameNorm.original_smooth_tensor_readout_norm_is_the_same_actual_frame_sum
          (V := ASDAdjoint.Fiber S.bundle) (p := 1)
          ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis frame hFrame a
      _ = _ := by
        apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
        intro v
        apply congrArg (fun w => ‖a w‖ ^ 2)
        funext j
        fin_cases j
        rfl
  have hCoords : FixedCone.fiberCoordinates Kb (ν : ℝ) z₀ b (R a) =
      WithLp.toLp 2 (fun i : Fin 4 => C (a (fun _ => frame i))) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change (R a).1 = C (a (fun _ => ASDGeometry.endVector S.completion side p hp (0,1)))
      exact (hTime a).trans (hC _).symm
    · change (R a).2 (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ b 0) =
        C (a (fun _ => ASDGeometry.endVector S.completion side p hp
          (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ b 0,0)))
      exact (hSpatial a _).trans (hC _).symm
    · change (R a).2 (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ b 1) =
        C (a (fun _ => ASDGeometry.endVector S.completion side p hp
          (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ b 1,0)))
      exact (hSpatial a _).trans (hC _).symm
    · change (R a).2 (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ b 2) =
        C (a (fun _ => ASDGeometry.endVector S.completion side p hp
          (SphereIntegration.patchedConeFrame Kb (ν : ℝ) z₀ b 2,0)))
      exact (hSpatial a _).trans (hC _).symm
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hNative, hCoords, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.toLp_apply, C.norm_map]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndRankOneMetricNorm
