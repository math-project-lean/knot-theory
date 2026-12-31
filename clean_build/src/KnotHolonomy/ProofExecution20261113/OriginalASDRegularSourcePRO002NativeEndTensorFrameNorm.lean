import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualSmoothMetricFrameNorm

noncomputable section
open Set Function Bundle
open scoped Manifold BigOperators ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
universe u

/-- At every order and on both original ends, the native CFC norm is the
exact finite energy in the actual original product frame. In particular
every actual frame component is bounded by that same native norm. The
statement is pointwise and assumes neither measurable preferred frames
nor native admission of an inverse output. -/
theorem same_original_all_rank_end_frame_has_exact_native_energy_and_component_bounds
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
    ∀ (r : ℕ) (a : ContinuousMultilinearMap ℝ
      (fun _ : Fin r => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q)),
      let read := CFCMetricReadout.originalTensorReadout
        (V := ASDAdjoint.Fiber S.bundle) (p := r) ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a
      ‖read‖ ^ 2 = ∑ σ : Fin r → Fin 4, ‖a (fun j => frame (σ j))‖ ^ 2 ∧
      ∀ σ : Fin r → Fin 4, ‖a (fun j => frame (σ j))‖ ≤ ‖read‖ := by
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
  intro _P q frame r a read
  have hFrame := same_original_full_end_frame_is_orthonormal S hGeom hν side p ht hp z₀
  have hEnergy : ‖read‖ ^ 2 =
      ∑ σ : Fin r → Fin 4, ‖a (fun j => frame (σ j))‖ ^ 2 :=
    OriginalASDRegularSourcePRO002ActualSmoothMetricFrameNorm.original_smooth_tensor_readout_norm_is_the_same_actual_frame_sum
      (V := ASDAdjoint.Fiber S.bundle) (p := r) ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis frame hFrame a
  refine ⟨hEnergy,?_⟩
  intro σ
  have hSingle : ‖a (fun j => frame (σ j))‖ ^ 2 ≤
      ∑ τ : Fin r → Fin 4, ‖a (fun j => frame (τ j))‖ ^ 2 :=
    Finset.single_le_sum (fun τ _ => sq_nonneg ‖a (fun j => frame (τ j))‖)
      (Finset.mem_univ σ)
  rw [← hEnergy] at hSingle
  nlinarith [norm_nonneg (a (fun j => frame (σ j))),norm_nonneg read]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
