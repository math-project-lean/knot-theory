import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

noncomputable section
open Set Function Bundle Manifold
open scoped Manifold BigOperators ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open private pointTensorOfReadout readout_pointTensor pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace Pro002V004.OriginalEndNativeCoordinateRead
universe u

/-- The actual full end frame gives an isometric linear read of every original
CFC tensor slot. Its columns are the original physical tensor components;
the inverse CFC readout only reconstructs that same tensor at that same point. -/
theorem same_actual_end_frame_reads_every_original_tensor_slot_isometrically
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
    let color := fun v : ASDAdjoint.Fiber S.bundle q =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear S.bundle side q v)
    ∀ r : ℕ,
      let Code := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension r)
      let EndRead := PiLp 2 (fun _ : Fin r → Fin 4 => SU2HilbertTrace.HilbertSU2)
      ∃ read : Code →ₗᵢ[ℝ] EndRead,
        (∀ a : ContinuousMultilinearMap ℝ
          (fun _ : Fin r => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q),
          read (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun σ : Fin r → Fin 4 => color (a (fun j => frame (σ j))))) ∧
        (∀ v : Code, ∀ σ : Fin r → Fin 4, ‖read v σ‖ ≤ ‖v‖) := by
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
  intro _P q frame color r Code EndRead
  let A := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q r
  obtain ⟨C,hC,_hInv,_hValue⟩ :=
    OriginalASDRegularSourcePRO002NativeEndFiberRead.same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
      S side p hp
  let L : Code →ₗ[ℝ] EndRead :=
    { toFun := fun v => WithLp.toLp 2 (fun σ : Fin r → Fin 4 => C (A v (fun j => frame (σ j))))
      map_add' := by
        intro v w
        apply PiLp.ext
        intro σ
        change C (A (v+w) (fun j => frame (σ j))) =
          C (A v (fun j => frame (σ j))) + C (A w (fun j => frame (σ j)))
        rw [map_add,ContinuousMultilinearMap.add_apply,map_add]
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro σ
        change C (A (c • v) (fun j => frame (σ j))) = c • C (A v (fun j => frame (σ j)))
        rw [map_smul,ContinuousMultilinearMap.smul_apply,map_smul] }
  have hReadout (v : Code) :
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric
        q ASDDomains.coefficientBasis (A v) = v :=
    readout_pointTensor S.bundle S.adjoint S.metricData.metric q r v
  have hNorm (v : Code) : ‖L v‖ = ‖v‖ := by
    have hEnergy := (same_original_all_rank_end_frame_has_exact_native_energy_and_component_bounds
      S hGeom hν side p ht hp z₀ r (A v)).1
    rw [hReadout] at hEnergy
    have hSq : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      change (∑ σ : Fin r → Fin 4, ‖C (A v (fun j => frame (σ j)))‖ ^ 2) = _
      simp only [C.norm_map]
      exact hEnergy.symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  let read : Code →ₗᵢ[ℝ] EndRead := { toLinearMap := L, norm_map' := hNorm }
  refine ⟨read,?_,?_⟩
  · intro a
    have hInverse : A (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis a) = a :=
      pointTensor_readout S.bundle S.adjoint S.metricData.metric q r a
    apply PiLp.ext
    intro σ
    change C (A (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis a) (fun j => frame (σ j))) =
        color (a (fun j => frame (σ j)))
    rw [hInverse]
    exact hC _
  · intro v σ
    exact (PiLp.norm_apply_le (read v) σ).trans (le_of_eq (read.norm_map v))

end Pro002V004.OriginalEndNativeCoordinateRead
