import Pro002V004.OriginalEndNativeCoordinateRead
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

open Pro002V004.OriginalEndNativeCoordinateRead

namespace Pro002V004.OriginalEndNativeCoordinateInverse
universe u

/-- Every actual end tensor coordinate array has its literal inverse in the
same native CFC slot. The inverse is the finite sum of the actual metric-dual
columns and the canonical inverse of the same original end color. -/
theorem same_actual_end_frame_has_its_literal_all_rank_native_inverse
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
    ∀ r : ℕ,
      let Code := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension r)
      let EndRead := PiLp 2 (fun _ : Fin r → Fin 4 => SU2HilbertTrace.HilbertSU2)
      let dual := fun (σ : Fin r → Fin 4) (c : SU2HilbertTrace.HilbertSU2) =>
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin r) (color.inverse c)).compContinuousLinearMap
          (fun j => S.metricData.metric.tensor q (frame (σ j)))
      ∃ read : Code ≃ₗᵢ[ℝ] EndRead,
        (∀ a : ContinuousMultilinearMap ℝ
          (fun _ : Fin r => EuclideanSpace ℝ (Fin 4)) (ASDAdjoint.Fiber S.bundle q),
          read (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis a) =
          WithLp.toLp 2 (fun σ : Fin r → Fin 4 => color (a (fun j => frame (σ j))))) ∧
        (∀ z : EndRead,
          read.symm z = CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric q ASDDomains.coefficientBasis
              (∑ σ : Fin r → Fin 4, dual σ (z σ))) := by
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
  intro _P q frame I color r Code EndRead dual
  obtain ⟨R,hR,_hBound⟩ :=
    same_actual_end_frame_reads_every_original_tensor_slot_isometrically
      S hGeom hν side p ht hp z₀ r
  obtain ⟨C,hC,_hInv,_hValue⟩ :=
    OriginalASDRegularSourcePRO002NativeEndFiberRead.same_original_end_fiber_coefficient_has_its_actual_isometric_inverse
      S side p hp
  have hColor : color = C.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext v
    exact (hC v).symm
  have hInverse (c : SU2HilbertTrace.HilbertSU2) : color (color.inverse c) = c := by
    rw [hColor,ContinuousLinearMap.inverse_equiv]
    exact C.apply_symm_apply c
  have hPair (i j : Fin 4) :
      S.metricData.metric.tensor q (frame i) (frame j) = if i = j then 1 else 0 :=
    same_original_full_end_frame_is_orthonormal S hGeom hν side p ht hp z₀ i j
  have hKronecker (σ τ : Fin r → Fin 4) (c : SU2HilbertTrace.HilbertSU2) :
      color (dual σ c (fun j => frame (τ j))) = if σ = τ then c else 0 := by
    change color ((∏ j, S.metricData.metric.tensor q (frame (σ j)) (frame (τ j))) •
      color.inverse c) = _
    rw [map_smul,hInverse]
    by_cases hστ : σ = τ
    · subst τ
      simp only [hPair,ite_true,Finset.prod_const_one,one_smul]
    · rw [if_neg hστ]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hστ
      have hZero : (∏ j, S.metricData.metric.tensor q (frame (σ j)) (frame (τ j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hPair,if_neg hj])
      rw [hZero,zero_smul]
  have hSynthesis (z : EndRead) :
      R (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
          (∑ σ : Fin r → Fin 4, dual σ (z σ))) = z := by
    rw [hR]
    apply PiLp.ext
    intro τ
    change color ((∑ σ : Fin r → Fin 4, dual σ (z σ)) (fun j => frame (τ j))) = z τ
    simp only [ContinuousMultilinearMap.sum_apply,map_sum,hKronecker]
    simp
  have hSurjective : Function.Surjective R := by
    intro z
    exact ⟨CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis
        (∑ σ : Fin r → Fin 4, dual σ (z σ)),hSynthesis z⟩
  let read : Code ≃ₗᵢ[ℝ] EndRead := LinearIsometryEquiv.ofSurjective R hSurjective
  refine ⟨read,hR,?_⟩
  intro z
  apply read.injective
  rw [read.apply_symm_apply]
  exact (hSynthesis z).symm

end Pro002V004.OriginalEndNativeCoordinateInverse
