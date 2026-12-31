import Pro002V004.OriginalFiniteMeasuredFamilies
import Pro002Resume.OriginalEndSmoothMap
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndGivenRegionsMeasure
import Pro002V004.OriginalEndColorSmoothInverse
import Pro002Resume.OriginalEndRegionSmoothFrame
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Pro002V004.OriginalEndNativeCoordinateInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OpenTensorFrameReads
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

import Pro002V004.OriginalGivenEndRegionInverse
import Pro002V004.OriginalEndNativeDualColumns

/- V004 source unit: OriginalEndMeasuredNativeInverse -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDMeasuredPRO002OpenTensorFrameReads
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndRegionSmoothFrame
open Pro002V004.OriginalEndNativeDualColumns Pro002V004.OriginalEndNativeCoordinateInverse
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndMeasuredNativeInverse
universe u

/-- The actual inverse of every original end tensor coefficient array is
Borel for the same selected source frames. Constant inverse columns are
native smooth tensors on the original physical end, and their unchanged
CFC reads are measured by ActualSourceFrameReads. All ranks share this
construction and retain the pointwise linear isometric inverse. -/
theorem actual_source_frames_measure_every_same_end_native_inverse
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
      ∀ p : ℕ,
        let Code := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p)
        let EndRead := PiLp 2 (fun _ : Fin p → Fin 4 => SU2HilbertTrace.HilbertSU2)
        ∃ read : ∀ q : U, Code ≃ₗᵢ[ℝ] EndRead,
          (∀ (q : U) (T : ASDAdjoint.CovariantTensor S.bundle p),
            read q (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
              S.metricData.metric q.val ASDDomains.coefficientBasis (T q.val)) =
            WithLp.toLp 2 (fun σ : Fin p → Fin 4 =>
              color q.val (T q.val (fun j => W (σ j) q.val)))) ∧
          (∀ z : U → EndRead, Measurable z →
            Measurable (fun q => (read q).symm (z q))) ∧
          (∀ (q : U) (z : EndRead), ‖(read q).symm z‖ = ‖z‖) := by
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
  intro _P B I color U r hr hInv hFar W p Code EndRead
  obtain ⟨Θ,hTheta,hSmooth,hKronecker⟩ :=
    same_original_end_has_all_its_native_smooth_dual_tensor_columns
      S hGeom hν side z₀ U r hr hInv hFar
  have hAt (q : U) : ∃ read : Code ≃ₗᵢ[ℝ] EndRead,
      ∀ T : ASDAdjoint.CovariantTensor S.bundle p,
        read (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric q.val ASDDomains.coefficientBasis (T q.val)) =
        WithLp.toLp 2 (fun σ : Fin p → Fin 4 =>
          color q.val (T q.val (fun j => W (σ j) q.val))) := by
    obtain ⟨R,hR,_hInverse⟩ :=
      same_actual_end_frame_has_its_literal_all_rank_native_inverse S hGeom hν side
        ((r q).1.val,(r q).2) (hFar q)
        (actual_boundary_cylinder_is_off_surface S.completion side (r q)) z₀ p
    refine ⟨R,?_⟩
    intro T
    have h := hR (T (actualEndMap S.completion side (r q)))
    have hDirections (i : Fin 4) : W i q.val =
        actualEndMetricFrame S side ((r q).1.val,(r q).2)
          (actual_boundary_cylinder_is_off_surface S.completion side (r q)) z₀ i := by
      simp only [W, actualEndRegionDirection_value]
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    simp only [hDirections]
    change R (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (actualEndMap S.completion side (r q)) ASDDomains.coefficientBasis
        (T (actualEndMap S.completion side (r q)))) =
      WithLp.toLp 2 (fun σ : Fin p → Fin 4 =>
        color (actualEndMap S.completion side (r q))
          (T (actualEndMap S.completion side (r q)) (fun j =>
            actualEndMetricFrame S side ((r q).1.val,(r q).2)
              (actual_boundary_cylinder_is_off_surface S.completion side (r q)) z₀ (σ j)))) at h
    rw [hInv q] at h
    exact h
  choose read hRead using hAt
  let col (σ : Fin p → Fin 4) (c : SU2HilbertTrace.HilbertSU2) (q : U) : Code :=
    CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
      S.metricData.metric q.val ASDDomains.coefficientBasis (Θ p σ c q.val)
  have hColMeas (σ : Fin p → Fin 4) (c : SU2HilbertTrace.HilbertSU2) :
      Measurable (col σ c) :=
    actual_frames_measure_the_same_tensor_smooth_on_its_open_region S hFrame U p
      (Θ p σ c) (hSmooth p σ c)
  have hColRead (q : U) (σ : Fin p → Fin 4) (c : SU2HilbertTrace.HilbertSU2) :
      read q (col σ c q) = WithLp.toLp 2 (fun τ : Fin p → Fin 4 =>
        if σ = τ then c else 0) := by
    refine (hRead q (Θ p σ c)).trans ?_
    apply PiLp.ext
    intro τ
    exact hKronecker p σ τ c q
  have hSynthesis (q : U) (z : EndRead) :
      (read q).symm z = ∑ σ : Fin p → Fin 4, col σ (z σ) q := by
    apply (read q).injective
    rw [(read q).apply_symm_apply,map_sum]
    apply PiLp.ext
    intro τ
    change z τ = (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin p → Fin 4 => SU2HilbertTrace.HilbertSU2) τ)
        (∑ σ : Fin p → Fin 4, read q (col σ (z σ) q))
    rw [map_sum]
    simp only [hColRead,PiLp.proj_apply,PiLp.toLp_apply]
    simp
  have hConstant (z : EndRead) : Measurable (fun q : U => (read q).symm z) := by
    have hSum : Measurable (fun q : U => ∑ σ : Fin p → Fin 4, col σ (z σ) q) := by
      apply Finset.measurable_sum
      intro σ _
      exact hColMeas σ (z σ)
    have hFunction : (fun q : U => (read q).symm z) =
        (fun q : U => ∑ σ : Fin p → Fin 4, col σ (z σ) q) :=
      funext (fun q => hSynthesis q z)
    rw [hFunction]
    exact hSum
  refine ⟨read,hRead,?_,fun q => (read q).symm.norm_map⟩
  intro z hz
  exact measurable_linear_family_apply_of_constant_apply
    (fun q => (read q).symm.toContinuousLinearEquiv.toContinuousLinearMap) hConstant z hz

end Pro002V004.OriginalEndMeasuredNativeInverse

end -- noncomputable section for OriginalEndMeasuredNativeInverse
