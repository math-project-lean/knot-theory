import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002TargetFrameReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002Higher

noncomputable section
open Set Function Filter MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002Higher
open OriginalASDMeasuredPRO002TargetFrameReturn
open scoped Topology BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeTargetProjection
universe u

/-- Return the same two original native zero rows through the coefficient
projection of the already supplied target frame. Measurability is derived
from the exact supplied IY read. On that frame's actual range the return is
literal, and every input uses the same native target carrier and IY. -/
theorem same_native_zero_rows_return_through_the_same_published_target_frame
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let P := ASDGeometry.Complement S.completion
    let H := EuclideanSpace ℝ (Fin 12)
    let Y := Lp H 2 S.measure
    let V0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let V2 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0
    let NV := WithLp 2 (V0 × V2)
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (IY : Y ≃L[ℝ] TY) (targetFrame : P → H →ₗᵢ[ℝ] NV),
      (∀ f : Y, (fun q => WithLp.toLp 2
        ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
          (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
      ∀ (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
        (R0 : W →L[ℝ] originalNativeSobolevSubmodule S 0 0)
        (R2 : W →L[ℝ] originalNativeSobolevSubmodule S 2 0),
        let literal := fun w q => WithLp.toLp 2
          ((R0 w : ASDDomains.JetSpace S.measure 0 0) 0 q,
            (R2 w : ASDDomains.JetSpace S.measure 2 0) 0 q)
        let basis := EuclideanSpace.basisFun (Fin 12) ℝ
        ∃ R : W →L[ℝ] Y,
          (∀ w, (fun q => R w q) =ᵐ[S.measure]
            fun q => ∑ i, inner ℝ (targetFrame q (basis i)) (literal w q) • basis i) ∧
          (∀ w, (fun q => WithLp.toLp 2
            ((WithLp.ofLp (IY (R w) : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
              (WithLp.ofLp (IY (R w) : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
              =ᵐ[S.measure] fun q => targetFrame q (R w q)) ∧
          (∀ w, (∀ᵐ q ∂S.measure, literal w q ∈ Set.range (targetFrame q)) →
            (fun q => WithLp.toLp 2
              ((WithLp.ofLp (IY (R w) : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
                (WithLp.ofLp (IY (R w) : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
                =ᵐ[S.measure] literal w) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro P H Y V0 V2 NV TY IY targetFrame hIY W _ _ R0 R2 literal basis
  let X0 := originalNativeSobolevSubmodule S 0 0
  let X2 := originalNativeSobolevSubmodule S 2 0
  let J0 : W →L[ℝ] Lp V0 2 S.measure :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 j.val) 2 S.measure) 0).comp
          X0.subtypeL).comp R0
  let J2 : W →L[ℝ] Lp V2 2 S.measure :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun j : Fin 1 => Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 2 j.val) 2 S.measure) 0).comp
          X2.subtypeL).comp R2
  obtain ⟨J,hJ⟩ := same_two_L2_returns_have_the_literal_product_row S.measure J0 J2
  have hLiteral (w : W) : (fun q => J w q) =ᵐ[S.measure] literal w := hJ w
  have hColumns := original_target_frame_columns_are_aestronglyMeasurable
    S hGeom TY IY targetFrame hIY
  obtain ⟨R,hR,_hNorm,hRange⟩ := same_actual_target_frame_has_its_bounded_coefficient_return
    S.measure basis targetFrame (fun i => hColumns (basis i)) J
  refine ⟨R,?_,fun w => hIY (R w),?_⟩
  · intro w
    filter_upwards [hR w,hLiteral w] with q hq hj
    rw [hq,hj]
  · intro w hw
    have hRng : ∀ᵐ q ∂S.measure, J w q ∈ Set.range (targetFrame q) := by
      filter_upwards [hLiteral w,hw] with q hj hq
      rw [hj]
      exact hq
    exact (hIY (R w)).trans ((hRange w hRng).trans (hLiteral w))

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualNativeTargetProjection
