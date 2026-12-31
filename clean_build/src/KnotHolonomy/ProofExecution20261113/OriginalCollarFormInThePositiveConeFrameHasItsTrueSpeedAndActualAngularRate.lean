import KnotHolonomy.Dots.Development.SphereIntegration.ConeCurlGreenIntegral
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeSmoothScalarProduct
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeOneFormInner
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeHodge
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission
import KnotHolonomy.FullContracts20261013.FloerConstruction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone GaugeGeometry ReferenceConnection
open ManifoldConnections SU2HilbertTrace SU2OneForm BoundaryTransport
open scoped _root_.Topology ContDiff Manifold InnerProductSpace Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option maxRecDepth 9000
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Unknotting.DiagramEquivalence.DiagramReparametrization
open NormalCone

namespace KnotHolonomy.ProofExecution20261113.OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate

private theorem tube_surjective (K : Representative) (x : nativeTubeSourceOpen K) :
    Surjective (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x) := by
  intro v
  have hp := nativeTubeParam_mem_puncturedTube K x
  have he : tubeInverse K ∘ nativeTubeParam K = (fun y : nativeTubeSourceOpen K => (y : Source)) :=
    funext (tubeInverse_nativeTubeParam K)
  have hc := mfderiv_comp x
    ((tubeInverse_contMDiffAt K hp).mdifferentiableAt (by simp))
    ((nativeTubeParam_contMDiff K x).mdifferentiableAt (by simp))
  rw [he] at hc
  obtain ⟨u, hu⟩ := (nativeTubeSourceDerivativeEquiv K x).surjective
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x) v)
  refine ⟨u, tubeInverse_mfderiv_injective K hp ?_⟩
  have ha := congrArg (fun L : TangentSpace sourceModel x →L[ℝ] TangentSpace sourceModel (x : Source) =>
    L u) hc
  change nativeTubeSourceDerivativeEquiv K x u =
    mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x u) at ha
  exact ha.symm.trans hu

theorem the_whole_native_collar_is_diagonal_and_its_genuine_positive_cone_frame_keeps_both_speed_and_angular_rate :
  ∀ (K : Representative) (ν : ℝ) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (freq : ℝ) (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (R : ℝ), NativeCollarNormalForm K A freq β R →
    ∀ (x : nativeTubeSourceOpen K), ‖x.1.2‖ < R →
    let p := nativeTubeParam K x
    let e := nativeTubeConeFrame K ν x
    let c := β x.1.1 (angularDirection x.1.1)
    (∀ v, ∃ z : ℝ, A p v = z • KnotHolonomy.Analysis.SU2AngularConnection.H) ∧
    A p (e 0) = (c / tubeLongitudinalSpeed K x.1.1) • KnotHolonomy.Analysis.SU2AngularConnection.H ∧
    A p (e 1) = 0 ∧
    A p (e 2) = (-freq * (ν / ‖x.1.2‖)) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  intro K ν A freq β R hA x hx p e c
  let H₀ := KnotHolonomy.Analysis.SU2AngularConnection.H
  have hf (i : Fin 3) :
      A p (e i) =
        (-freq * thetaForm x.1.2 (tubeConeSourceFrame K ν (x : Source) i).2 +
          β x.1.1 (tubeConeSourceFrame K ν (x : Source) i).1) • H₀ := by
    have hh := hA x hx (nativeTubeSourceConeFrame K ν x i)
    rw [sourceAngularForm_eq_normalTheta, ← add_smul] at hh
    unfold nativeTubeSourceConeFrame at hh
    rw [ContinuousLinearEquiv.apply_symm_apply] at hh
    exact (nativeTubeOneFormPullback_frame K ν A x i).symm.trans hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨u, hu⟩ := tube_surjective K x v
    have hh := hA x hx u
    rw [← add_smul] at hh
    refine ⟨-freq * sourceAngularForm (x : Source) (nativeTubeSourceDerivativeEquiv K x u) +
      β x.1.1 (nativeTubeSourceDerivativeEquiv K x u).1, ?_⟩
    rw [← hu]
    exact hh
  · rw [hf]
    change (-freq * thetaForm x.1.2 0 +
      β x.1.1 ((tubeLongitudinalSpeed K x.1.1)⁻¹ • angularDirection x.1.1)) • H₀ =
      (c / tubeLongitudinalSpeed K x.1.1) • H₀
    rw [map_zero, mul_zero, zero_add, map_smul, smul_eq_mul, div_eq_inv_mul]
  · rw [hf]
    change (-freq * thetaForm x.1.2 (radialUnit x.1.2) + β x.1.1 0) • H₀ = 0
    simp [thetaForm_eq x.property.2]
  · rw [hf]
    change (-freq * thetaForm x.1.2 (coneAngularUnit ν x.1.2) + β x.1.1 0) • H₀ =
      (-freq * (ν / ‖x.1.2‖)) • H₀
    simp [thetaForm_eq x.property.2, coneAngularUnit, angularForm_angularUnit x.property.2,
      div_eq_mul_inv]

end KnotHolonomy.ProofExecution20261113.OriginalCollarFormInThePositiveConeFrameHasItsTrueSpeedAndActualAngularRate
