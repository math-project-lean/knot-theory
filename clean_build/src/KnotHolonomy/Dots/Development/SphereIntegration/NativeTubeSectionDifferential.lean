import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeFrameMetric
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection

/-! Literal vector-valued derivative transport and original-A gauge row in the true-speed tube frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact native derivative of a source coefficient in the actual normalized tube frame. -/
theorem nativeTubeSection_mvfderiv_frame (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (f : Source → V)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, V) f (x : Source)) (i : Fin 3) :
    mvfderiv (𝓡 3) (fun p : Complement K => f (tubeInverse K p))
      (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) =
      mvfderiv sourceModel f (x : Source) (tubeConeSourceFrame K nu (x : Source) i) := by
  have hfx : MDifferentiableAt sourceModel 𝓘(ℝ, V) f (tubeInverse K (nativeTubeParam K x)) := by
    simpa only [tubeInverse_nativeTubeParam] using hf
  change mvfderiv (𝓡 3) (f ∘ tubeInverse K) (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) = _
  rw [mvfderiv_comp _ hfx
    ((tubeInverse_contMDiffAt K (nativeTubeParam_mem_puncturedTube K x)).mdifferentiableAt (by simp))]
  change mvfderiv sourceModel f (tubeInverse K (nativeTubeParam K x))
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x) (nativeTubeConeFrame K nu x i)) = _
  rw [nativeTubeConeFrame_inverse, tubeInverse_nativeTubeParam]

/-- The longitudinal principal derivative has the true positive speed reciprocal. -/
theorem nativeTubeSection_mvfderiv_longitude (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (f : Source → V)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, V) f (x : Source)) :
    mvfderiv (𝓡 3) (fun p : Complement K => f (tubeInverse K p))
      (nativeTubeParam K x) (nativeTubeConeFrame K nu x 0) =
      (tubeLongitudinalSpeed K x.1.1)⁻¹ • mvfderiv sourceModel f (x : Source)
        (DiagramReparametrization.angularDirection x.1.1, 0) := by
  rw [nativeTubeSection_mvfderiv_frame K nu x f hf]
  have he : tubeConeSourceFrame K nu (x : Source) 0 =
      (tubeLongitudinalSpeed K x.1.1)⁻¹ •
        (show TangentSpace sourceModel (x : Source) from (DiagramReparametrization.angularDirection x.1.1, 0)) := by
    apply Prod.ext
    · rfl
    · change (0 : E2) = _ • (0 : E2)
      rw [smul_zero]
  rw [he, map_smul]

theorem nativeTubeSection_mvfderiv_radial (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (f : Source → V)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, V) f (x : Source)) :
    mvfderiv (𝓡 3) (fun p : Complement K => f (tubeInverse K p))
      (nativeTubeParam K x) (nativeTubeConeFrame K nu x 1) =
      mvfderiv sourceModel f (x : Source) (0, NormalCone.radialUnit x.1.2) := by
  exact nativeTubeSection_mvfderiv_frame K nu x f hf 1

theorem nativeTubeSection_mvfderiv_angular (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (f : Source → V)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, V) f (x : Source)) :
    mvfderiv (𝓡 3) (fun p : Complement K => f (tubeInverse K p))
      (nativeTubeParam K x) (nativeTubeConeFrame K nu x 2) =
      mvfderiv sourceModel f (x : Source) (0, NormalCone.coneAngularUnit nu x.1.2) := by
  exact nativeTubeSection_mvfderiv_frame K nu x f hf 2

/-- The unchanged original connection contributes its exact actual frame coefficient. -/
theorem nativeTubeHilbertConnection_frame (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (x : nativeTubeSourceOpen K) (f : Source → HilbertSU2)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) f (x : Source)) (i : Fin 3) :
    hilbertNativeAdjointConnection (𝓡 3) A hA (fun p => f (tubeInverse K p))
      (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) =
      mvfderiv sourceModel f (x : Source) (tubeConeSourceFrame K nu (x : Source) i) +
        adjoint (tangentFormToSU2 (𝓡 3) A hA (nativeTubeParam K x)
          (nativeTubeConeFrame K nu x i)) (f (x : Source)) := by
  rw [hilbertNativeAdjointConnection_apply, nativeTubeSection_mvfderiv_frame K nu x f hf,
    tubeInverse_nativeTubeParam]

/-- Genuine bounded adjoint correction in the fixed Hilbert target, retaining the actual original matrix coefficient norm. -/
theorem nativeTubeHilbertConnection_lowerOrder_bound (K : Representative) (nu : ℝ)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (x : nativeTubeSourceOpen K) (f : Source → HilbertSU2)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, HilbertSU2) f (x : Source)) (i : Fin 3) :
    ‖hilbertNativeAdjointConnection (𝓡 3) A hA (fun p => f (tubeInverse K p))
        (nativeTubeParam K x) (nativeTubeConeFrame K nu x i) -
      mvfderiv sourceModel f (x : Source) (tubeConeSourceFrame K nu (x : Source) i)‖ ≤
      (2 * Real.sqrt 2 * ‖A (nativeTubeParam K x) (nativeTubeConeFrame K nu x i)‖) * ‖f (x : Source)‖ := by
  have h := hilbertNativeAdjointConnection_lowerOrder_bound (𝓡 3) A hA
    (fun p => f (tubeInverse K p)) (nativeTubeParam K x) (nativeTubeConeFrame K nu x i)
  simpa only [nativeTubeSection_mvfderiv_frame K nu x f hf, tubeInverse_nativeTubeParam] using h

end KnotHolonomy.Dots.Development.SphereIntegration
