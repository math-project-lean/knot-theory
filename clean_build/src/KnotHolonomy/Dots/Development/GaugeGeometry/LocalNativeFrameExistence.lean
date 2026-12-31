import KnotHolonomy.Dots.Development.GaugeGeometry.OpenDomainNativeFrame
import KnotHolonomy.Dots.Development.FlatCorrespondence.RadialFrameRegularity

/-!
# Genuine local native frame existence for the original flat form

The frame is supplied by the sealed radial Volterra construction, parameter
derivative, curvature cancellation and smooth bootstrap. It lives on the actual
open-ball submanifold and solves the native faithful connection equation for the
literal inclusion pullback of the original form. This is local existence, not a
global frame or a global bundle-triviality theorem.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace Set Metric
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every genuinely smooth flat su2-valued coordinate form admits a genuine
smooth full-SU2 native parallel frame on a smaller actual open ball. Both the
native matrix PDE and actual inverse gauge trivialization are conclusions. -/
theorem exists_local_smooth_SU2_nativeFrame
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W)
    (hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2)
    (hflat : ∀ y ∈ W, ∀ u v : E, matrixFormCurvature A y u v = 0)
    {a : E} (ha : a ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ W ∧
      let S : Opens E := ⟨ball a r, isOpen_ball⟩
      ∃ g : S → SU2,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞ (fun x => (g x : Matrix2)) ∧
        (∀ x v, mvfderiv 𝓘(ℝ, E) (fun y : S => (g y : Matrix2)) x v =
          -(openDomainForm S A x v * (g x : Matrix2))) ∧
        (∀ (c : FundamentalFiber) (x : S) (v : TangentSpace 𝓘(ℝ, E) x),
          nativeFundamentalConnection 𝓘(ℝ, E) (openDomainForm S A)
            (fun y => fundamentalAction (g y) c) x v = 0) ∧
        manifoldGaugeTransform 𝓘(ℝ, E) (openDomainForm S A) (fun y => (g y)⁻¹) = 0 := by
  obtain ⟨r, hr, hrW, U, hU, hSU, hPDE⟩ :=
    exists_local_smooth_SU2_parallel_matrixFrame A hW hA hsu hflat ha
  let S : Opens E := ⟨ball a r, isOpen_ball⟩
  refine ⟨r, hr, hrW, openDomainSU2Frame S U hSU,
    openDomainSU2Frame_contMDiff S U hSU hU, ?_, ?_, ?_⟩
  · exact openDomainSU2Frame_mvfderiv S A U hSU hU hPDE
  · exact openDomainSU2Frame_nativeParallel S A U hSU hU hPDE
  · exact openDomainSU2Frame_inverseGauge S A U hSU hU hPDE

/-- In finite-dimensional coordinates the same actual local original-A
connection has the proved native C∞ predicate, derived from the constructed frame. -/
theorem exists_local_nativeFundamentalConnection_contMDiff [FiniteDimensional ℝ E]
    (A : E → E →L[ℝ] Matrix2) {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ ∞ A W)
    (hsu : ∀ y ∈ W, ∀ v : E, A y v ∈ su2)
    (hflat : ∀ y ∈ W, ∀ u v : E, matrixFormCurvature A y u v = 0)
    {a : E} (ha : a ∈ W) :
    ∃ r : ℝ, 0 < r ∧ ball a r ⊆ W ∧
      CovariantDerivative.ContMDiffCovariantDerivative
        (nativeFundamentalConnection 𝓘(ℝ, E) (openDomainForm ⟨ball a r, isOpen_ball⟩ A)) ∞ := by
  obtain ⟨r, hr, hrW, U, hU, hSU, hPDE⟩ :=
    exists_local_smooth_SU2_parallel_matrixFrame A hW hA hsu hflat ha
  exact ⟨r, hr, hrW, nativeFundamentalConnection_openDomain_contMDiff_of_parallelFrame
    ⟨ball a r, isOpen_ball⟩ A U hSU hU hPDE⟩

end KnotHolonomy.Dots.Development.GaugeGeometry
