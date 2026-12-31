import KnotHolonomy.Dots.Development.GaugeGeometry.NativeComplementCurvature
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Genuine vector-field chart naturality for the native connection

The vector fields are actual dependent sections of the existing tangent bundle.
Their coordinate realization uses Mathlib's actual chart pullback. All germ and
regularity statements are proved on the genuine chart target, not assumed for
an artificial global inverse-chart extension.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise Topology
open Bundle Manifold Function Filter Set
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

section General
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The native derivative along an actual smooth dependent vector field is
an actual smooth section, proved from tangent-bundle evaluation smoothness. -/
theorem nativeAdjointConnection_along_contMDiff
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (σ : M → su2) (hσ : ContMDiff I 𝓘(ℝ, su2) ∞ σ)
    (X : (q : M) → TangentSpace I q)
    (hX : ContMDiff I I.tangent ∞ (fun q => (X q : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ, su2) ∞ (fun q => nativeAdjointConnection I A hA σ q (X q)) := by
  have h := (nativeAdjointConnection_evaluation_contMDiff I A hA hreg σ hσ).comp hX
  convert h using 1
  funext q
  rfl
end General

/-- Actual native coordinate differentiation depends only on the section's
germ. This does not impose differentiability on arbitrary totalized sections. -/
theorem coordinateNativeDerivative_congr_of_eventuallyEq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E →L[ℝ] Matrix2) (hA : ∀ p u, A p u ∈ su2)
    {σ τ : E → su2} {p : E} (h : σ =ᶠ[𝓝 p] τ) (u : E) :
    coordinateNativeDerivative A hA σ p u = coordinateNativeDerivative A hA τ p u := by
  simp only [coordinateNativeDerivative_apply]
  rw [h.fderiv_eq, h.eq_of_nhds]

/-- The actual chart-native connection acts only on the section germ. -/
theorem complementChartNativeDerivative_congr_of_eventuallyEq (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (p : Complement K) {Φ Ψ : ComplementCoordinates → su2} {x : ComplementCoordinates}
    (h : Φ =ᶠ[𝓝 x] Ψ) (u : ComplementCoordinates) :
    complementChartNativeDerivative K A hA p Φ x u = complementChartNativeDerivative K A hA p Ψ x u :=
  coordinateNativeDerivative_congr_of_eventuallyEq _ _ h u

/-- Literal Mathlib pullback of an actual complement vector field to the
actual centered chart, with the canonical vector-space tangent conversion. -/
def complementNativeChartField (K : Representative) (p : Complement K)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q) :
    ComplementCoordinates → ComplementCoordinates := fun x =>
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
    (VectorField.mpullbackWithin 𝓘(ℝ, ComplementCoordinates) (𝓡 3)
      (extChartAt (𝓡 3) p).symm X (range (𝓡 3)) x)

/-- Its actual center value is exactly the existing chart velocity of the
original tangent value. No independent coordinate vector is supplied. -/
theorem complementNativeChartField_center (K : Representative) (p : Complement K)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q) :
    complementNativeChartField K p X (extChartAt (𝓡 3) p p) = chartVelocity K p p (X p) := by
  simp only [complementNativeChartField, VectorField.mpullbackWithin_apply,
    mfderivWithin_range_extChartAt_symm, ContinuousLinearMap.inverse_id,
    chartVelocity, mvfderiv, mfderiv_extChartAt_self,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  change (X ((extChartAt (𝓡 3) p).symm (extChartAt (𝓡 3) p p)) : ComplementCoordinates) = (X p : ComplementCoordinates)
  exact congrArg (fun q => (show ComplementCoordinates from X q)) (extChartAt_to_inv (I := 𝓡 3) p)

/-- Genuine local C¹ chart regularity of an actual smooth dependent vector
field follows from native pullback regularity and the true open chart target. -/
theorem complementNativeChartField_contDiffAt_one (K : Representative) (p : Complement K)
    (X : (q : Complement K) → TangentSpace (𝓡 3) q)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (X q : TangentBundle (𝓡 3) (Complement K)))) :
    ContDiffAt ℝ 1 (complementNativeChartField K p X) (extChartAt (𝓡 3) p p) := by
  have h := VectorField.contMDiffWithinAt_mpullbackWithin_extChartAt_symm
    (I := 𝓡 3) (n := ∞) (s := (univ : Set (Complement K)))
    (((hX p).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contMDiffWithinAt)
    (uniqueMDiffOn_univ (I := 𝓡 3)) (mem_univ p) (by simp)
  simp only [preimage_univ, inter_univ] at h
  have ht := h.contMDiffAt ((isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds (mem_extChartAt_target p))
  have hc := (contMDiffAt_vectorSpace_iff_contDiffAt).mp ht
  exact hc

/-- The coordinate realization of the native derivative along an actual
vector field agrees on the genuine chart target with its original value. -/
theorem complementChartNativeDerivative_along (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (σ : Complement K → su2) (hσ : MDifferentiable (𝓡 3) 𝓘(ℝ, su2) σ)
    (p : Complement K) (X : (q : Complement K) → TangentSpace (𝓡 3) q)
    {x : ComplementCoordinates} (hx : x ∈ (extChartAt (𝓡 3) p).target) :
    complementChartNativeDerivative K A hA p (fun y => σ ((extChartAt (𝓡 3) p).symm y)) x
        (complementNativeChartField K p X x) =
      nativeAdjointConnection (𝓡 3) A hA σ ((extChartAt (𝓡 3) p).symm x)
        (X ((extChartAt (𝓡 3) p).symm x)) := by
  have hf := (complementChartInverse_contMDiffAt K p hx).mdifferentiableAt (by simp)
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hx
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hi
  have h := coordinateNativeDerivative_pullback_section (𝓡 3) A hA
    (extChartAt (𝓡 3) p).symm σ x (complementNativeChartField K p X x) hf (hσ _)
  have hc : (mfderiv 𝓘(ℝ, ComplementCoordinates) (𝓡 3) (extChartAt (𝓡 3) p).symm x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (complementNativeChartField K p X x)) =
      X ((extChartAt (𝓡 3) p).symm x) := by
    simp only [complementNativeChartField, ContinuousLinearEquiv.symm_apply_apply,
      VectorField.mpullbackWithin_apply, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    exact (hi.inverse_apply_eq.mp rfl).symm
  rw [hc] at h
  exact h

/-- Native along-field compatibility is a genuine neighborhood germ at the
chart center; the subsequent native derivative therefore sees the same section. -/
theorem complementChartNativeDerivative_along_eventuallyEq (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ q u, A q u ∈ su2)
    (σ : Complement K → su2) (hσ : MDifferentiable (𝓡 3) 𝓘(ℝ, su2) σ)
    (p : Complement K) (X : (q : Complement K) → TangentSpace (𝓡 3) q) :
    (fun x => complementChartNativeDerivative K A hA p
      (fun y => σ ((extChartAt (𝓡 3) p).symm y)) x (complementNativeChartField K p X x)) =ᶠ[𝓝 (extChartAt (𝓡 3) p p)]
    (fun x => nativeAdjointConnection (𝓡 3) A hA σ ((extChartAt (𝓡 3) p).symm x)
      (X ((extChartAt (𝓡 3) p).symm x))) := by
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 3) p).mem_nhds (mem_extChartAt_target p)] with x hx
  exact complementChartNativeDerivative_along K A hA σ hσ p X hx

end KnotHolonomy.Dots.Development.GaugeGeometry
