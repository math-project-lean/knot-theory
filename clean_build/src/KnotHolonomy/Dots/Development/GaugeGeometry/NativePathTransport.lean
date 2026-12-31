import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConcrete
import KnotHolonomy.Dots.Development.GaugeGeometry.TransportUniqueness
import KnotHolonomy.Dots.Development.RepresentationDeformation.AdjointRepresentation

/-!
# Actual pathwise adjoint transport for the native connection

The actual manifold pullback is reused. Matrix SU2 parallel frames induce
parallel sections through the already constructed adjointLinear action.
Fundamental SU2 transport and its adjoint image remain separate: no recovery
of central SU2 data from the adjoint action is asserted. Native covariance on
arbitrary nondifferentiable sections is not claimed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Bundle Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.GaugeGeometry

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Transfer an actual real derivative from matrix inclusion back to existing
su2 via the proved bounded left inverse; no derivative on the subtype is assumed. -/
theorem su2_hasDerivAt_of_inclusion {σ : ℝ → su2} {dσ : su2} {t : ℝ}
    (hσ : HasDerivAt (fun s => (σ s : Matrix2)) (dσ : Matrix2) t) :
    HasDerivAt σ dσ t := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    SU2Coordinates.inclusion_injective
  have h := P.hasFDerivAt.comp_hasDerivAt t hσ
  have hf : (fun s => P (σ s : Matrix2)) = σ := funext (fun s => hP (σ s))
  have hd : P (dσ : Matrix2) = dσ := hP dσ
  simpa only [Function.comp_def, hf, hd] using h

/-- Actual differentiation of conjugation by an SU2 parallel frame produces
the adjoint parallel equation, with the same accepted connection sign. -/
theorem adjointLinear_hasDerivAt_parallel (U : ℝ → SU2) (B X : su2) (t : ℝ)
    (hU : HasDerivAt (fun s => (U s : Matrix2)) (-((B : Matrix2) * (U t : Matrix2))) t) :
    HasDerivAt (fun s => adjointLinear (U s) X) (-⁅B, adjointLinear (U t) X⁆) t := by
  apply su2_hasDerivAt_of_inclusion
  have hi := su2_parallelFrame_inverse_hasDerivAt U B.property hU
  have hm := matrix_hasDerivAt_mul (matrix_hasDerivAt_mul hU (hasDerivAt_const t (X : Matrix2))) hi
  apply hm.congr_deriv
  change (-((B : Matrix2) * (U t : Matrix2)) * X + (U t : Matrix2) * 0) *
      ((U t)⁻¹ : SU2) + ((U t : Matrix2) * X) * (((U t)⁻¹ : SU2) * B) =
    -((B : Matrix2) * ((U t : Matrix2) * X * ((U t)⁻¹ : SU2)) -
      ((U t : Matrix2) * X * ((U t)⁻¹ : SU2)) * B)
  noncomm_ring

/-- The inverse adjoint frame is an actual integrating factor for every
su2-valued solution of the adjoint equation. -/
theorem adjointLinear_integratingFactor_hasDerivAt_zero (U : ℝ → SU2)
    (σ : ℝ → su2) (B : su2) (t : ℝ)
    (hU : HasDerivAt (fun s => (U s : Matrix2)) (-((B : Matrix2) * (U t : Matrix2))) t)
    (hσ : HasDerivAt σ (-⁅B, σ t⁆) t) :
    HasDerivAt (fun s => adjointLinear ((U s)⁻¹) (σ s)) 0 t := by
  apply su2_hasDerivAt_of_inclusion
  have hi := su2_parallelFrame_inverse_hasDerivAt U B.property hU
  have hs := SU2Coordinates.inclusion.hasFDerivAt.comp_hasDerivAt t hσ
  have hm := matrix_hasDerivAt_mul (matrix_hasDerivAt_mul hi hs) hU
  simp only [adjointLinear_apply, inv_inv]
  apply hm.congr_deriv
  change ((((U t)⁻¹ : SU2) : Matrix2) * B * σ t +
      (((U t)⁻¹ : SU2) : Matrix2) * (-((B : Matrix2) * σ t - (σ t : Matrix2) * B))) *
      (U t : Matrix2) + ((((U t)⁻¹ : SU2) : Matrix2) * σ t) *
      (-((B : Matrix2) * (U t : Matrix2))) = 0
  noncomm_ring

/-- An actual identity-initial SU2 parallel frame uniquely determines every
differentiable su2-valued adjoint-parallel section from its initial value. -/
theorem adjointLinear_parallel_solution_formula (U : ℝ → SU2) (B : ℝ → su2)
    (σ : ℝ → su2)
    (hU : ∀ t, HasDerivAt (fun s => (U s : Matrix2))
      (-((B t : Matrix2) * (U t : Matrix2))) t)
    (hσ : Differentiable ℝ σ) (hODE : ∀ t, deriv σ t + ⁅B t, σ t⁆ = 0)
    (t₀ : ℝ) (hinit : U t₀ = 1) (t : ℝ) :
    σ t = adjointLinear (U t) (σ t₀) := by
  have hz : ∀ s, HasDerivAt (fun r => adjointLinear ((U r)⁻¹) (σ r)) 0 s := by
    intro s
    exact adjointLinear_integratingFactor_hasDerivAt_zero U σ (B s) s (hU s)
      ((hσ s).hasDerivAt.congr_deriv (eq_neg_of_add_eq_zero_left (hODE s)))
  have hc := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t t₀
  have hmul := congrArg (adjointLinear (U t)) hc
  have hcancel : adjointLinear (U t) (adjointLinear ((U t)⁻¹) (σ t)) = σ t := by
    change (adjointLinear (U t) * adjointLinear ((U t)⁻¹)) (σ t) = σ t
    rw [← adjointLinear_mul, mul_inv_cancel, adjointLinear_one]
    rfl
  simpa only [hcancel, hinit, inv_one, adjointLinear_one, Module.End.one_apply] using hmul

section Curves
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The actual tangent of a real manifold curve, with the canonical source
unit tangent conversion explicitly retained. -/
def realCurveTangent (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) I γ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)

/-- The native adjoint connection along an actual real curve, using the
already defined genuine manifold pullback of the one shared form. -/
def curveNativeAdjointConnection (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (γ : ℝ → M) :
    CovariantDerivative 𝓘(ℝ, ℝ) su2 (Bundle.Trivial ℝ su2) :=
  nativeAdjointConnection 𝓘(ℝ, ℝ) (manifoldPullback 𝓘(ℝ, ℝ) I A γ)
    (fun t u => manifoldPullback_mem_su2 𝓘(ℝ, ℝ) I A γ t u (hA (γ t)))

/-- The pulled-back native connection's unit-tangent evaluation is exactly
the real derivative plus the actual pulled-back Lie bracket coefficient. -/
theorem curveNativeAdjointConnection_apply (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (γ : ℝ → M) (σ : ℝ → su2) (t : ℝ) :
    curveNativeAdjointConnection I A hA γ σ t ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      deriv σ t + ⁅tangentFormToSU2 I A hA (γ t) (realCurveTangent I γ t), σ t⁆ := by
  rw [curveNativeAdjointConnection, nativeAdjointConnection_apply, mvfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv]
  rfl

/-- For an actually differentiable curve and section, the native pulled-back
connection agrees with the original native connection evaluated on the actual
curve tangent. This is not an equality on arbitrary totalized sections. -/
theorem curveNativeAdjointConnection_pullback_section (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (γ : ℝ → M) (σ : M → su2) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ (γ t)) :
    curveNativeAdjointConnection I A hA γ (fun s => σ (γ s)) t
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) =
      nativeAdjointConnection I A hA σ (γ t) (realCurveTangent I γ t) := by
  rw [curveNativeAdjointConnection_apply, nativeAdjointConnection_apply]
  congr 1
  have hc := congrArg
    (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] su2 =>
      L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) (mvfderiv_comp t hσ hγ)
  rw [mvfderiv_eq_fderiv] at hc
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv, realCurveTangent] using hc

/-- A genuine actual SU2 matrix parallel frame induces a parallel section
of the native pulled-back adjoint connection. Only its adjoint image is the
conclusion; the underlying SU2 transport is retained separately. -/
theorem curveNativeAdjointConnection_parallel (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (γ : ℝ → M) (U : ℝ → SU2) (X : su2) (t : ℝ)
    (hU : HasDerivAt (fun s => (U s : Matrix2))
      (-(A (γ t) (realCurveTangent I γ t) * (U t : Matrix2))) t) :
    curveNativeAdjointConnection I A hA γ (fun s => adjointLinear (U s) X) t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0 := by
  rw [curveNativeAdjointConnection_apply]
  have hd := adjointLinear_hasDerivAt_parallel U
    (tangentFormToSU2 I A hA (γ t) (realCurveTangent I γ t)) X t hU
  rw [hd.deriv]
  exact neg_add_cancel _

/-- Actual native parallel sections are uniquely the adjoint image of an
identity-initial fundamental SU2 parallel frame. -/
theorem curveNativeAdjointConnection_solution_formula (A : TangentMatrixForm I (M := M))
    (hA : ∀ x u, A x u ∈ su2) (γ : ℝ → M) (U : ℝ → SU2) (σ : ℝ → su2)
    (hU : ∀ t, HasDerivAt (fun s => (U s : Matrix2))
      (-(A (γ t) (realCurveTangent I γ t) * (U t : Matrix2))) t)
    (hσ : Differentiable ℝ σ)
    (hparallel : ∀ t, curveNativeAdjointConnection I A hA γ σ t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1) = 0)
    (t₀ : ℝ) (hinit : U t₀ = 1) (t : ℝ) :
    σ t = adjointLinear (U t) (σ t₀) := by
  apply adjointLinear_parallel_solution_formula U
    (fun s => tangentFormToSU2 I A hA (γ s) (realCurveTangent I γ s)) σ hU hσ
    (fun s => ?_) t₀ hinit t
  simpa only [curveNativeAdjointConnection_apply] using hparallel s

/-- For actual smooth curve and coefficient evaluation, the pulled-back
native connection has the separate genuine C∞ regularity predicate. -/
theorem curveNativeAdjointConnection_contMDiff [IsManifold I ∞ M]
    (A : TangentMatrixForm I (M := M)) (hA : ∀ x u, A x u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    CovariantDerivative.ContMDiffCovariantDerivative (curveNativeAdjointConnection I A hA γ) ∞ := by
  apply nativeAdjointConnection_contMDiff 𝓘(ℝ, ℝ)
  exact hreg.comp (hγ.contMDiff_tangentMap (m := ∞) (by simp))

end Curves
end KnotHolonomy.Dots.Development.GaugeGeometry
