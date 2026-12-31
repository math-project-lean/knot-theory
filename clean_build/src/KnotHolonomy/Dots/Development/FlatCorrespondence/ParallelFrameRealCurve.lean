import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameRealization
import KnotHolonomy.Dots.Development.GaugeGeometry.NativePathTransport
import Mathlib.Analysis.Convex.Contractible

/-!
# Actual global real-curve lift and matrix parallelism

A genuine continuous real curve lifts to the actual frame covering because the
real line is simply connected. The proved local realization theorem then gives
the true matrix ODE wherever that curve is differentiable. Restriction to [0,1]
is identified with the native continuous-path lift by genuine covering uniqueness.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hU : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))

/-- A real curve has a unique genuine covering lift through the actual identity frame. -/
theorem existsUnique_parallelFrameRealLift (γ : C(ℝ, M)) :
    ∃! s : C(ℝ, (parallelFrameCoverCore C A U hU hPDE).TotalSpace),
      s 0 = (parallelFrameIdentityPoint C A U hU hPDE (γ 0)).val ∧
      (parallelFrameCoverCore C A U hU hPDE).proj ∘ s = γ :=
  (parallelFrameCover_isCoveringMap C A U hU hPDE).existsUnique_continuousMap_lifts γ 0
    (parallelFrameIdentityPoint C A U hU hPDE (γ 0)).val rfl

/-- The actual chosen continuous lift, not an assumed ODE solution. -/
def parallelFrameRealLift (γ : C(ℝ, M)) : C(ℝ, (parallelFrameCoverCore C A U hU hPDE).TotalSpace) :=
  (existsUnique_parallelFrameRealLift C A U hU hPDE γ).exists.choose

@[simp] theorem parallelFrameRealLift_zero (γ : C(ℝ, M)) :
    parallelFrameRealLift C A U hU hPDE γ 0 =
      (parallelFrameIdentityPoint C A U hU hPDE (γ 0)).val :=
  (existsUnique_parallelFrameRealLift C A U hU hPDE γ).exists.choose_spec.1

@[simp] theorem parallelFrameRealLift_proj (γ : C(ℝ, M)) (t : ℝ) :
    (parallelFrameRealLift C A U hU hPDE γ t).proj = γ t :=
  congrFun (existsUnique_parallelFrameRealLift C A U hU hPDE γ).exists.choose_spec.2 t

/-- The realized actual full SU2 parallel frame along the supplied real curve. -/
def parallelFrameRealTransport (γ : C(ℝ, M)) (t : ℝ) : SU2 :=
  parallelFrameCoverValue C A U hU hPDE (parallelFrameRealLift C A U hU hPDE γ t)

@[simp] theorem parallelFrameRealTransport_zero (γ : C(ℝ, M)) :
    parallelFrameRealTransport C A U hU hPDE γ 0 = 1 := by
  rw [parallelFrameRealTransport, parallelFrameRealLift_zero, parallelFrameCoverValue_identityPoint]

/-- The supplied continuous real curve, restricted to its actual unit-interval path. -/
def frameRealCurvePath (γ : C(ℝ, M)) : Path (γ 0) (γ 1) where
  toFun t := γ t
  continuous_toFun := γ.continuous.comp continuous_subtype_val
  source' := rfl
  target' := rfl

/-- The real-line covering lift restricts to exactly the native path lift. -/
theorem parallelFrameRealLift_restrict (γ : C(ℝ, M)) :
    (fun t : I => parallelFrameRealLift C A U hU hPDE γ t) =
      discretePathLift (parallelFrameCoverCore C A U hU hPDE) (frameRealCurvePath γ)
        (U (C.indexAt (γ 0)) (γ 0))⁻¹ := by
  apply discretePathLift_unique (parallelFrameCoverCore C A U hU hPDE) (frameRealCurvePath γ)
  · exact (parallelFrameRealLift C A U hU hPDE γ).continuous.comp continuous_subtype_val
  · intro t
    exact parallelFrameRealLift_proj C A U hU hPDE γ t
  · exact parallelFrameRealLift_zero C A U hU hPDE γ

/-- The actual real-curve endpoint equals the full path-class transport normalization. -/
theorem parallelFrameRealTransport_one (γ : C(ℝ, M)) :
    parallelFrameRealTransport C A U hU hPDE γ 1 =
      parallelFrameTransport C A U hU hPDE ⟦frameRealCurvePath γ⟧ := by
  have he := congrFun (parallelFrameRealLift_restrict C A U hU hPDE γ) (1 : I)
  unfold parallelFrameRealTransport parallelFrameCoverValue
  rw [parallelFrameRealLift_proj]
  change U (C.indexAt (γ 1)) (γ 1) *
      discreteBundleValue (parallelFrameCoverCore C A U hU hPDE)
        (parallelFrameRealLift C A U hU hPDE γ (1 : ℝ)) = _
  change parallelFrameRealLift C A U hU hPDE γ (1 : ℝ) = _ at he
  rw [he]
  rfl

/-- The actual realized full SU2 frame satisfies the genuine matrix ODE along
every genuinely differentiable real curve, with the literal actual tangent. -/
theorem parallelFrameRealTransport_hasDerivAt (γ : C(ℝ, M)) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
    HasDerivAt (fun s => (parallelFrameRealTransport C A U hU hPDE γ s : Matrix2))
      (-(A (γ t) (realCurveTangent 𝓘(ℝ, E) γ t) *
        (parallelFrameRealTransport C A U hU hPDE γ t : Matrix2))) t := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun s => (parallelFrameRealLift C A U hU hPDE γ s).proj) t := by
    simpa only [parallelFrameRealLift_proj] using hγ
  have hd := parallelFrameCoverValue_mdifferentiableAt C A U hU hPDE 𝓘(ℝ, ℝ)
    (parallelFrameRealLift C A U hU hPDE γ) (parallelFrameRealLift C A U hU hPDE γ).continuous hf
  have he := parallelFrameCoverValue_native_parallel C A U hU hPDE 𝓘(ℝ, ℝ)
    (parallelFrameRealLift C A U hU hPDE γ) (parallelFrameRealLift C A U hU hPDE γ).continuous hf
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)
  apply hd.differentiableAt.hasDerivAt.congr_deriv
  have hproj : (fun s : ℝ => (parallelFrameRealLift C A U hU hPDE γ s).proj) = (γ : ℝ → M) :=
    funext (parallelFrameRealLift_proj C A U hU hPDE γ)
  have hcoeff := congrArg (fun f : ℝ → M =>
    A (f t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1))) hproj
  have he' : deriv (fun s => (parallelFrameRealTransport C A U hU hPDE γ s : Matrix2)) t =
      -(A (parallelFrameRealLift C A U hU hPDE γ t).proj
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
          (fun s => (parallelFrameRealLift C A U hU hPDE γ s).proj) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) *
        (parallelFrameRealTransport C A U hU hPDE γ t : Matrix2)) := by
    simpa only [parallelFrameRealTransport, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv] using he
  exact he'.trans (congrArg (fun B : Matrix2 =>
    -(B * (parallelFrameRealTransport C A U hU hPDE γ t : Matrix2))) hcoeff)

end KnotHolonomy.Dots.Development.FlatCorrespondence
