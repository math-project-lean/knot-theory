import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveGauge

/-!
# Actual finite-parameter affine variations of the original tangent form

The curve coefficient map is literally affine and its bounded derivative is
proved. Genuine holonomy and trace differentiability therefore apply to actual
connection variations, with no regularity certificate standing in for a proof.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology unitInterval Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- The actual linear finite combination of continuous matrix paths. -/
def finitePathCombinationLinear {m : ℕ} (V : Fin m → MatrixTimePath) :
    (Fin m → ℝ) →ₗ[ℝ] MatrixTimePath where
  toFun c := ∑ i, c i • V i
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Its boundedness is proved by native finite-dimensional linear continuity. -/
def finitePathCombinationCLM {m : ℕ} (V : Fin m → MatrixTimePath) :
    (Fin m → ℝ) →L[ℝ] MatrixTimePath := (finitePathCombinationLinear V).toContinuousLinearMap

@[simp] theorem finitePathCombinationCLM_apply {m : ℕ} (V : Fin m → MatrixTimePath)
    (c : Fin m → ℝ) : finitePathCombinationCLM V c = ∑ i, c i • V i := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

/-- Literal finite affine variation within the one original tangent-form carrier. -/
def affineTangentForm (A : TangentMatrixForm J (M := M))
    (V : Fin m → TangentMatrixForm J (M := M)) (c : Fin m → ℝ) :
    TangentMatrixForm J (M := M) := A + ∑ i, c i • V i

@[simp] theorem affineTangentForm_apply (A : TangentMatrixForm J (M := M))
    (V : Fin m → TangentMatrixForm J (M := M)) (c : Fin m → ℝ)
    (p : M) (u : TangentSpace J p) :
    affineTangentForm J A V c p u = A p u + ∑ i, c i • V i p u := by
  simp only [affineTangentForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    add_apply, sum_apply, smul_apply]

/-- Actual affine variations preserve the original su2 range. -/
theorem affineTangentForm_mem_su2 (A : TangentMatrixForm J (M := M))
    (V : Fin m → TangentMatrixForm J (M := M))
    (hA : ∀ p u, A p u ∈ su2) (hV : ∀ i p u, V i p u ∈ su2)
    (c : Fin m → ℝ) (p : M) (u : TangentSpace J p) :
    affineTangentForm J A V c p u ∈ su2 := by
  rw [affineTangentForm_apply]
  exact su2.add_mem (hA p u) (su2.sum_mem (fun i _ => su2.smul_mem (c i) (hV i p u)))

variable [IsManifold J ∞ M]

/-- Actual smooth tangent evaluation is preserved by the finite affine family. -/
theorem affineTangentForm_contMDiff (A : TangentMatrixForm J (M := M))
    (V : Fin m → TangentMatrixForm J (M := M))
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (hV : ∀ i, ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => V i z.proj z.2)) (c : Fin m → ℝ) :
    ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => affineTangentForm J A V c z.proj z.2) := by
  simp only [affineTangentForm_apply]
  have hc (i : Fin m) : ContMDiff J.tangent 𝓘(ℝ, ℝ) ∞
      (fun _ : TangentBundle J M => c i) := contMDiff_const
  exact hA.add (contMDiff_finsetSum (fun i _ => (hc i).smul (hV i)))

/-- The actual coefficient is exactly the affine combination in the genuine
compact-time Banach space, not merely pointwise at one parameter. -/
theorem curveCoefficientPath_affine (A : TangentMatrixForm J (M := M))
    (V : Fin m → TangentMatrixForm J (M := M))
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (hV : ∀ i, ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => V i z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (c : Fin m → ℝ) :
    curveCoefficientPath J (affineTangentForm J A V c) (affineTangentForm_contMDiff J A V hA hV c) γ hγ =
      curveCoefficientPath J A hA γ hγ + finitePathCombinationCLM (fun i => curveCoefficientPath J (V i) (hV i) γ hγ) c := by
  apply ContinuousMap.ext
  intro t
  simp only [curveCoefficientPath_apply, affineTangentForm_apply, finitePathCombinationCLM_apply,
    ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply]

/-- Genuine parameter differentiation of the actual affine tangent-form
coefficient map, proved in the existing continuous matrix-path norm. -/
theorem curveCoefficientPath_affine_hasFDerivAt (A : TangentMatrixForm J (M := M))
    (V : Fin m → TangentMatrixForm J (M := M))
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (hV : ∀ i, ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => V i z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (c : Fin m → ℝ) :
    HasFDerivAt
      (fun d => curveCoefficientPath J (affineTangentForm J A V d)
        (affineTangentForm_contMDiff J A V hA hV d) γ hγ)
      (finitePathCombinationCLM (fun i => curveCoefficientPath J (V i) (hV i) γ hγ)) c := by
  have he : (fun d => curveCoefficientPath J (affineTangentForm J A V d)
        (affineTangentForm_contMDiff J A V hA hV d) γ hγ) =
      (fun d => curveCoefficientPath J A hA γ hγ +
        finitePathCombinationCLM (fun i => curveCoefficientPath J (V i) (hV i) γ hγ) d) :=
    funext (curveCoefficientPath_affine J A V hA hV γ hγ)
  rw [he]
  exact (finitePathCombinationCLM (fun i => curveCoefficientPath J (V i) (hV i) γ hγ)).hasFDerivAt.const_add _

/-- Actual finite affine variations have differentiable nonflat holonomy;
all coefficient-derivative hypotheses are discharged from the original forms. -/
theorem curveHolonomy_affine_differentiable (A : TangentMatrixForm J (M := M))
    (V : Fin m → TangentMatrixForm J (M := M))
    (hsu : ∀ p u, A p u ∈ su2) (hVsu : ∀ i p u, V i p u ∈ su2)
    (hA : ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => A z.proj z.2))
    (hV : ∀ i, ContMDiff J.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle J M => V i z.proj z.2))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) :
    Differentiable ℝ (fun c => (curveHolonomy J (affineTangentForm J A V c)
      (affineTangentForm_mem_su2 J A V hsu hVsu c)
      (affineTangentForm_contMDiff J A V hA hV c) γ hγ : Matrix2)) := by
  intro c
  exact nonflatMatrixHolonomy_differentiableAt
    (fun d => curveCoefficientPath J (affineTangentForm J A V d)
      (affineTangentForm_contMDiff J A V hA hV d) γ hγ)
    (fun d t => affineTangentForm_mem_su2 J A V hsu hVsu d _ _)
    (curveCoefficientPath_affine_hasFDerivAt J A V hA hV γ hγ c).differentiableAt

end KnotHolonomy.Dots.Development.HolonomyPerturbation
