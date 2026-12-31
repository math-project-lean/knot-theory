import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredDeckDerivative
import KnotHolonomy.Dots.Development.SingularAnalysis.ExtendedDeckAction

/-! Literal four-coefficient assembly of the existing native adjoint derivative,
with constant form rotations distinguished from color transformations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Apply an actual Hilbert color coefficient independently in each of the
unchanged four form slots. -/
def fourColorAction (L : HilbertSU2 →L[ℝ] HilbertSU2) (u : RealForm) : RealForm :=
  WithLp.toLp 2 (fun j => L (u j))

/-- Constant form-index rotations commute with every actual color coefficient. -/
theorem fourColorAction_normalRotation (L : HilbertSU2 →L[ℝ] HilbertSU2) (c : Circle) (u : RealForm) :
    fourColorAction L (normalFormRotation c u) = normalFormRotation c (fourColorAction L u) := by
  ext j
  fin_cases j <;> simp [fourColorAction,normalFormRotation]

/-- This is the existing native connection evaluated in all four coefficients;
it defines no new closed operator or domain. -/
def nativeFourDerivative (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (v : TangentSpace sourceModel x) : RealForm :=
  WithLp.toLp 2 (fun j => hilbertNativeAdjointConnection sourceModel C hC (fun y => f y j) x v)

/-- Actual four-component derivative-plus-connection identity, with genuine
coefficient differentiability supplied. -/
theorem nativeFourDerivative_apply (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) f x) (v : TangentSpace sourceModel x) :
    nativeFourDerivative K C hC f x v = mvfderiv sourceModel f x v +
      fourColorAction (adjoint (tangentFormToSU2 sourceModel C hC x v)) (f x) := by
  ext j
  have hd := clm_mvfderiv_comp sourceModel
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j) hf
  change hilbertNativeAdjointConnection sourceModel C hC (fun y => f y j) x v = _
  have hdv : mvfderiv sourceModel (fun y => f y j) x v = (mvfderiv sourceModel f x v) j :=
    congrArg (fun L => L v) hd
  rw [hilbertNativeAdjointConnection_apply,hdv]
  rfl

/-- Genuine native derivatives commute with a constant real form-index
rotation; the color coefficient is retained and proved to commute. -/
theorem nativeFourDerivative_normalRotation (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (c : Circle) (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) f x) (v : TangentSpace sourceModel x) :
    nativeFourDerivative K C hC (fun y => normalFormRotation c (f y)) x v =
      normalFormRotation c (nativeFourDerivative K C hC f x v) := by
  let L := (normalFormIsometry c).toContinuousLinearEquiv.toContinuousLinearMap
  have hl : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) (fun y => normalFormRotation c (f y)) x :=
    L.differentiableAt.comp_mdifferentiableAt hf
  have hd : mvfderiv sourceModel (fun y => normalFormRotation c (f y)) x =
      L.comp (mvfderiv sourceModel f x) := clm_mvfderiv_comp sourceModel L hf
  rw [nativeFourDerivative_apply K C hC _ x hl,nativeFourDerivative_apply K C hC f x hf]
  rw [fourColorAction_normalRotation,hd,normalFormRotation_add]
  rfl

/-- Linearity in the actual native tangent direction is inherited from the
existing native connection, without a model tangent substitution. -/
theorem nativeFourDerivative_add_direction (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (v w : TangentSpace sourceModel x) :
    nativeFourDerivative K C hC f x (v+w) = nativeFourDerivative K C hC f x v + nativeFourDerivative K C hC f x w := by
  ext j
  exact map_add (hilbertNativeAdjointConnection sourceModel C hC (fun y => f y j) x) v w

theorem nativeFourDerivative_smul_direction (K : Representative)
    (C : TangentMatrixForm sourceModel (M := nativeTubeSourceOpen K)) (hC : ∀ p v, C p v ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (a : ℝ) (v : TangentSpace sourceModel x) :
    nativeFourDerivative K C hC f x (a • v) = a • nativeFourDerivative K C hC f x v := by
  ext j
  exact map_smul (hilbertNativeAdjointConnection sourceModel C hC (fun y => f y j) x) a v

/-- Actual covered naturality holds for every genuinely differentiable four-function input. -/
theorem nativeFourDerivative_covered_deck (K : Representative) (n : ℕ) (c : Circle) (hc : c^n=1)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (f : nativeTubeSourceOpen K → RealForm) (x : nativeTubeSourceOpen K)
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ,RealForm) f (nativeDeckRotation K c x))
    (v : TangentSpace sourceModel x) :
    nativeFourDerivative K (nativeTubeCoveredMatrix K n A) (nativeTubeCoveredMatrix_su2 K n A hA)
      (f ∘ nativeDeckRotation K c) x v =
    nativeFourDerivative K (nativeTubeCoveredMatrix K n A) (nativeTubeCoveredMatrix_su2 K n A hA)
      f (nativeDeckRotation K c x) (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v) := by
  ext j
  exact nativeTubeCoveredConnection_deck K n c hc A hA _ x
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).differentiableAt.comp_mdifferentiableAt hf) v

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
