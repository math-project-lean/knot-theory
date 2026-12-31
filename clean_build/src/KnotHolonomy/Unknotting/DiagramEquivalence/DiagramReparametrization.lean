import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramMoves
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Actual source reparametrization of independent planar diagrams

The angular source direction is the actual manifold derivative of the usual
circle curve. A circle diffeomorphism sends it to a nonzero scalar multiple
of the target angular direction because the tangent space has real dimension
one and the diffeomorphism's differential is injective. The actual chain rule
therefore preserves crossing transversality, including source reversal.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

namespace DiagramReparametrization

/-- The actual standard angular curve through a source point. -/
def angularCurve (x : Circle) (s : ℝ) : Circle := x * Circle.exp s

@[simp] theorem angularCurve_zero (x : Circle) : angularCurve x 0 = x := by
  simp [angularCurve]

theorem angularCurve_contMDiff (x : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (angularCurve x) :=
  contMDiff_const.mul contMDiff_circleExp

/-- The canonical source direction is the derivative of the actual angular curve. -/
def angularDirection (x : Circle) : TangentSpace (𝓡 1) x :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (angularCurve x) 0
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)

/-- Actual angular differentiation is the manifold differential in this source direction. -/
theorem deriv_comp_angularCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Circle → E} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f) (x : Circle) :
    deriv (f ∘ angularCurve x) 0 = mvfderiv (𝓡 1) f x (angularDirection x) := by
  have h := mvfderiv_comp_apply_of_eq (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ)
    (hf.mdifferentiable (by simp) x)
    ((angularCurve_contMDiff x).mdifferentiable (by simp) 0)
    (angularCurve_zero x)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)
  simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    fderiv_apply_one_eq_deriv, angularDirection] using h

/-- The complex coordinate of the canonical angular curve has its literal usual derivative. -/
theorem angularCurve_coe_hasDerivAt (x : Circle) :
    HasDerivAt (fun s : ℝ => (angularCurve x s : ℂ)) ((x : ℂ) * Complex.I) 0 := by
  have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
  simpa [angularCurve, Circle.coe_mul, Circle.coe_exp] using
    ((hr.mul_const Complex.I).cexp.const_mul (x : ℂ))

/-- The canonical angular direction is nonzero, witnessed by its actual complex derivative. -/
theorem angularDirection_ne_zero (x : Circle) : angularDirection x ≠ 0 := by
  have h := deriv_comp_angularCurve (contMDiff_coe_sphere (E := ℂ) (n := 1)) x
  have hv : mvfderiv (𝓡 1) (fun z : Circle => (z : ℂ)) x (angularDirection x) =
      (x : ℂ) * Complex.I :=
    h.symm.trans (angularCurve_coe_hasDerivAt x).deriv
  intro hx
  rw [hx, map_zero] at hv
  exact mul_ne_zero (Circle.coe_ne_zero x) Complex.I_ne_zero hv.symm

/-- A genuine source diffeomorphism transforms angular directions by a nonzero scalar. -/
theorem exists_angularScale (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (x : Circle) :
    ∃ a : ℝ, a ≠ 0 ∧
      mfderiv (𝓡 1) (𝓡 1) ρ x (angularDirection x) = a • angularDirection (ρ x) := by
  have hd : Module.finrank ℝ (TangentSpace (𝓡 1) (ρ x)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hd (angularDirection_ne_zero (ρ x))
    (mfderiv (𝓡 1) (𝓡 1) ρ x (angularDirection x))
  refine ⟨a, ?_, ha.symm⟩
  intro ha0
  have hinj := ((ρ.isLocalDiffeomorph x).isDiffImmersionAt (by simp)).mfderiv_injective
  apply angularDirection_ne_zero x
  apply hinj
  rw [map_zero, ← ha, ha0, zero_smul]

/-- The coefficient is chosen from an equality of actual derivatives. -/
def angularScale (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (x : Circle) : ℝ :=
  Classical.choose (exists_angularScale ρ x)

theorem angularScale_ne_zero (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (x : Circle) :
    angularScale ρ x ≠ 0 := (Classical.choose_spec (exists_angularScale ρ x)).1

theorem mfderiv_angularDirection (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (x : Circle) :
    mfderiv (𝓡 1) (𝓡 1) ρ x (angularDirection x) =
      angularScale ρ x • angularDirection (ρ x) :=
  (Classical.choose_spec (exists_angularScale ρ x)).2

theorem angularTangent_eq_mvfderiv {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ) (x : Circle) :
    angularTangent γ x = mvfderiv (𝓡 1) γ x (angularDirection x) :=
  deriv_comp_angularCurve hγ x

/-- The actual angular tangents transform by the derived nonzero real scalar. -/
theorem angularTangent_comp {γ : Circle → Plane}
    (hγ : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ γ)
    (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) (x : Circle) :
    angularTangent (γ ∘ ρ) x = angularScale ρ x • angularTangent γ (ρ x) := by
  rw [angularTangent_eq_mvfderiv (hγ.comp ρ.contMDiff), angularTangent_eq_mvfderiv hγ]
  rw [mvfderiv_comp x (hγ.mdifferentiable (by simp) (ρ x))
    (ρ.mdifferentiable (by simp) x), ContinuousLinearMap.comp_apply,
    mfderiv_angularDirection, map_smul]

/-- Transport a genuine crossing pair along the source diffeomorphism. -/
def reparamDouble (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (c : OrderedDouble (D.curve ∘ ρ)) : OrderedDouble D.curve :=
  ⟨(ρ c.val.1, ρ c.val.2), fun he => c.property.1 (ρ.injective he), c.property.2⟩

@[simp] theorem reparamDouble_swap (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (c : OrderedDouble (D.curve ∘ ρ)) :
    reparamDouble D ρ (swapDouble c) = swapDouble (reparamDouble D ρ c) := rfl

theorem finite_orderedDouble_comp (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    (orderedDouble (D.curve ∘ ρ)).Finite := by
  have he : orderedDouble (D.curve ∘ ρ) =
      (fun q : Circle × Circle => (ρ q.1, ρ q.2)) ⁻¹' orderedDouble D.curve := by
    ext q
    constructor
    · intro h
      exact ⟨fun hρ => h.1 (ρ.injective hρ), h.2⟩
    · intro h
      exact ⟨fun hq => h.1 (congrArg ρ hq), h.2⟩
  rw [he]
  apply Set.Finite.preimage _ D.finite_double
  intro q _ r _ hqr
  exact Prod.ext (ρ.injective (congrArg Prod.fst hqr)) (ρ.injective (congrArg Prod.snd hqr))

/-- Transversality is preserved by actual source changes, without any tangent assumption. -/
theorem transverse_comp (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (c : OrderedDouble (D.curve ∘ ρ)) :
    LinearIndependent ℝ ![angularTangent (D.curve ∘ ρ) c.val.1,
      angularTangent (D.curve ∘ ρ) c.val.2] := by
  rw [angularTangent_comp D.smooth, angularTangent_comp D.smooth]
  exact (LinearIndependent.pair_smul_smul_iff
    (isUnit_iff_ne_zero.mpr (angularScale_ne_zero ρ c.val.1))
    (isUnit_iff_ne_zero.mpr (angularScale_ne_zero ρ c.val.2))).mpr
      (D.transverse (reparamDouble D ρ c))

end DiagramReparametrization

namespace Diagram
open DiagramReparametrization

/-- Reparametrize an independent diagram by an actual circle diffeomorphism. -/
def reparam (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) : Diagram where
  curve := D.curve ∘ ρ
  smooth := D.smooth.comp ρ.contMDiff
  regular x := (D.regular (ρ x)).comp ((ρ.isLocalDiffeomorph x).isDiffImmersionAt (by simp))
  finite_double := finite_orderedDouble_comp D ρ
  noTriple x y z hxy hxz := by
    rcases D.noTriple (ρ x) (ρ y) (ρ z) hxy hxz with h | h | h
    · exact Or.inl (ρ.injective h)
    · exact Or.inr (Or.inl (ρ.injective h))
    · exact Or.inr (Or.inr (ρ.injective h))
  transverse := transverse_comp D ρ
  «over» c := D.over (reparamDouble D ρ c)
  over_swap c := by rw [reparamDouble_swap, D.over_swap]

@[simp] theorem reparam_curve (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    (D.reparam ρ).curve = D.curve ∘ ρ := rfl

@[simp] theorem reparam_over (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle)
    (c : OrderedDouble (D.reparam ρ).curve) :
    (D.reparam ρ).over c = D.over (reparamDouble D ρ c) := rfl

/-- The constructor has an actual witness of the independent source-change generator. -/
def sourceReparametrization (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    SourceReparametrization D (D.reparam ρ) where
  change := ρ
  curve_eq _ := rfl
  over_eq _ := rfl

theorem freeStep_reparam (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    FreeStep D (D.reparam ρ) := FreeStep.source (D.sourceReparametrization ρ)

theorem freeEquiv_reparam (D : Diagram) (ρ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    FreeEquiv D (D.reparam ρ) := Relation.EqvGen.rel _ _ (D.freeStep_reparam ρ)

end Diagram
end KnotHolonomy.Unknotting.DiagramEquivalence


