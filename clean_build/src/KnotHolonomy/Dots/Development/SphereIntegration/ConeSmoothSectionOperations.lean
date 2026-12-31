import KnotHolonomy.Dots.Development.SphereIntegration.NativeExteriorEvaluationRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.CoordinateFrame
import KnotHolonomy.Family.KnotComplement

/-! Real-linear operations on the unchanged native smooth section carriers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

abbrev ConeSmoothSection (K : Representative) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ContMDiffSection (𝓡 3) V ∞ (Bundle.Trivial (Complement K) V)

abbrev ConeSmoothOneForm (K : Representative) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ContMDiffSection (𝓡 3) (EuclideanSpace ℝ (Fin 3) →L[ℝ] V) ∞
    (fun p : Complement K => TangentSpace (𝓡 3) p →L[ℝ] V)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def coneSmoothOneFormEvaluate (K : Representative)
    (X : (p : Complement K) → TangentSpace (𝓡 3) p)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 3) (Complement K)))) :
    ConeSmoothOneForm K V →ₗ[ℝ] ConeSmoothSection K V where
  toFun α := nativeOneFormAppliedSection α X hX
  map_add' α β := by
    apply ContMDiffSection.ext
    intro p
    rfl
  map_smul' r α := by
    apply ContMDiffSection.ext
    intro p
    rfl

@[simp] theorem coneSmoothOneFormEvaluate_apply (K : Representative)
    (X : (p : Complement K) → TangentSpace (𝓡 3) p)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 3) (Complement K))))
    (α : ConeSmoothOneForm K V) (p : Complement K) : coneSmoothOneFormEvaluate K X hX α p = α p (X p) := rfl

def coneSmoothSectionMultiply (K : Representative) (f : Complement K → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : ConeSmoothSection K V →ₗ[ℝ] ConeSmoothSection K V where
  toFun σ := ⟨fun p => f p • σ p, hf.smul_section σ.contMDiff⟩
  map_add' σ τ := by
    apply ContMDiffSection.ext
    intro p
    exact smul_add _ _ _
  map_smul' r σ := by
    apply ContMDiffSection.ext
    intro p
    exact smul_comm _ _ _

@[simp] theorem coneSmoothSectionMultiply_apply (K : Representative) (f : Complement K → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (σ : ConeSmoothSection K V) (p : Complement K) :
    coneSmoothSectionMultiply K f hf σ p = f p • σ p := rfl

theorem coneSmoothSection_sum_apply (K : Representative) (σ : Fin 3 → ConeSmoothSection K V)
    (p : Complement K) : (∑ i : Fin 3, σ i) p = ∑ i : Fin 3, σ i p := by
  have h := map_sum (ContMDiffSection.coeAddHom (𝓡 3) V ∞ (Bundle.Trivial (Complement K) V)) σ Finset.univ
  exact congrFun h p

end KnotHolonomy.Dots.Development.SphereIntegration
