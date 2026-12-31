import KnotHolonomy.Dots.Development.RepresentationDeformation.SemidirectCocycles
import Mathlib.GroupTheory.PresentedGroup

/-! Generator assignments and the actual first-order relator equations.
The equations are evaluated in Mathlib's adjoint semidirect product. Their
linearity and the converse descent to Mathlib Z1 are proved, not assumed.
This is algebraic first-order data; no integration to a representation curve follows. -/

noncomputable section
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.RepresentationDeformation
attribute [local instance] LieRing.ofAssociativeRing

variable {α : Type} {rels : Set (FreeGroup α)}

def generatorJet (ρ : PresentedGroup rels →* SU2) (v : α → su2) (a : α) :
    AdjointSemidirect := ⟨Multiplicative.ofAdd (v a), ρ (PresentedGroup.of a)⟩

def freeJet (ρ : PresentedGroup rels →* SU2) (v : α → su2) :
    FreeGroup α →* AdjointSemidirect := FreeGroup.lift (generatorJet ρ v)

theorem freeJet_right (ρ : PresentedGroup rels →* SU2) (v : α → su2) (w : FreeGroup α) :
    (freeJet ρ v w).right = ρ (PresentedGroup.mk rels w) := by
  have hh : SemidirectProduct.rightHom.comp (freeJet ρ v) =
      ρ.comp (PresentedGroup.mk rels) := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply, freeJet, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun hh w

/-- Concrete additive component of actual free-word evaluation in the semidirect product. -/
def linearizedWord (ρ : PresentedGroup rels →* SU2) (v : α → su2) (w : FreeGroup α) : su2 :=
  (freeJet ρ v w).left.toAdd

@[simp] theorem linearizedWord_one (ρ : PresentedGroup rels →* SU2) (v : α → su2) :
    linearizedWord ρ v 1 = 0 := by simp [linearizedWord]

@[simp] theorem linearizedWord_of (ρ : PresentedGroup rels →* SU2) (v : α → su2) (a : α) :
    linearizedWord ρ v (FreeGroup.of a) = v a := by
  simp only [linearizedWord, freeJet, FreeGroup.lift_apply_of]
  rfl

theorem linearizedWord_mul (ρ : PresentedGroup rels →* SU2) (v : α → su2) (w z : FreeGroup α) :
    linearizedWord ρ v (w * z) = linearizedWord ρ v w +
      adjointLinear (ρ (PresentedGroup.mk rels w)) (linearizedWord ρ v z) := by
  unfold linearizedWord
  rw [map_mul]
  change (freeJet ρ v w).left.toAdd + adjointLinear (freeJet ρ v w).right
    (freeJet ρ v z).left.toAdd = _
  rw [freeJet_right]

theorem linearizedWord_inv (ρ : PresentedGroup rels →* SU2) (v : α → su2) (w : FreeGroup α) :
    linearizedWord ρ v w⁻¹ =
      -adjointLinear (ρ (PresentedGroup.mk rels w)⁻¹) (linearizedWord ρ v w) := by
  unfold linearizedWord
  rw [map_inv]
  change adjointLinear ((freeJet ρ v w).right)⁻¹ (-(freeJet ρ v w).left.toAdd) = _
  rw [freeJet_right, map_neg, map_inv]

/-- The actual semidirect word component is additive in all generator velocities. -/
theorem linearizedWord_add (ρ : PresentedGroup rels →* SU2) (v u : α → su2) (w : FreeGroup α) :
    linearizedWord ρ (v + u) w = linearizedWord ρ v w + linearizedWord ρ u w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a => simp
  | inv_of a ih => simp only [linearizedWord_inv, ih, map_add, neg_add_rev]; abel
  | mul w z hw hz => simp only [linearizedWord_mul, hw, hz, map_add]; abel

/-- Real scalar linearity is also derived from the actual word evaluation. -/
theorem linearizedWord_smul (ρ : PresentedGroup rels →* SU2) (r : ℝ)
    (v : α → su2) (w : FreeGroup α) :
    linearizedWord ρ (r • v) w = r • linearizedWord ρ v w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a => simp
  | inv_of a ih => simp only [linearizedWord_inv, ih, map_smul, smul_neg]
  | mul w z hw hz => simp only [linearizedWord_mul, hw, hz, map_smul, smul_add]

/-- A literal real-linear relator map on the generator velocity module. -/
def relatorLinearMap (ρ : PresentedGroup rels →* SU2) (w : FreeGroup α) :
    (α → su2) →ₗ[ℝ] su2 where
  toFun v := linearizedWord ρ v w
  map_add' v u := linearizedWord_add ρ v u w
  map_smul' r v := linearizedWord_smul ρ r v w

/-- The actual simultaneous kernels of the actual linearized relators. -/
def relatorAssignments (ρ : PresentedGroup rels →* SU2) : Submodule ℝ (α → su2) where
  carrier := {v | ∀ w ∈ rels, relatorLinearMap ρ w v = 0}
  zero_mem' := fun w _ => map_zero _
  add_mem' := by
    intro v u hv hu w hw
    rw [map_add, hv w hw, hu w hw, add_zero]
  smul_mem' := by
    intro r v hv w hw
    rw [map_smul, hv w hw, smul_zero]

/-- Vanishing relator velocities kills the full semidirect relator, because the
right component is the actual already-given presented representation. -/
theorem assignment_relators (ρ : PresentedGroup rels →* SU2) (v : relatorAssignments ρ) :
    ∀ w ∈ rels, freeJet ρ v w = 1 := by
  intro w hw
  apply SemidirectProduct.ext
  · change linearizedWord ρ v w = 0
    exact v.property w hw
  · rw [freeJet_right, PresentedGroup.one_of_mem hw, map_one]
    rfl

/-- Genuine factorization through the presented group, using its normal closure. -/
def assignmentLift (ρ : PresentedGroup rels →* SU2) (v : relatorAssignments ρ) :
    PresentedGroup rels →* AdjointSemidirect :=
  PresentedGroup.toGroup (assignment_relators ρ v)

theorem assignmentLift_right (ρ : PresentedGroup rels →* SU2) (v : relatorAssignments ρ)
    (g : PresentedGroup rels) : (assignmentLift ρ v g).right = ρ g := by
  have hh : SemidirectProduct.rightHom.comp (assignmentLift ρ v) = ρ := by
    apply PresentedGroup.ext
    intro a
    exact congrArg (fun z : AdjointSemidirect => z.right)
      (PresentedGroup.toGroup.of (f := generatorJet ρ (v : α → su2)) (assignment_relators ρ v)
        (x := a))
  exact DFunLike.congr_fun hh g

/-- A relator-compatible assignment produces a genuine Mathlib adjoint one-cocycle. -/
def assignmentCocycle (ρ : PresentedGroup rels →* SU2) (v : relatorAssignments ρ) :
    groupCohomology.cocycles₁ (adjointRep ρ) :=
  cocycleOfLift ρ (assignmentLift ρ v) (assignmentLift_right ρ v)

@[simp] theorem assignmentCocycle_of (ρ : PresentedGroup rels →* SU2)
    (v : relatorAssignments ρ) (a : α) :
    assignmentCocycle ρ v (PresentedGroup.of a) = (v : α → su2) a := by
  exact congrArg (fun z : AdjointSemidirect => z.left.toAdd)
    (PresentedGroup.toGroup.of (f := generatorJet ρ (v : α → su2)) (assignment_relators ρ v)
      (x := a))

theorem freeJet_cocycleRestriction (ρ : PresentedGroup rels →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    freeJet ρ (fun a => τ (PresentedGroup.of a)) =
      (cocycleLift ρ τ).comp (PresentedGroup.mk rels) := by
  apply FreeGroup.ext_hom
  intro a
  simp only [freeJet, FreeGroup.lift_apply_of, MonoidHom.comp_apply]
  rfl

/-- Restriction of an actual cocycle satisfies the actual relator equations. -/
def restrictCocycle (ρ : PresentedGroup rels →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) : relatorAssignments ρ := by
  refine ⟨fun a => τ (PresentedGroup.of a), ?_⟩
  intro w hw
  change (freeJet ρ (fun a => τ (PresentedGroup.of a)) w).left.toAdd = 0
  rw [freeJet_cocycleRestriction, MonoidHom.comp_apply, PresentedGroup.one_of_mem hw, map_one]
  rfl

/-- Cocycles on the actual presented quotient are determined by its generators. -/
theorem presented_cocycle_ext (ρ : PresentedGroup rels →* SU2)
    (τ σ : groupCohomology.cocycles₁ (adjointRep ρ))
    (h : ∀ a, τ (PresentedGroup.of a) = σ (PresentedGroup.of a)) : τ = σ := by
  apply cocycleLift_injective ρ
  apply PresentedGroup.ext
  intro a
  apply SemidirectProduct.ext
  · change τ (PresentedGroup.of a) = σ (PresentedGroup.of a)
    exact h a
  · rfl

/-- Exact real-linear presentation-level converse. This does not integrate a
cocycle to a nonlinear smooth family of representations. -/
def cocyclesPresentationEquiv (ρ : PresentedGroup rels →* SU2) :
    groupCohomology.cocycles₁ (adjointRep ρ) ≃ₗ[ℝ] relatorAssignments ρ where
  toFun := restrictCocycle ρ
  invFun := assignmentCocycle ρ
  left_inv τ := by
    apply presented_cocycle_ext ρ
    intro a
    exact assignmentCocycle_of ρ (restrictCocycle ρ τ) a
  right_inv v := by
    apply Subtype.ext
    funext a
    exact assignmentCocycle_of ρ v a
  map_add' τ σ := by
    apply Subtype.ext
    rfl
  map_smul' r τ := by
    apply Subtype.ext
    rfl

end KnotHolonomy.Dots.Development.RepresentationDeformation
