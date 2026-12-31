import KnotHolonomy.Dots.Development.RepresentationDeformation.CurveCocycle
import Mathlib.GroupTheory.SemidirectProduct

/-! The actual adjoint semidirect product and Mathlib group one-cocycles.
These are algebraic first-order objects. No smooth integration is asserted. -/

noncomputable section
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
namespace KnotHolonomy.Dots.Development.RepresentationDeformation
attribute [local instance] LieRing.ofAssociativeRing

variable {G : Type} [Group G]

/-- The existing adjoint linear map is an actual additive automorphism. -/
def adjointMulAut (U : SU2) : MulAut (Multiplicative su2) :=
  (LinearEquiv.ofBijective (adjointLinear U)
    ((adjointRepresentation (MonoidHom.id SU2)).apply_bijective U)).toAddEquiv.toMultiplicative

/-- The genuine adjoint action on the multiplicatively tagged additive su2 group. -/
def adjointAction : SU2 →* MulAut (Multiplicative su2) where
  toFun U := adjointMulAut U
  map_one' := by
    apply MulEquiv.ext
    intro X
    change adjointLinear 1 X.toAdd = X.toAdd
    rw [adjointLinear_one]
    rfl
  map_mul' U V := by
    apply MulEquiv.ext
    intro X
    change adjointLinear (U * V) X.toAdd = adjointLinear U (adjointLinear V X.toAdd)
    rw [adjointLinear_mul]
    rfl

@[simp] theorem adjointAction_apply (U : SU2) (X : Multiplicative su2) :
    (adjointAction U X).toAdd = adjointLinear U X.toAdd := rfl

/-- Mathlib's semidirect product, not a new group with assumed identities. -/
abbrev AdjointSemidirect := SemidirectProduct (Multiplicative su2) SU2 adjointAction

/-- A genuine cocycle is exactly the left component of this actual group lift. -/
def cocycleLift (ρ : G →* SU2) (τ : groupCohomology.cocycles₁ (adjointRep ρ)) :
    G →* AdjointSemidirect where
  toFun g := ⟨Multiplicative.ofAdd (τ g), ρ g⟩
  map_one' := by
    apply SemidirectProduct.ext
    · change τ 1 = 0
      exact groupCohomology.cocycles₁_map_one τ
    · exact ρ.map_one
  map_mul' g h := by
    apply SemidirectProduct.ext
    · change τ (g * h) = τ g + adjointLinear (ρ g) (τ h)
      have hh := (groupCohomology.mem_cocycles₁_iff τ).mp τ.property g h
      change τ (g * h) = adjointLinear (ρ g) (τ h) + τ g at hh
      exact hh.trans (add_comm _ _)
    · exact ρ.map_mul g h

@[simp] theorem cocycleLift_left (ρ : G →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (g : G) :
    (cocycleLift ρ τ g).left.toAdd = τ g := rfl

@[simp] theorem cocycleLift_right (ρ : G →* SU2)
    (τ : groupCohomology.cocycles₁ (adjointRep ρ)) (g : G) :
    (cocycleLift ρ τ g).right = ρ g := rfl

/-- Conversely an actual semidirect-product lift with the stated right projection
gives a Mathlib one-cocycle by the actual multiplication law. -/
def cocycleOfLift (ρ : G →* SU2) (F : G →* AdjointSemidirect)
    (hF : ∀ g, (F g).right = ρ g) : groupCohomology.cocycles₁ (adjointRep ρ) := by
  refine ⟨fun g => (F g).left.toAdd, ?_⟩
  apply (groupCohomology.mem_cocycles₁_iff _).mpr
  intro g h
  change (F (g * h)).left.toAdd = adjointLinear (ρ g) (F h).left.toAdd + (F g).left.toAdd
  rw [F.map_mul]
  change (F g).left.toAdd + adjointLinear (F g).right (F h).left.toAdd = _
  rw [hF]
  exact add_comm _ _

@[simp] theorem cocycleOfLift_apply (ρ : G →* SU2) (F : G →* AdjointSemidirect)
    (hF : ∀ g, (F g).right = ρ g) (g : G) :
    cocycleOfLift ρ F hF g = (F g).left.toAdd := rfl

theorem cocycleLift_cocycleOfLift (ρ : G →* SU2) (F : G →* AdjointSemidirect)
    (hF : ∀ g, (F g).right = ρ g) : cocycleLift ρ (cocycleOfLift ρ F hF) = F := by
  apply MonoidHom.ext
  intro g
  apply SemidirectProduct.ext
  · rfl
  · exact (hF g).symm

theorem cocycleLift_injective (ρ : G →* SU2) : Function.Injective (cocycleLift ρ) := by
  intro τ σ h
  apply groupCohomology.cocycles₁_ext
  intro g
  exact congrArg (fun z : AdjointSemidirect => z.left.toAdd) (DFunLike.congr_fun h g)

end KnotHolonomy.Dots.Development.RepresentationDeformation
