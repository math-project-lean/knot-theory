import P031CT03PieceGeometry

noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P031CT03Pieces
open KnotHolonomy.ContractRevision20261027.NativeActualFiniteUnionHomology
attribute [local instance] actualHomologyPiModule

/-- The two literal components, indexed by the finite type Bool. -/
def doubleSigmaHomeo (X : Type) [TopologicalSpace X] :
    (X ⊕ X) ≃ₜ ((b : Bool) × X) where
  toFun := Sum.elim (fun x => ⟨false, x⟩) (fun x => ⟨true, x⟩)
  invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
  left_inv := by intro p; cases p <;> rfl
  right_inv := by rintro ⟨b, x⟩; cases b <;> rfl
  continuous_toFun := by
    apply continuous_sum_dom.mpr
    constructor
    · change Continuous (fun x : X => (⟨false, x⟩ : Sigma (fun _ : Bool => X)))
      exact continuous_sigmaMk (σ := fun _ : Bool => X) (i := false)
    · change Continuous (fun x : X => (⟨true, x⟩ : Sigma (fun _ : Bool => X)))
      exact continuous_sigmaMk (σ := fun _ : Bool => X) (i := true)
  continuous_invFun := continuous_sigma (by
    intro b
    cases b
    · exact continuous_inl
    · exact continuous_inr)

/-- Reuse of the original verified finite disjoint-union homology theorem,
with both original components and no replacement module hypothesis. -/
def doubleZHiso (X : Type) [TopologicalSpace X] (m : ℕ) :
    integralSingularHomology m (X ⊕ X) ≃ₗ[ℤ]
      (Bool → integralSingularHomology m X) :=
  ((doubleSigmaHomeo X).toHomotopyEquiv.singularHomologyIso integralSingularCoefficients m).toLinearEquiv.trans
    (actualFiniteUnionHomologyEquiv (fun _ : Bool => X) m)

/-- A one-generator component yields the two literal integral generators. -/
def doubleZHbasis (X : Type) [TopologicalSpace X] (m : ℕ)
    (e : integralSingularHomology m X ≃ₗ[ℤ] ℤ) :
    Module.Basis Bool ℤ (integralSingularHomology m (X ⊕ X)) :=
  (Pi.basisFun ℤ Bool).map
    ((doubleZHiso X m).trans (LinearEquiv.piCongrRight (fun _ : Bool => e))).symm

theorem doubleZHrank (X : Type) [TopologicalSpace X] (m : ℕ)
    (e : integralSingularHomology m X ≃ₗ[ℤ] ℤ) :
    Module.finrank ℤ (integralSingularHomology m (X ⊕ X)) = 2 := by
  simpa using Module.finrank_eq_card_basis (doubleZHbasis X m e)

theorem doubleZHfinite (X : Type) [TopologicalSpace X] (m : ℕ)
    [Module.Finite ℤ (integralSingularHomology m X)] :
    Module.Finite ℤ (integralSingularHomology m (X ⊕ X)) := by
  let e := (doubleZHiso X m).symm
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

#print axioms doubleZHiso
#print axioms doubleZHbasis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P031CT03Pieces
