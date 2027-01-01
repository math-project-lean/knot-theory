import TauCeti.AlgebraicTopology.Singular.Relative
import KnotHolonomy.FullContracts20261013.ExceptionalPairing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalRelativeCochains
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

variable (X : Type) [TopologicalSpace X] (A : Set X)
abbrev coeff : ModuleCat.{0} ℤ := integralSingularCoefficients
abbrev pair : TopPair.{0} := TopPair.ofSubset (X := TopCat.of X) A
abbrev relativeChains := (pair X A).singularChainComplex coeff
abbrev projection := (pair X A).singularChainComplexπ coeff

theorem projection_comm (m n : ℕ) :
    (projection X A).f m ≫ (relativeChains X A).d m n =
      (integralSingularChains X).d m n ≫ (projection X A).f n :=
  (projection X A).comm m n

theorem projection_condition (n : ℕ) :
    (integralSingularChainMap (singularSubspaceInclusion A)).f n ≫
      (projection X A).f n = 0 :=
  congrArg (fun f => f.f n) ((pair X A).cokernelCoforkSingularChainComplex coeff).condition

private def degreeCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ ((projection X A).f n) (projection_condition X A n)) := by
  let F := HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  exact (CokernelCofork.isColimitMapCoconeEquiv
    ((pair X A).cokernelCoforkSingularChainComplex coeff) F)
    (isColimitOfPreserves F ((pair X A).isColimitCokernelCoforkSingularChainComplex coeff))

instance projection_epi (n : ℕ) : Epi ((projection X A).f n) :=
  ⟨fun _ _ h => Cofork.IsColimit.hom_ext (degreeCokernel X A n) h⟩

def liftCochain (n : ℕ) (φ : Cochain n X) : (integralSingularChains X).X n ⟶ coeff :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp φ)

def integerCochain (n : ℕ) (a : (relativeChains X A).X n ⟶ coeff) : Cochain n X :=
  ULift.moduleEquiv.toLinearMap.comp (((projection X A).f n ≫ a).hom)

theorem integerCochain_relative (n : ℕ) (a : (relativeChains X A).X n ⟶ coeff) :
    RelativeCochain n A (integerCochain X A n a) := by
  rintro c ⟨b, rfl⟩
  change (((integralSingularChainMap (singularSubspaceInclusion A)).f n ≫
    (projection X A).f n ≫ a).hom b).down = 0
  rw [← Category.assoc, projection_condition, zero_comp]
  rfl

private theorem liftCochain_annihilates (n : ℕ) (φ : Cochain n X)
    (hφ : RelativeCochain n A φ) :
    (integralSingularChainMap (singularSubspaceInclusion A)).f n ≫ liftCochain X n φ = 0 := by
  ext b
  exact hφ _ ⟨b, rfl⟩

def descendCochain (n : ℕ) (φ : Cochain n X) (hφ : RelativeCochain n A φ) :
    (relativeChains X A).X n ⟶ coeff :=
  (degreeCokernel X A n).desc (CokernelCofork.ofπ (liftCochain X n φ)
    (liftCochain_annihilates X A n φ hφ))

theorem descendCochain_projection (n : ℕ) (φ : Cochain n X)
    (hφ : RelativeCochain n A φ) :
    (projection X A).f n ≫ descendCochain X A n φ hφ = liftCochain X n φ :=
  (degreeCokernel X A n).fac _ WalkingParallelPair.one

theorem integerCochain_descend (n : ℕ) (φ : Cochain n X)
    (hφ : RelativeCochain n A φ) :
    integerCochain X A n (descendCochain X A n φ hφ) = φ := by
  unfold integerCochain
  rw [descendCochain_projection]
  rfl

theorem lift_integerCochain (n : ℕ) (a : (relativeChains X A).X n ⟶ coeff) :
    liftCochain X n (integerCochain X A n a) = (projection X A).f n ≫ a := by
  ext c
  rfl

theorem integerCochain_cocycle_of_closed (a : (relativeChains X A).X 2 ⟶ coeff)
    (ha : (relativeChains X A).d 3 2 ≫ a = 0) :
    RelativeCocycleTwo A (integerCochain X A 2 a) := by
  refine ⟨integerCochain_relative X A 2 a, ?_⟩
  intro b
  have hp := projection_comm X A 3 2
  have hz : (integralSingularChains X).d 3 2 ≫ (projection X A).f 2 ≫ a = 0 := by
    rw [← Category.assoc, ← hp, Category.assoc, ha, comp_zero]
  exact congrArg (fun f : (integralSingularChains X).X 3 ⟶ coeff => (f.hom b).down) hz

theorem descendCochain_closed (φ : Cochain 2 X) (hφ : RelativeCocycleTwo A φ) :
    (relativeChains X A).d 3 2 ≫ descendCochain X A 2 φ hφ.1 = 0 := by
  apply (cancel_epi ((projection X A).f 3)).mp
  rw [← Category.assoc, projection_comm, Category.assoc,
    descendCochain_projection, comp_zero]
  ext b
  exact hφ.2 b

/-- SOURCE's relative primitive is exactly a boundary in the native dual complex. -/
theorem integerCochain_coboundary_iff (a : (relativeChains X A).X 2 ⟶ coeff) :
    (∃ b : (relativeChains X A).X 1 ⟶ coeff, (relativeChains X A).d 2 1 ≫ b = a) ↔
      ∃ ψ : Cochain 1 X, RelativeCochain 1 A ψ ∧
        ∀ c : Chain 2 X,
          integerCochain X A 2 a c = ψ ((integralSingularChains X).d 2 1 c) := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨integerCochain X A 1 b, integerCochain_relative X A 1 b, ?_⟩
    intro c
    change (((projection X A).f 2 ≫ (relativeChains X A).d 2 1 ≫ b).hom c).down =
      (((integralSingularChains X).d 2 1 ≫ (projection X A).f 1 ≫ b).hom c).down
    rw [← Category.assoc, projection_comm, Category.assoc]
    rfl
  · rintro ⟨ψ, hψ, he⟩
    refine ⟨descendCochain X A 1 ψ hψ, ?_⟩
    apply (cancel_epi ((projection X A).f 2)).mp
    rw [← Category.assoc, projection_comm, Category.assoc,
      descendCochain_projection]
    ext c
    exact (he c).symm

#print axioms descendCochain_projection
#print axioms integerCochain_descend
#print axioms integerCochain_cocycle_of_closed
#print axioms descendCochain_closed
#print axioms integerCochain_coboundary_iff

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalRelativeCochains
