import CT06Cap24Differential
import CT06OriginalOrderedFaces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicTopology Opposite
open scoped Simplicial Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalCapEvaluationBridge

open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open CT06OriginalFrontCap24 CT06Cap24Differential

variable (X : Type) [TopologicalSpace X]

private abbrev SX := TopCat.toSSet.obj (TopCat.of X)

/-- This is only the actual coefficient equivalence ℤ ≃ₗ[ℤ] ULift ℤ. -/
def liftOriginalCochain (φ : Cochain 2 X) :
    (integralSingularChains X).X 2 ⟶ coef ℤ :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp φ)

theorem liftOriginalCochain_evaluation (φ : Cochain 2 X) (c : Chain 2 X) :
    ((liftOriginalCochain X φ).hom c).down = φ c := rfl

/-- Remove the coefficient universe lift from an actual native cochain. -/
def unliftNativeCochain (a : (integralSingularChains X).X 2 ⟶ coef ℤ) : Cochain 2 X :=
  ULift.moduleEquiv.toLinearMap.comp a.hom

theorem lift_unliftNativeCochain (a : (integralSingularChains X).X 2 ⟶ coef ℤ) :
    liftOriginalCochain X (unliftNativeCochain X a) = a := by
  ext c
  rfl

theorem unlift_liftOriginalCochain (φ : Cochain 2 X) :
    unliftNativeCochain X (liftOriginalCochain X φ) = φ := by
  ext c
  rfl

theorem faceTwoOfFour_front (σ : integralSingularSimplex 4 X) :
    faceTwoOfFour false σ = (SX X).map front.op σ :=
  CT06OriginalOrderedFaces.source_front_face X σ

theorem faceTwoOfFour_back (σ : integralSingularSimplex 4 X) :
    faceTwoOfFour true σ = (SX X).map back.op σ :=
  CT06OriginalOrderedFaces.source_back_face X σ

theorem capTwoFour_simplex (φ : Cochain 2 X) (σ : integralSingularSimplex 4 X) :
    capTwoFour X φ (integralSimplexChain 4 σ) =
      φ (integralSimplexChain 2 (faceTwoOfFour false σ)) •
        integralSimplexChain 2 (faceTwoOfFour true σ) := by
  rw [← integralSingularChainBasis_apply, capTwoFour, Module.Basis.constr_basis]

theorem nativeCap_original_simplex (φ : Cochain 2 X) (σ : integralSingularSimplex 4 X) :
    (frontCap24 ℤ (SX X) (liftOriginalCochain X φ)).hom (integralSimplexChain 4 σ) =
      φ (integralSimplexChain 2 ((SX X).map front.op σ)) •
        integralSimplexChain 2 ((SX X).map back.op σ) := by
  rw [frontCap24_composite]
  change ((SX X).ιChainComplex (R := coef ℤ) σ ≫
    capFaces ℤ (SX X) front back (liftOriginalCochain X φ)).hom (ULift.up (1 : ℤ)) = _
  rw [capFaces_gen]
  change ((SX X).ιChainComplex (R := coef ℤ) ((SX X).map back.op σ)).hom
    (ULift.up (φ (integralSimplexChain 2 ((SX X).map front.op σ)))) = _
  have hc : ULift.up (φ (integralSimplexChain 2 ((SX X).map front.op σ))) =
      φ (integralSimplexChain 2 ((SX X).map front.op σ)) •
        (ULift.up (1 : ℤ) : coef ℤ) := by
    apply ULift.ext
    simp
  rw [hc]
  exact map_zsmul
    ((SX X).ιChainComplex (R := coef ℤ) ((SX X).map back.op σ)).hom.toAddMonoidHom _ _

/-- Exact comparison with SOURCE's cap, including its ordered faces and sign. -/
theorem originalCap_eq_native (φ : Cochain 2 X) :
    capTwoFour X φ = (frontCap24 ℤ (SX X) (liftOriginalCochain X φ)).hom := by
  apply (integralSingularChainBasis 4 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  calc
    _ = φ (integralSimplexChain 2 (faceTwoOfFour false σ)) •
        integralSimplexChain 2 (faceTwoOfFour true σ) := capTwoFour_simplex X φ σ
    _ = φ (integralSimplexChain 2 ((SX X).map front.op σ)) •
        integralSimplexChain 2 ((SX X).map back.op σ) := by
      rw [faceTwoOfFour_front, faceTwoOfFour_back]
    _ = _ := (nativeCap_original_simplex X φ σ).symm

theorem nativeCap_eq_original (a : (integralSingularChains X).X 2 ⟶ coef ℤ) :
    (frontCap24 ℤ (SX X) a).hom = capTwoFour X (unliftNativeCochain X a) := by
  rw [originalCap_eq_native, lift_unliftNativeCochain]

variable {Y : Type} [TopologicalSpace Y]

/-- Naturality on the literal SOURCE integer chains and SOURCE cap operator. -/
theorem originalCap_natural (f : C(X, Y)) (φ : Cochain 2 Y) :
    (((integralSingularChainMap f).f 2).hom).comp
        (capTwoFour X (φ.comp ((integralSingularChainMap f).f 2).hom)) =
      (capTwoFour Y φ).comp ((integralSingularChainMap f).f 4).hom := by
  rw [originalCap_eq_native, originalCap_eq_native]
  have hf : liftOriginalCochain X (φ.comp ((integralSingularChainMap f).f 2).hom) =
      (integralSingularChainMap f).f 2 ≫ liftOriginalCochain Y φ := by
    rfl
  rw [hf]
  exact congrArg ModuleCat.Hom.hom
    (frontCap24_natural ℤ (TopCat.toSSet.map (TopCat.ofHom f)) (liftOriginalCochain Y φ))

theorem originalCap_natural_apply (f : C(X, Y)) (φ : Cochain 2 Y) (z : Chain 4 X) :
    (integralSingularChainMap f).f 2
        (capTwoFour X (φ.comp ((integralSingularChainMap f).f 2).hom) z) =
      capTwoFour Y φ ((integralSingularChainMap f).f 4 z) :=
  LinearMap.congr_fun (originalCap_natural X f φ) z

/-- Evaluation has the original front-cochain, back-chain order. -/
theorem originalCap_evaluation_simplex (φ ψ : Cochain 2 X)
    (σ : integralSingularSimplex 4 X) :
    φ (capTwoFour X ψ (integralSimplexChain 4 σ)) =
      ψ (integralSimplexChain 2 (faceTwoOfFour false σ)) *
        φ (integralSimplexChain 2 (faceTwoOfFour true σ)) := by
  rw [capTwoFour_simplex]
  simp

#print axioms liftOriginalCochain_evaluation
#print axioms lift_unliftNativeCochain
#print axioms unlift_liftOriginalCochain
#print axioms faceTwoOfFour_front
#print axioms faceTwoOfFour_back
#print axioms originalCap_eq_native
#print axioms nativeCap_eq_original
#print axioms originalCap_natural
#print axioms originalCap_natural_apply
#print axioms originalCap_evaluation_simplex

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06OriginalCapEvaluationBridge
