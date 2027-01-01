import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04FourSmallPairIntegralCochain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 DG01.RationalCap PD05
variable {X : Type} [TopologicalSpace X]
def fullPairToLiteral (A : Set X) : (qSubsetPair A).chainComplex CZ ≅ integralRelativeChains A :=
  ((qSubsetPair A).isColimitCokernelCoforkChainComplex CZ).coconePointUniqueUpToIso (colimit.isColimit _)
theorem fullPairToLiteral_π (A : Set X) :
    (qSubsetPair A).chainComplexπ CZ ≫ (fullPairToLiteral A).hom = (integralRelativeChainSequence A).g :=
  IsColimit.comp_coconePointUniqueUpToIso_hom ((qSubsetPair A).isColimitCokernelCoforkChainComplex CZ) (colimit.isColimit _) WalkingParallelPair.one
def smallToLiteralFour :
    small4.chainComplex CZ ⟶ integralRelativeChains ({(0:V 4)}ᶜ) :=
  SSetPair.chainComplexMap (smallToFullIntersection (blockZero false) (blockZero true)) CZ ≫
    (fullPairToLiteral ((blockZero false ∩ blockZero true)ᶜ)).hom ≫ eqToHom (congrArg (fun K : Set (V 4) => integralRelativeChains Kᶜ) blockZero_inter)
theorem smallToLiteralFour_π :
    small4.chainComplexπ CZ ≫ smallToLiteralFour = (integralRelativeChainSequence ({(0:V 4)}ᶜ)).g := by
  unfold smallToLiteralFour
  have e := SSetPair.chainComplexπ_naturality CZ (smallToFullIntersection (blockZero false) (blockZero true))
  have idmap : SSet.chainComplexMap (𝟙 ((fullIntersectionPair (blockZero false) (blockZero true)).right)) CZ = 𝟙 _ := ZF.map_id _
  change SSet.chainComplexMap (𝟙 ((fullIntersectionPair (blockZero false) (blockZero true)).right)) CZ ≫ _ = small4.chainComplexπ CZ ≫ _ at e
  rw [idmap,Category.id_comp] at e
  rw [←Category.assoc,←e,←Category.assoc,fullPairToLiteral_π]
  have aux {K J : Set (V 4)} (e : K = J) : (integralRelativeChainSequence Kᶜ).g ≫ eqToHom (congrArg (fun U : Set (V 4) => integralRelativeChains Uᶜ) e) = (integralRelativeChainSequence Jᶜ).g := by subst J;simp
  exact aux blockZero_inter
theorem smallToLiteralFour_isIso (n : ℕ) : IsIso (HomologicalComplex.homologyMap smallToLiteralFour n) := by
  let h := mixedSupportIsoZ (blockZero false) (blockZero true) (blockZero_closed false) (blockZero_closed true) n
  letI : IsIso (HomologicalComplex.homologyMap (SSetPair.chainComplexMap (smallToFullIntersection (blockZero false) (blockZero true)) CZ) n) := h.isIso_hom
  unfold smallToLiteralFour
  simp only [HomologicalComplex.homologyMap_comp]
  infer_instance
#print axioms smallToLiteralFour_isIso
#print axioms smallToLiteralFour_π
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
