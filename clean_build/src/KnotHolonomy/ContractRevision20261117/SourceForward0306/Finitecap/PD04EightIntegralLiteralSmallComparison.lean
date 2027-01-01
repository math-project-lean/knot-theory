import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04IntegralLiteralSmallComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04EightSmallPairIntegralCochain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
open DG01 DG01.RationalCap PD05
def smallToLiteralEight :
    small8.chainComplex CZ ⟶ integralRelativeChains ({(0:V 8)}ᶜ) :=
  SSetPair.chainComplexMap (smallToFullIntersection (blockZero44 false) (blockZero44 true)) CZ ≫
    (fullPairToLiteral ((blockZero44 false ∩ blockZero44 true)ᶜ)).hom ≫ eqToHom (congrArg (fun K : Set (V 8) => integralRelativeChains Kᶜ) blockZero44_inter)
theorem smallToLiteralEight_π :
    small8.chainComplexπ CZ ≫ smallToLiteralEight = (integralRelativeChainSequence ({(0:V 8)}ᶜ)).g := by
  unfold smallToLiteralEight
  have e := SSetPair.chainComplexπ_naturality CZ (smallToFullIntersection (blockZero44 false) (blockZero44 true))
  have idmap : SSet.chainComplexMap (𝟙 ((fullIntersectionPair (blockZero44 false) (blockZero44 true)).right)) CZ = 𝟙 _ := ZF.map_id _
  change SSet.chainComplexMap (𝟙 ((fullIntersectionPair (blockZero44 false) (blockZero44 true)).right)) CZ ≫ _ = small8.chainComplexπ CZ ≫ _ at e
  rw [idmap,Category.id_comp] at e
  rw [←Category.assoc,←e,←Category.assoc,fullPairToLiteral_π]
  have aux {K J : Set (V 8)} (e : K = J) : (integralRelativeChainSequence Kᶜ).g ≫ eqToHom (congrArg (fun U : Set (V 8) => integralRelativeChains Uᶜ) e) = (integralRelativeChainSequence Jᶜ).g := by subst J;simp
  exact aux blockZero44_inter
theorem smallToLiteralEight_isIso (n : ℕ) : IsIso (HomologicalComplex.homologyMap smallToLiteralEight n) := by
  let h := mixedSupportIsoZ (blockZero44 false) (blockZero44 true) (blockZero44_closed false) (blockZero44_closed true) n
  letI : IsIso (HomologicalComplex.homologyMap (SSetPair.chainComplexMap (smallToFullIntersection (blockZero44 false) (blockZero44 true)) CZ) n) := h.isIso_hom
  unfold smallToLiteralEight
  simp only [HomologicalComplex.homologyMap_comp]
  infer_instance
#print axioms smallToLiteralEight_isIso
#print axioms smallToLiteralEight_π
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
