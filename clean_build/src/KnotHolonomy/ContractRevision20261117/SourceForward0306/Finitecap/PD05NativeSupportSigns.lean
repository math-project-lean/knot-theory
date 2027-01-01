import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RationalAllPointSupportRestriction
import Mathlib.Algebra.Homology.HomologicalComplexLimits
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
abbrev supportPair (K : Set X) := TopPair.ofSubset (X := TopCat.of X) Kᶜ
abbrev supportChains (K : Set X) := (qSubsetPair Kᶜ).chainComplex coeff
abbrev supportH (n : ℕ) (K : Set X) := (supportPair K).singularHomology coeff n

def supportRestrictPair {K L : Set X} (h : L ⊆ K) : supportPair K ⟶ supportPair L :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (compl_subset_compl.mpr h)

def supportRestrictChain {K L : Set X} (h : L ⊆ K) : supportChains K ⟶ supportChains L :=
  SSetPair.chainComplexMap (TopPair.toSSetPair.map (supportRestrictPair h)) coeff

def supportRestrictH (n : ℕ) {K L : Set X} (h : L ⊆ K) : supportH n K ⟶ supportH n L :=
  TopPair.singularHomologyMap (supportRestrictPair h) coeff n

theorem supportRestrictPair_comp {B K L : Set X} (bk : K ⊆ B) (kl : L ⊆ K) :
    supportRestrictPair bk ≫ supportRestrictPair kl = supportRestrictPair (kl.trans bk) := by ext <;> rfl

theorem supportRestrictChain_comp {B K L : Set X} (bk : K ⊆ B) (kl : L ⊆ K) :
    supportRestrictChain bk ≫ supportRestrictChain kl = supportRestrictChain (kl.trans bk) := by
  let G := TopPair.toSSetPair ⋙ (SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff
  exact (G.map_comp _ _).symm.trans (congrArg G.map (supportRestrictPair_comp bk kl))

theorem supportRestrictH_comp (n : ℕ) {B K L : Set X} (bk : K ⊆ B) (kl : L ⊆ K) :
    supportRestrictH n bk ≫ supportRestrictH n kl = supportRestrictH n (kl.trans bk) := by
  let G := TopPair.singularHomologyFunctor coeff n
  exact (G.map_comp _ _).symm.trans (congrArg G.map (supportRestrictPair_comp bk kl))

def nativeChainT (K L : Set X) :
    supportChains (K ∪ L) ⟶ supportChains K ⊞ supportChains L :=
  biprod.lift (supportRestrictChain Set.subset_union_left) (-supportRestrictChain Set.subset_union_right)

def nativeChainF (K L : Set X) :
    supportChains K ⊞ supportChains L ⟶ supportChains (K ∩ L) :=
  biprod.desc (supportRestrictChain Set.inter_subset_left) (supportRestrictChain Set.inter_subset_right)

/-- This is the signed comparison of the two copies; the first copy does not
change orientation. -/
def nativeChainS (K L : Set X) :
    supportChains K ⊞ supportChains L ⟶ supportChains K ⊞ supportChains L :=
  biprod.map (𝟙 _) (-𝟙 _)

theorem nativeChainS_sq (K L : Set X) : nativeChainS K L ≫ nativeChainS K L = 𝟙 _ := by
  apply biprod.hom_ext <;> simp [nativeChainS,Category.assoc]

theorem nativeChainTF_zero (K L : Set X) : nativeChainT K L ≫ nativeChainF K L = 0 := by
  simp only [nativeChainT,nativeChainF,biprod.lift_desc,Preadditive.neg_comp,
    supportRestrictChain_comp,add_neg_cancel]

def nativeHomologyT (n : ℕ) (K L : Set X) :
    supportH n (K ∪ L) ⟶ supportH n K ⊞ supportH n L :=
  biprod.lift (supportRestrictH n Set.subset_union_left) (-supportRestrictH n Set.subset_union_right)

def nativeHomologyF (n : ℕ) (K L : Set X) :
    supportH n K ⊞ supportH n L ⟶ supportH n (K ∩ L) :=
  biprod.desc (supportRestrictH n Set.inter_subset_left) (supportRestrictH n Set.inter_subset_right)

def nativeHomologyS (n : ℕ) (K L : Set X) :
    supportH n K ⊞ supportH n L ⟶ supportH n K ⊞ supportH n L :=
  biprod.map (𝟙 _) (-𝟙 _)

theorem nativeHomologyTF_zero (n : ℕ) (K L : Set X) :
    nativeHomologyT n K L ≫ nativeHomologyF n K L = 0 := by
  simp only [nativeHomologyT,nativeHomologyF,biprod.lift_desc,Preadditive.neg_comp,
    supportRestrictH_comp,add_neg_cancel]

theorem nativeHomology_perfect_sign (n : ℕ) (K L : Set X) :
    nativeHomologyT n K L ≫ nativeHomologyS n K L =
      biprod.lift (supportRestrictH n Set.subset_union_left) (supportRestrictH n Set.subset_union_right) := by
  apply biprod.hom_ext <;> simp [nativeHomologyT,nativeHomologyS,Category.assoc]

#print axioms nativeChainTF_zero
#print axioms nativeChainS_sq
#print axioms nativeHomologyTF_zero
#print axioms nativeHomology_perfect_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
