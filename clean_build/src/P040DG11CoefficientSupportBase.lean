import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SupportMVGluing

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function CategoryTheory Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient

variable {R : Type} [Ring R] (M : ModuleCat R)
variable {X : Type} [TopologicalSpace X]

/-- The same literal support pair, retaining arbitrary original coefficients. -/
abbrev supportH (n : ℕ) (K : Set X) := (PD05.supportPair K).singularHomology M n

def supportRestrictH (n : ℕ) {K L : Set X} (h : L ⊆ K) :
    supportH M n K ⟶ supportH M n L :=
  TopPair.singularHomologyMap (PD05.supportRestrictPair h) M n

abbrev supportRestriction (n : ℕ) {K L : Set X} (h : L ⊆ K) :=
  (supportRestrictH M n h).hom

theorem supportRestrictH_comp (n : ℕ) {B K L : Set X} (bk : K ⊆ B) (kl : L ⊆ K) :
    supportRestrictH M n bk ≫ supportRestrictH M n kl =
      supportRestrictH M n (kl.trans bk) := by
  let G := TopPair.singularHomologyFunctor M n
  exact (G.map_comp _ _).symm.trans (congrArg G.map (PD05.supportRestrictPair_comp bk kl))

theorem supportRestriction_comp (n : ℕ) {B K L : Set X} (bk : K ⊆ B) (kl : L ⊆ K)
    (x : supportH M n B) :
    supportRestriction M n kl (supportRestriction M n bk x) =
      supportRestriction M n (kl.trans bk) x :=
  ConcreteCategory.congr_hom (supportRestrictH_comp M n bk kl) x

theorem supportRestriction_self (n : ℕ) (K : Set X) (z : supportH M n K) :
    supportRestriction M n (Set.Subset.refl K) z = z := by
  have e : PD05.supportRestrictPair (Set.Subset.refl K) = 𝟙 (PD05.supportPair K) := by
    ext <;> rfl
  have h := congrArg (TopPair.singularHomologyFunctor M n).map e
  rw [CategoryTheory.Functor.map_id] at h
  exact ConcreteCategory.congr_hom h z

/-- The actual full pair has zero homology, proved by factoring its identity
through its denominator, for any fixed module of coefficients. -/
theorem support_empty_subsingleton (n : ℕ) :
    Subsingleton (supportH M n (∅ : Set X)) := by
  unfold supportH PD05.supportPair
  rw [compl_empty]
  let P := TopPair.ofSubset (X := TopCat.of X) (univ : Set X)
  let g : TopCat.of X ⟶ TopCat.of (univ : Set X) :=
    TopCat.ofHom ⟨fun x => ⟨x,mem_univ _⟩, continuous_id.subtype_mk _⟩
  have hz := TopPair.singularHomologyMap_eq_zero_of_fac (𝟙 P) M g
    (by ext x; rfl) n
  have hi : TopPair.singularHomologyMap (𝟙 P) M n = 𝟙 _ :=
    (TopPair.singularHomologyFunctor M n).map_id P
  rw [hi] at hz
  constructor
  intro a b
  have ha : a = 0 := ConcreteCategory.congr_hom hz a
  have hb : b = 0 := ConcreteCategory.congr_hom hz b
  exact ha.trans hb.symm

def nativeHomologyT (n : ℕ) (K L : Set X) :
    supportH M n (K ∪ L) ⟶ supportH M n K ⊞ supportH M n L :=
  biprod.lift (supportRestrictH M n Set.subset_union_left)
    (-supportRestrictH M n Set.subset_union_right)

def nativeHomologyF (n : ℕ) (K L : Set X) :
    supportH M n K ⊞ supportH M n L ⟶ supportH M n (K ∩ L) :=
  biprod.desc (supportRestrictH M n Set.inter_subset_left)
    (supportRestrictH M n Set.inter_subset_right)

theorem nativeHomologyTF_zero (n : ℕ) (K L : Set X) :
    nativeHomologyT M n K L ≫ nativeHomologyF M n K L = 0 := by
  simp only [nativeHomologyT,nativeHomologyF,biprod.lift_desc,Preadditive.neg_comp,
    supportRestrictH_comp,add_neg_cancel]

def supportHomologyRow (n : ℕ) (K L : Set X) :=
  ShortComplex.mk (nativeHomologyT M n K L) (nativeHomologyF M n K L)
    (nativeHomologyTF_zero M n K L)

/-- Complement De Morgan isomorphisms keep the ambient map literally identity. -/
def complementUnionIso (K L : Set X) :
    PD05.supportPair (K ∪ L) ≅ TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∩ Lᶜ) where
  hom := TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (by
    intro x hx
    exact ⟨fun hk => hx (Or.inl hk),fun hl => hx (Or.inr hl)⟩)
  inv := TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (by
    intro x hx hkl
    exact hkl.elim hx.1 hx.2)
  hom_inv_id := by ext <;> rfl
  inv_hom_id := by ext <;> rfl

def complementInterIso (K L : Set X) :
    PD05.supportPair (K ∩ L) ≅ TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∪ Lᶜ) where
  hom := TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (by
    classical
    intro x hx
    by_cases hk : x ∈ K
    · exact Or.inr (fun hl => hx ⟨hk,hl⟩)
    · exact Or.inl hk)
  inv := TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (by
    intro x hx hkl
    exact hx.elim (fun hk => hk hkl.1) (fun hl => hl hkl.2))
  hom_inv_id := by ext <;> rfl
  inv_hom_id := by ext <;> rfl

def complementUnionHIso (n : ℕ) (K L : Set X) :
    supportH M n (K ∪ L) ≅ (TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∩ Lᶜ)).singularHomology M n :=
  (TopPair.singularHomologyFunctor M n).mapIso (complementUnionIso K L)

def complementInterHIso (n : ℕ) (K L : Set X) :
    supportH M n (K ∩ L) ≅ (TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∪ Lᶜ)).singularHomology M n :=
  (TopPair.singularHomologyFunctor M n).mapIso (complementInterIso K L)


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
