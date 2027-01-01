import P040DG11CoefficientContribution

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
variable {R : Type} [Ring R] (M : ModuleCat R)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The literal boundary-to-zero-complement map of the original source pair. -/
def relativeLocalizationPair (T Z : Set X) (h : T ⊆ Zᶜ) :
    TopPair.ofSubset (X:=TopCat.of X) T ⟶ PD05.supportPair Z :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of X)) h

def relativeLocalization (k : ℕ) (T Z : Set X) (h : T ⊆ Zᶜ) :
    (TopPair.ofSubset (X:=TopCat.of X) T).singularHomology (C:=ModuleCat R) M k →ₗ[R] supportH M k Z :=
  (TopPair.singularHomologyMap (relativeLocalizationPair T Z h) M k).hom

/-- The actual proper-relative product map, on its specified boundary pair. -/
def relativeSupportMapPair (T : Set X) (B : Set Y) (f : C(X,Y))
    (h : MapsTo f T Bᶜ) :
    TopPair.ofSubset (X:=TopCat.of X) T ⟶ PD05.supportPair B :=
  TopPair.ofSubsetMap (TopCat.ofHom f) h

def relativeSupportMap (k : ℕ) (T : Set X) (B : Set Y) (f : C(X,Y))
    (h : MapsTo f T Bᶜ) :
    (TopPair.ofSubset (X:=TopCat.of X) T).singularHomology (C:=ModuleCat R) M k →ₗ[R] supportH M k B :=
  (TopPair.singularHomologyMap (relativeSupportMapPair T B f h) M k).hom

/-- Functorial localization retains the original relative class and its
actual map to the target diagonal pair. -/
theorem relativeSupportMap_localization (k : ℕ) (T Z : Set X) (B : Set Y)
    (f : C(X,Y)) (hT : T ⊆ Zᶜ) (hZ : MapsTo f Zᶜ Bᶜ)
    (c : (TopPair.ofSubset (X:=TopCat.of X) T).singularHomology (C:=ModuleCat R) M k) :
    relativeSupportMap M k T B f (fun _ hx => hZ (hT hx)) c =
      supportMap M k Z B f hZ (relativeLocalization M k T Z hT c) := by
  let G := TopPair.singularHomologyFunctor M k
  have e : relativeLocalizationPair T Z hT ≫ supportMapPair Z B f hZ =
      relativeSupportMapPair T B f (fun _ hx => hZ (hT hx)) := by ext <;> rfl
  exact ConcreteCategory.congr_hom ((congrArg G.map e).symm.trans (G.map_comp _ _)) c

variable [T1Space X]

/-- Exact local-to-global Kronecker decomposition of the genuine relative
source class. This applies with T = ∂P×Q ∪ P×∂Q and f = (a,b), and never
replaces the relative input by a closed sphere or a fitted chain. -/
theorem relative_evaluation_local_sum (k : ℕ) (T Z : Set X) (fin : Z.Finite)
    [Fintype Z] [DecidableEq Z] (B : Set Y) (f : C(X,Y))
    (hT : T ⊆ Zᶜ) (hZ : MapsTo f Zᶜ Bᶜ)
    {V : Type} [AddCommGroup V] [Module R V]
    (evaluate : supportH M k B →ₗ[R] V)
    (c : (TopPair.ofSubset (X:=TopCat.of X) T).singularHomology (C:=ModuleCat R) M k) :
    evaluate (relativeSupportMap M k T B f (fun _ hx => hZ (hT hx)) c) =
      ∑ p : Z, evaluate (supportMap M k Z B f hZ
        (finitePointContribution M k Z fin p
          (supportRestriction M k (Set.singleton_subset_iff.mpr p.property)
            (relativeLocalization M k T Z hT c)))) := by
  rw [relativeSupportMap_localization]
  exact finite_support_evaluation_sum M k Z fin
    (evaluate.comp (supportMap M k Z B f hZ)) (relativeLocalization M k T Z hT c)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
