import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05FiniteFromPD04
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace PD05
open PD04

/-- The signs and exactness refer to the literal support pair chains and their
literal homology. They do not define an alternative carrier. -/
def SignedSupportMV : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] (K L : Set X), IsCompact K → IsCompact L → ∀ n : ℕ,
    nativeChainT K L = biprod.lift (supportRestrictChain subset_union_left)
      (-supportRestrictChain subset_union_right) ∧
    nativeChainF K L = biprod.desc (supportRestrictChain inter_subset_left)
      (supportRestrictChain inter_subset_right) ∧
    nativeChainS K L = biprod.map (𝟙 _) (-𝟙 _) ∧
    nativeChainS K L ≫ nativeChainS K L = 𝟙 _ ∧
    nativeChainT K L ≫ nativeChainF K L = 0 ∧
    nativeHomologyT n K L = biprod.lift (supportRestrictH n subset_union_left)
      (-supportRestrictH n subset_union_right) ∧
    nativeHomologyF n K L = biprod.desc (supportRestrictH n inter_subset_left)
      (supportRestrictH n inter_subset_right) ∧
    nativeHomologyS n K L = biprod.map (𝟙 _) (-𝟙 _) ∧
    nativeHomologyT n K L ≫ nativeHomologyS n K L =
      biprod.lift (supportRestrictH n subset_union_left) (supportRestrictH n subset_union_right) ∧
    nativeHomologyT n K L ≫ nativeHomologyF n K L = 0 ∧
    (actualSupportHomologyRow K L n).Exact

/-- No sign remains on either ordinary restriction of the glued class. -/
def SignedOverlapGluing : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] (K L : Set X), IsCompact K → IsCompact L → ∀ n : ℕ,
    Subsingleton (supportH (n+1) (K ∩ L)) →
    ∀ (a : supportH n K) (b : supportH n L),
      supportRestriction n inter_subset_left a = supportRestriction n inter_subset_right b →
      ∃! c : supportH n (K ∪ L),
        supportRestriction n subset_union_left c = a ∧ supportRestriction n subset_union_right c = b

def FiniteAt (n : ℕ) (μ : integralLocalHomology n (0:V n)) : Prop :=
  ∀ {X J : Type} [TopologicalSpace X] [T2Space X] [DecidableEq J]
    (a : X → OpenPartialHomeomorph X (V n)) (ac : ∀ p, p ∈ (a p).source)
    (K : J → Set X), (∀ i, IsCompact (K i)) → SignedFiniteChartGeometry a K → ∀ s : Finset J,
      let T := ⋃ i ∈ s, K i
      (∀ k, n < k → Subsingleton (supportH k T)) ∧ allPointRestrictionInjective n T ∧
      ∃! z : supportH n T, positiveReadback n (primitivePointOrientation n μ a ac) z

def PositiveRestriction : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (n : ℕ) (ori : ∀ p : X, supportH n ({p} : Set X))
    {K L : Set X} (h : L ⊆ K) {u : supportH n K}, positiveReadback n ori u →
      positiveReadback n ori (supportRestriction n h u)
end PD05

/-- Original bounded PD05. The dimension-parametric construction is used on
the exact PD04 primitives in dimension two, four, and ordered product eight.
All positivity is tested on the actual point restriction maps. -/
structure PD05Data : Prop where
  pairMV : PD05.SignedSupportMV
  overlapGlue : PD05.SignedOverlapGluing
  positive2 : PD05.FiniteAt 2 PD04.literalPlaneTwo
  positive4 : PD05.FiniteAt 4 PD04.literalFourClass
  positive8 : PD05.FiniteAt 8 PD04.literalEightClass
  noSignUnderRestriction : PD05.PositiveRestriction

namespace PD05
open PD04

private theorem actual_pairMV : SignedSupportMV := by
  intro X top t2 K L hK hL n
  exact ⟨rfl,rfl,rfl,nativeChainS_sq K L,nativeChainTF_zero K L,rfl,rfl,rfl,
    nativeHomology_perfect_sign n K L,nativeHomologyTF_zero n K L,
    actualSupportHomologyRow_exact K L hK.isClosed hL.isClosed n⟩

private theorem actual_overlapGlue : SignedOverlapGluing := by
  intro X top t2 K L hK hL n hI a b eq
  exact native_support_glue K L hK.isClosed hL.isClosed n hI a b eq

private theorem actual_positive2 (D : PD04Data) : FiniteAt 2 literalPlaneTwo := by
  intro X J top t2 dec a ac K kc st s
  exact actual_finite_support_from_PD04 0 (by simp) literalPlaneTwo
    D.positive2 a ac K kc st s

private theorem actual_positive4 (D : PD04Data) : FiniteAt 4 literalFourClass := by
  intro X J top t2 dec a ac K kc st s
  exact actual_finite_support_from_PD04 2 (by simp [V]) literalFourClass
    D.positive4 a ac K kc st s

private theorem actual_positive8 (D : PD04Data) : FiniteAt 8 literalEightClass := by
  intro X J top t2 dec a ac K kc st s
  exact actual_finite_support_from_PD04 6 (by simp [V]) literalEightClass
    D.positive8 a ac K kc st s

private theorem actual_positiveRestriction : PositiveRestriction := by
  intro X top n ori K L h u hu
  exact restricted_positiveReadback n ori h hu

theorem actualFromPD04 (D : PD04Data) : PD05Data :=
  ⟨actual_pairMV,actual_overlapGlue,actual_positive2 D,actual_positive4 D,
    actual_positive8 D,actual_positiveRestriction⟩

theorem actual : PD05Data := actualFromPD04 PD04.actual

#print axioms actualFromPD04
#print axioms actual
end PD05
end KnotHolonomy.ContractRevision20261117.SourceForward0306
