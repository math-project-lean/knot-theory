import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualRelativeSubdivision
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05AmbientSmallDenominator
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X : Type} [TopologicalSpace X] (K L : Set X)
local notation "W" => unionDenominator K L
local notation "P" => smallIntersectionPair K L
local notation "D" => ambientSmallDenominator (X:=TopCat.of X) K L

theorem smallDenominator_ambientRange :
    SSet.Subcomplex.range (P).hom = D := by
  ext n σ
  change (∃ s : (smallUnionDenominator K L).obj n,
    (toSSet.map (ofHom (ContinuousMap.subtypeVal ((K ∩ L)ᶜ)))).app n s.val = σ) ↔
    σ ∈ (D).obj n
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff W _ s.val).mp s.property
    apply (mem_smallSingularSubcomplex_iff (TopCat.of X) _ _).mpr
    refine ⟨i,?_⟩
    intro u hu
    obtain ⟨t,rfl⟩ := hu
    fin_cases i
    · exact hi (mem_range_self t)
    · exact hi (mem_range_self t)
  · intro hs
    obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff (TopCat.of X) _ σ).mp hs
    have hfull : range ⇑((TopCat.of X).toSSetObjEquiv n σ) ⊆ (K ∩ L)ᶜ := by
      intro u hu hu'
      fin_cases i
      · exact hi hu hu'.1
      · exact hi hu hu'.2
    have hm := (mem_range_toSSet_subtypeVal_iff (X:=TopCat.of X) ((K∩L)ᶜ) n σ).mpr hfull
    obtain ⟨s,hs⟩ := hm
    refine ⟨⟨s,?_⟩,hs⟩
    apply (mem_smallSingularSubcomplex_iff W _ s).mpr
    refine ⟨i,?_⟩
    intro u hu
    obtain ⟨t,rfl⟩ := hu
    have e : ((TopCat.of X).toSSetObjEquiv n σ) t = ((W).toSSetObjEquiv n s t).val := by
      rw [←hs]
      rfl
    have h := hi (mem_range_self t)
    rw [e] at h
    fin_cases i
    · exact h
    · exact h

#print axioms smallDenominator_ambientRange
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
