import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05NativeSupportSigns
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set CategoryTheory TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X : TopCat.{0}}
abbrev singularAmbient := toSSet.obj X
def denominatorInclusion (K : Set X) : toSSet.obj (TopCat.of ↥Kᶜ) ⟶ singularAmbient (X:=X) :=
  toSSet.map (ofHom (ContinuousMap.subtypeVal Kᶜ))
def denominatorSubcomplex (K : Set X) : (singularAmbient (X:=X)).Subcomplex :=
  SSet.Subcomplex.range (denominatorInclusion K)

theorem denominatorSubcomplex_union (K L : Set X) :
    denominatorSubcomplex (K ∪ L) = denominatorSubcomplex K ⊓ denominatorSubcomplex L := by
  ext m σ
  change (σ ∈ (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal (K ∪ L)ᶜ)))).obj m) ↔
    (σ ∈ (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal Kᶜ)))).obj m ∧
     σ ∈ (SSet.Subcomplex.range (toSSet.map (ofHom (ContinuousMap.subtypeVal Lᶜ)))).obj m)
  rw [mem_range_toSSet_subtypeVal_iff (X:=X) (K ∪ L)ᶜ,mem_range_toSSet_subtypeVal_iff (X:=X) Kᶜ,
    mem_range_toSSet_subtypeVal_iff (X:=X) Lᶜ,Set.compl_union]
  exact Set.subset_inter_iff

#print axioms denominatorSubcomplex_union
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
