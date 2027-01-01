import KnotHolonomy.ContractRevision20261109.SourceSubgroupCovering
import KnotHolonomy.ContractRevision20261109.SourceActualCapComplementConnected
import KnotHolonomy.ContractRevision20261109.SourceActualCapComplementLocalTopology
import KnotHolonomy.ContractRevision20261109.SourcePositiveMeridianCharacter
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
The actual original cap complement, the internally supplied integral linking
character, and its modulo-n kernel define an actual based-path quotient cover.
The same positive original meridian has residue +1. No character, path
connectedness, local topology, or cyclicity of the entire fundamental group
is introduced as an input. Fibre degree and native normal identification are
separate subsequent conclusions, not assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCyclicCover
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapPositiveMeridian
open SourceActualCapMeridianClock SourcePositiveMeridianCharacter
open SourceActualCapComplementConnected SourceActualCapComplementLocalTopology
open SourceSubgroupCovering TauCeti TauCeti.UniversalCover

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capComplement_semilocallySimplyConnected :
    SemilocallySimplyConnectedSpace (SourceCapComplement x d) := by
  apply SemilocallySimplyConnectedSpace.of_forall_exists_mem_nhds_isSimplyConnected
  intro q
  obtain ⟨V,hV,hqV,-,hsc⟩ := sourceCapComplement_simplyConnected_neighborhood x d q univ univ_mem
  exact ⟨V,hV.mem_nhds hqV,hsc⟩

local instance : PathConnectedSpace (SourceCapComplement x d) :=
  sourceCapComplement_pathConnected x d
local instance : LocallyPathConnectedSpace (SourceCapComplement x d) :=
  sourceCapComplement_locallyPathConnected x d
local instance : SemilocallySimplyConnectedSpace (SourceCapComplement x d) :=
  capComplement_semilocallySimplyConnected x d

def capModuloCharacter (n : ℕ) :
    FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d) →*
      Multiplicative (ZMod n) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp (capLinkingCharacter x d)

theorem capModuloCharacter_value (n : ℕ)
    (g : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :
    capModuloCharacter x d n g =
      Multiplicative.ofAdd ((Multiplicative.toAdd (capLinkingCharacter x d g) : ℤ) : ZMod n) := rfl

theorem capModuloCharacter_positive (n : ℕ) :
    capModuloCharacter x d n (capPositiveMeridianClass x d) =
      Multiplicative.ofAdd (1 : ZMod n) := by
  rw [capModuloCharacter_value,capLinkingCharacter_positive]
  simp

theorem capModuloCharacter_surjective (n : ℕ) : Surjective (capModuloCharacter x d n) := by
  intro z
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (n := n) (Multiplicative.toAdd z)
  obtain ⟨g,hg⟩ := capLinkingCharacter_surjective x d (Multiplicative.ofAdd k)
  refine ⟨g,?_⟩
  rw [capModuloCharacter_value,hg]
  change Multiplicative.ofAdd (k : ZMod n) = z
  exact congrArg Multiplicative.ofAdd hk

def capCyclicSubgroup (n : ℕ) :
    Subgroup (FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :=
  (capModuloCharacter x d n).ker

instance capCyclicSubgroup_normal (n : ℕ) : (capCyclicSubgroup x d n).Normal := by
  change ((capModuloCharacter x d n).ker).Normal
  infer_instance

theorem capCyclicSubgroup_mem_iff (n : ℕ)
    (g : FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d)) :
    g∈capCyclicSubgroup x d n ↔ (n : ℤ)∣Multiplicative.toAdd (capLinkingCharacter x d g) := by
  change capModuloCharacter x d n g=1 ↔ _
  rw [capModuloCharacter_value]
  change ((Multiplicative.toAdd (capLinkingCharacter x d g) : ℤ) : ZMod n)=0 ↔ _
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

def capCyclicQuotientEquiv (n : ℕ) :
    FundamentalGroup (SourceCapComplement x d) (capMeridianBasepoint x d) ⧸
      capCyclicSubgroup x d n ≃* Multiplicative (ZMod n) :=
  QuotientGroup.quotientKerEquivOfSurjective (capModuloCharacter x d n)
    (capModuloCharacter_surjective x d n)

abbrev CapCyclicComplementCover (n : ℕ) :=
  SubgroupQuotient (capMeridianBasepoint x d) (capCyclicSubgroup x d n)

def capCyclicCoverProjection (n : ℕ) : CapCyclicComplementCover x d n → SourceCapComplement x d :=
  subgroupQuotientProj (capMeridianBasepoint x d) (capCyclicSubgroup x d n)

def capCyclicCoverBasepoint (n : ℕ) : CapCyclicComplementCover x d n :=
  SubgroupQuotient.basepoint (capMeridianBasepoint x d) (capCyclicSubgroup x d n)

theorem capCyclicCoverProjection_basepoint (n : ℕ) :
    capCyclicCoverProjection x d n (capCyclicCoverBasepoint x d n)=capMeridianBasepoint x d :=
  subgroupQuotientProj_basepoint _ _

theorem capCyclicCoverProjection_continuous (n : ℕ) : Continuous (capCyclicCoverProjection x d n) :=
  continuous_subgroupQuotientProj _ _

theorem capCyclicCoverProjection_isCovering (n : ℕ) : IsCoveringMap (capCyclicCoverProjection x d n) :=
  subgroupProjection_isCovering _ _

theorem capCyclicCoverProjection_surjective (n : ℕ) : Surjective (capCyclicCoverProjection x d n) :=
  subgroupQuotientProj_surjective _ _

theorem capCyclicComplementCover_pathConnected (n : ℕ) :
    PathConnectedSpace (CapCyclicComplementCover x d n) :=
  (Quotient.mk'_surjective (s := MulAction.orbitRel (capCyclicSubgroup x d n)
      (UniversalCover (capMeridianBasepoint x d)))).pathConnectedSpace continuous_quotient_mk'

#print axioms capComplement_semilocallySimplyConnected
#print axioms capModuloCharacter_positive
#print axioms capCyclicSubgroup_mem_iff
#print axioms capCyclicCoverProjection_isCovering
#print axioms capCyclicCoverProjection_surjective
#print axioms capCyclicComplementCover_pathConnected
end KnotHolonomy.ContractRevision20261109.SourceActualCapCyclicCover
