import P040ProductExcision
import P040DG03ThomCochain
import P040DG06CapClosed

universe uRaw36

/-! The fixed relative positive product cycle and a literal absolute chain
representative on the same original DG02 tube. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 DG01.RationalCap DG07 P040DG03

theorem homologyCycle_exists (P : TopPair.{0}) (Z : (relQ P).homology 8) :
    ∃ z : (relQ P).cycles 8, ((relQ P).homologyπ 8).hom z = Z := by
  obtain ⟨a,ha,h⟩ := HomologicalComplex.exists_homologyπ_moduleCatCyclesMk_eq
    (relQ P) 7 (by simp) Z
  exact ⟨(relQ P).moduleCatCyclesMk a 7 (by simp) ha,h⟩

theorem absoluteRepresentative_exists (P : TopPair.{0}) (z : (relQ P).cycles 8) :
    ∃ c : (awQChains P.right).X 8,
      (pairπ P 8).hom c = ((relQ P).iCycles 8).hom z := by
  letI := pairπ_epi P 8
  exact (ModuleCat.epi_iff_surjective (pairπ P 8)).mp inferInstance _

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "T" => originalTube x d n hn raw
local notation "P" => tubeDiagonalPair T

theorem originalTube_diagonal_subset : originalDiagonal x d n hn ⊆ T := by
  intro p hp
  rcases p with ⟨a,b⟩
  change a = b at hp
  cases hp
  exact originalTube_diagonal x d n hn raw a

def originalTubeProductClass : (relQ P).homology 8 :=
  Classical.choose (originalPositiveProductClass_exists x d n hn raw T
    (originalTube_open x d n hn raw) (originalTube_diagonal_subset x d n hn raw))

theorem originalTubeProductClass_positive :
    OriginalPositiveProductClass x d n hn T (originalTubeProductClass x d n hn raw) :=
  Classical.choose_spec (originalPositiveProductClass_exists x d n hn raw T
    (originalTube_open x d n hn raw) (originalTube_diagonal_subset x d n hn raw))

def originalTubeProductCycle : (relQ P).cycles 8 :=
  Classical.choose (homologyCycle_exists P (originalTubeProductClass x d n hn raw))

theorem originalTubeProductCycle_class :
    ((relQ P).homologyπ 8).hom (originalTubeProductCycle x d n hn raw) =
      originalTubeProductClass x d n hn raw :=
  Classical.choose_spec (homologyCycle_exists P (originalTubeProductClass x d n hn raw))

theorem originalTubeProductCycle_positive :
    OriginalPositiveProductClass x d n hn T
      (((relQ P).homologyπ 8).hom (originalTubeProductCycle x d n hn raw)) := by
  rw [originalTubeProductCycle_class]
  exact originalTubeProductClass_positive x d n hn raw

def originalTubeProductRepresentative : (awQChains (TopCat.of T)).X 8 :=
  Classical.choose (absoluteRepresentative_exists P (originalTubeProductCycle x d n hn raw))

theorem originalTubeProductRepresentative_readback :
    (pairπ P 8).hom (originalTubeProductRepresentative x d n hn raw) =
      ((relQ P).iCycles 8).hom (originalTubeProductCycle x d n hn raw) :=
  Classical.choose_spec (absoluteRepresentative_exists P (originalTubeProductCycle x d n hn raw))

theorem originalTubeProductCap_closed :
    ((awQChains (TopCat.of T)).d 4 3).hom
      (tubeThomCap T (originalTubeThomCochain x d n hn raw)
        (originalTubeProductRepresentative x d n hn raw)) = 0 :=
  P040DG06.originalTubeThomCap_closed T (originalTubeThomCochain x d n hn raw)
    (originalTubeThomCochain_closed x d n hn raw) (originalTubeProductCycle x d n hn raw)
    (originalTubeProductRepresentative x d n hn raw) (originalTubeProductRepresentative_readback x d n hn raw)

#print axioms originalTubeProductCycle_positive
#print axioms originalTubeProductRepresentative_readback
#print axioms originalTubeProductCap_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Product
