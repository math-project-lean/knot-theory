import P040DG03OriginalTube
import DG061025TrueNormalSupportV4

universe uRaw36

/-! Original DG04 representative independence on the same actual tube,
including the genuine first-coordinate support projection for each compact C. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8000
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
open DG01 DG01.RationalCap DG07 DG04Reentry1025 PD03Reentry1024

variable (Y : TopCat.{0}) [T2Space Y] (T : Set (Y × Y)) (C : Set Y)

def tubeDiagonalSupport : Set T := {q | q.val.1 = q.val.2}
def tubeBaseSupport : Set T := {q | q.val.1 ∈ C}

theorem tubeDiagonalSupport_closed : IsClosed (tubeDiagonalSupport Y T) :=
  isClosed_eq (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val)

theorem tubeBaseSupport_closed (hC : IsClosed C) : IsClosed (tubeBaseSupport Y T C) :=
  hC.preimage (continuous_fst.comp continuous_subtype_val)

def tubeFirstSupportPair :
    TopPair.ofSubset (X:=TopCat.of T) (tubeBaseSupport Y T C)ᶜ ⟶
      TopPair.ofSubset (X:=Y) Cᶜ :=
  TopPair.ofSubsetMap (tubeFirst T) (fun _ h => h)

def tubeFirstSupportHomology (k : ℕ) :
    ((qSubsetPair (tubeBaseSupport Y T C)ᶜ).chainComplex coeff).homology k ⟶
      ((qSubsetPair Cᶜ).chainComplex coeff).homology k :=
  HomologicalComplex.homologyMap (pairChainMap (tubeFirstSupportPair Y T C)) k

def TubeProjectedRepresentatives (hC : IsClosed C) (k : ℕ) : Prop :=
  ProjectedBothRepresentatives SC20.actual PD01Data.actual PD02Data.actual
    (TopCat.of T) (tubeDiagonalSupport Y T) (tubeBaseSupport Y T C)
    (tubeDiagonalSupport_closed Y T) (tubeBaseSupport_closed Y T C hC)
    k k (tubeFirstSupportHomology Y T C k)

theorem tubeProjectedRepresentatives (hC : IsClosed C) (k : ℕ) (hk : k=2 ∨ k=4) :
    TubeProjectedRepresentatives Y T C hC k := by
  have N : NormalPacket SC20.actual PD01Data.actual PD02Data.actual
      (TopCat.of T) (tubeDiagonalSupport Y T) (tubeBaseSupport Y T C)
      (tubeDiagonalSupport_closed Y T) (tubeBaseSupport_closed Y T C hC) k := by
    rcases hk with rfl | rfl
    · exact DG04Data.actual.normal_two _ _ _ _ _
    · exact DG04Data.actual.normal_four _ _ _ _ _
  exact projected_both SC20.actual PD01Data.actual PD02Data.actual _ _ _ _ _
    k k N.representatives (tubeFirstSupportHomology Y T C k)

theorem tube_support_intersection :
    fullUnionPair (TopCat.of T) (tubeDiagonalSupport Y T)ᶜ (tubeBaseSupport Y T C)ᶜ =
      qSubsetPair {q : T | q.val.1=q.val.2 ∧ q.val.1∈C}ᶜ := by
  change qSubsetPair ((tubeDiagonalSupport Y T)ᶜ ∪ (tubeBaseSupport Y T C)ᶜ) = _
  congr 1
  ext q
  classical
  simp [tubeDiagonalSupport,tubeBaseSupport]
  tauto

open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

theorem originalTube_compact_representative_independence
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
    (C : Set (doubleTop x d n hn)) (hC : IsCompact C) :
    letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
    TubeProjectedRepresentatives (doubleTop x d n hn)
      (P040DG03.originalTube x d n hn raw) C hC.isClosed 4 := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  exact tubeProjectedRepresentatives _ _ C hC.isClosed 4 (Or.inr rfl)

#print axioms tubeProjectedRepresentatives
#print axioms tube_support_intersection
#print axioms originalTube_compact_representative_independence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06
