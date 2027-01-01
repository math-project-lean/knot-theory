import KnotHolonomy.ContractRevision20261109.SourceActualCapSlitTopology
import KnotHolonomy.ContractRevision20261109.SourceCoverSheetHomeomorph
import KnotHolonomy.ContractRevision20261109.SourceActualCapCyclicFibers

/-! The SAME original cyclic cover over the actual radial slit is the
disjoint union of exactly n open contractible sheets, for n>0 including1.
The construction uses the literal projection, original slit, and actual
fibres. It does not assert curtain thickening or branched-cap H2. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSlitSheets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapSlitContraction
open SourceActualCapSlitTopology SourceActualCapCyclicCover SourceActualCapCyclicFibers
open SourceSimplyConnectedCoverSheets SourceCoverSheetHomeomorph
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

local instance : SimplyConnectedSpace (SourceCapSlit x d) := sourceCapSlit_simplyConnected x d
local instance : LocallyPathConnectedSpace (SourceCapSlit x d) := sourceCapSlit_locallyPathConnected x d

abbrev CapSlitCoverFiber (n : ℕ) :=
  capCyclicCoverProjection x d n ⁻¹' {sourceCapSlitInclusion x d (sourceCapSlitOrigin x d)}

def capSlitSheet (n : ℕ) (e : CapSlitCoverFiber x d n) :
    C(SourceCapSlit x d, CapCyclicComplementCover x d n) :=
  coveringSheet (capCyclicCoverProjection_isCovering x d n)
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d) e

theorem capSlitSheet_base (n : ℕ) (e : CapSlitCoverFiber x d n) :
    capSlitSheet x d n e (sourceCapSlitOrigin x d)=e.val :=
  coveringSheet_base (capCyclicCoverProjection_isCovering x d n)
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d) e

theorem capSlitSheet_projection (n : ℕ) (e : CapSlitCoverFiber x d n) :
    capCyclicCoverProjection x d n ∘ capSlitSheet x d n e=sourceCapSlitInclusion x d :=
  coveringSheet_projection (capCyclicCoverProjection_isCovering x d n)
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d) e

theorem capSlitSheet_isOpenEmbedding (n : ℕ) (e : CapSlitCoverFiber x d n) :
    IsOpenEmbedding (capSlitSheet x d n e) :=
  coveringSheet_isOpenEmbedding (capCyclicCoverProjection_isCovering x d n)
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d)
    (sourceCapSlitInclusion_isOpenEmbedding x d) e

def capSlitSheetHomeomorph (n : ℕ) (e : CapSlitCoverFiber x d n) :
    SourceCapSlit x d ≃ₜ range (capSlitSheet x d n e) :=
  (capSlitSheet_isOpenEmbedding x d n e).isEmbedding.toHomeomorph

theorem capSlitSheet_contractible (n : ℕ) (e : CapSlitCoverFiber x d n) :
    ContractibleSpace (range (capSlitSheet x d n e)) :=
  (capSlitSheetHomeomorph x d n e).contractibleSpace_iff.mp (sourceCapSlit_contractible x d)

theorem capSlitSheet_pairwise_disjoint (n : ℕ) :
    Pairwise (fun e b : CapSlitCoverFiber x d n =>
      Disjoint (range (capSlitSheet x d n e)) (range (capSlitSheet x d n b))) := by
  intro e b heb
  exact coveringSheet_ranges_disjoint (capCyclicCoverProjection_isCovering x d n)
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d)
    (sourceCapSlitInclusion_injective x d) e b heb

def capCoverSlitSet (n : ℕ) : Set (CapCyclicComplementCover x d n) :=
  capCyclicCoverProjection x d n ⁻¹' range (sourceCapSlitInclusion x d)

theorem capCoverSlitSet_isOpen (n : ℕ) : IsOpen (capCoverSlitSet x d n) :=
  (sourceCapSlitInclusion_range_open x d).preimage (capCyclicCoverProjection_continuous x d n)

theorem capSlitSheet_union (n : ℕ) :
    (⋃ e : CapSlitCoverFiber x d n, range (capSlitSheet x d n e))=capCoverSlitSet x d n :=
  coveringSheet_ranges_union (capCyclicCoverProjection_isCovering x d n)
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d)

def capSlitSheetsHomeomorph (n : ℕ) :
    CapSlitCoverFiber x d n × SourceCapSlit x d ≃ₜ capCoverSlitSet x d n :=
  coveringSheetsHomeomorph (capCyclicCoverProjection_isCovering x d n)
    (sourceCapSlitInclusion x d) (sourceCapSlitOrigin x d)
    (sourceCapSlitInclusion_isOpenEmbedding x d)

theorem capSlitSheetsHomeomorph_value (n : ℕ)
    (q : CapSlitCoverFiber x d n × SourceCapSlit x d) :
    (capSlitSheetsHomeomorph x d n q).val=capSlitSheet x d n q.1 q.2 := rfl

theorem capSlitSheet_index_card (n : ℕ) (hn : 0<n) : Nat.card (CapSlitCoverFiber x d n)=n :=
  capCyclicFiber_card x d n hn _

theorem capSlitSheet_index_finite (n : ℕ) (hn : 0<n) : Finite (CapSlitCoverFiber x d n) :=
  capCyclicFiber_finite x d n hn _

#print axioms capSlitSheet_pairwise_disjoint
#print axioms capSlitSheet_contractible
#print axioms capSlitSheetsHomeomorph
#print axioms capSlitSheet_index_card
end KnotHolonomy.ContractRevision20261109.SourceActualCapSlitSheets
