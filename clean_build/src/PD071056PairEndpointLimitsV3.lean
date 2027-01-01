import PD071056ActualAmbientReindexV2
import PD071056PairSupportIndex
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

instance supportPairIndexDecidableEq (Y : TopCat.{0}) (U V : Set Y) : DecidableEq (SupportPairIndex Y U V) :=
  Classical.decEq _

instance supportPairIndexDirected (Y : TopCat.{0}) (U V : Set Y) : IsDirectedOrder (SupportPairIndex Y U V) :=
  ⟨fun p r => by
    obtain ⟨K,hp,hr⟩ := exists_ge_ge p.1 r.1
    obtain ⟨L,lp,lr⟩ := exists_ge_ge p.2 r.2
    exact ⟨(K,L),⟨hp,lp⟩,⟨hr,lr⟩⟩⟩

/-- A single directed pair index is used for all four terms; the finite-stage groups remain ambient support cohomology. -/
abbrev pairEndpointLimit (Y : TopCat.{0}) (U V W : Set Y) (q : ℕ)
    (φ : SupportPairIndex Y U V →o AmbientSupportIndex Y W) : Type := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  exact Module.DirectLimit (fun p => AmbientDiagramStage Y W q (φ p))
    (reindexTransition (AmbientDiagramStage Y W q) (ambientDiagramTransition Y W q) φ)

def pairEndpointIntrinsicEquiv (Y : TopCat.{0}) [T2Space Y] (U V W : Set Y) (hW : IsOpen W) (q : ℕ)
    (φ : SupportPairIndex Y U V →o AmbientSupportIndex Y W)
    (cofinal : ∀ K, ∃ p, K ≤ φ p) :
    pairEndpointLimit Y U V W q φ ≃ₗ[ℚ] compactSupportCohomology (TopCat.of W) coeff q := by
  let : DecidableEq (SupportPairIndex Y U V) := supportPairIndexDecidableEq Y U V
  let : DecidableEq (AmbientSupportIndex Y W) := ambientDiagramIndexDecidableEq Y W
  exact (cofinalReindexEquiv (AmbientDiagramStage Y W q) (ambientDiagramTransition Y W q) φ cofinal).trans
    (intrinsicAmbientDiagramEquiv Y W hW q).symm

def supportPairLeft (Y : TopCat.{0}) (U V : Set Y) : SupportPairIndex Y U V →o AmbientSupportIndex Y U :=
  ⟨Prod.fst,fun _ _ h => h.1⟩
def supportPairRight (Y : TopCat.{0}) (U V : Set Y) : SupportPairIndex Y U V →o AmbientSupportIndex Y V :=
  ⟨Prod.snd,fun _ _ h => h.2⟩

def pairLeftIntrinsicEquiv (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (hU : IsOpen U) (q : ℕ) :
    pairEndpointLimit Y U V U q (supportPairLeft Y U V) ≃ₗ[ℚ]
      compactSupportCohomology (TopCat.of U) coeff q :=
  pairEndpointIntrinsicEquiv Y U V U hU q (supportPairLeft Y U V) (fun K =>
    ⟨(K,⟨⟨∅,isCompact_empty⟩,empty_subset V⟩),le_rfl⟩)

def pairRightIntrinsicEquiv (Y : TopCat.{0}) [T2Space Y] (U V : Set Y) (hV : IsOpen V) (q : ℕ) :
    pairEndpointLimit Y U V V q (supportPairRight Y U V) ≃ₗ[ℚ]
      compactSupportCohomology (TopCat.of V) coeff q :=
  pairEndpointIntrinsicEquiv Y U V V hV q (supportPairRight Y U V) (fun K =>
    ⟨(⟨⟨∅,isCompact_empty⟩,empty_subset U⟩,K),le_rfl⟩)

def pairUnionIntrinsicEquiv (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    pairEndpointLimit Y U V (U ∪ V) q (supportPairUnion Y U V) ≃ₗ[ℚ]
      compactSupportCohomology (TopCat.of (↥(U ∪ V : Set Y))) coeff q :=
  pairEndpointIntrinsicEquiv Y U V (U ∪ V) (hU.union hV) q (supportPairUnion Y U V)
    (supportPairUnion_cofinal Y U V hU hV)

def pairInterIntrinsicEquiv (Y : TopCat.{0}) [T2Space Y] (U V : Set Y)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    pairEndpointLimit Y U V (U ∩ V) q (supportPairInter Y U V) ≃ₗ[ℚ]
      compactSupportCohomology (TopCat.of (↥(U ∩ V : Set Y))) coeff q :=
  pairEndpointIntrinsicEquiv Y U V (U ∩ V) (hU.inter hV) q (supportPairInter Y U V)
    (supportPairInter_cofinal Y U V)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
