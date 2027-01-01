import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualTwoCapSeamTopology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01FullCapDeckConstraints
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier
open SourceActualCapSphereCoordinates
open SourceCapFullDiskTransition
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

/-- Literal pullback of the ACTUAL filled cap projection over the original
outgoing collar. No covering or seam-map existence field is assumed. -/
abbrev ActualOutgoingFilledSeam (n : ℕ) :=
  {z : (UnitS3 × capAttachmentTimeOpen x d) × CapFilledCarrier x d n //
    (capBranchedProjection x d n z.2).val=(capAttachmentCapPoint x d z.1).val}

def actualOutgoingFilledOriginal (n : ℕ) (z : ActualOutgoingFilledSeam x d n) :
    capAttachmentOriginalPiece x d G := capAttachmentOriginalPoint x d G z.val.1

theorem actualOutgoingFilledOriginal_axis_iff (n : ℕ) (z : ActualOutgoingFilledSeam x d n) :
    (actualOutgoingFilledOriginal x d G n z).val ∈ range (Completion.surfaceMap d.disk) ↔
      z.val.2 ∈ range (capBranchInclusion x d n) := by
  have h := capBranchedProjection_divisor_iff x d n z.val.2
  rw [z.property] at h
  exact (actualCapAttachment_divisor_iff x d G z.val.1).symm.trans h

def actualOutgoingFilledPositive (n : ℕ) (z : ActualOutgoingFilledSeam x d n) :
    ActualOutgoingFilledSeam x d n :=
  ⟨(z.val.1,capFilledPositiveDeck x d n z.val.2),by
    rw [actualFullCapPositiveDeck_projection]
    exact z.property⟩

def actualOutgoingFilledNegative (n : ℕ) (z : ActualOutgoingFilledSeam x d n) :
    ActualOutgoingFilledSeam x d n :=
  ⟨(z.val.1,actualFullCapNegativeDeck x d n z.val.2),by
    rw [actualFullCapNegativeDeck_projection]
    exact z.property⟩

def actualOutgoingFilledDeckHomeomorph (n : ℕ) (hn : 0<n) :
    ActualOutgoingFilledSeam x d n ≃ₜ ActualOutgoingFilledSeam x d n where
  toFun := actualOutgoingFilledPositive x d n
  invFun := actualOutgoingFilledNegative x d n
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (actualFullCapNegative_positive x d n z.val.2)
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (actualFullCapPositive_negative x d n z.val.2)
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((actualFullCapPositiveDeck_continuous x d n hn).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((actualFullCapNegativeDeck_continuous x d n hn).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _

theorem actualOutgoingFilledDeck_original (n : ℕ) (hn : 0<n)
    (z : ActualOutgoingFilledSeam x d n) :
    actualOutgoingFilledOriginal x d G n (actualOutgoingFilledDeckHomeomorph x d n hn z)=
      actualOutgoingFilledOriginal x d G n z := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingFilledOriginal_axis_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingFilledDeckHomeomorph
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualOutgoingFilledDeck_original
