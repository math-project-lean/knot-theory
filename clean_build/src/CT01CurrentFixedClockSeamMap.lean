import CT01CurrentLiteralQuotientCompactSeam
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "e" => (actualTwoCapOverlap x d G)
local notation "X" => ActualTwoCapAttachment x d G
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

theorem ct01_raw_compact_seam_cont (t : T) :
    Continuous (ct01OriginalCompactSeam x d G t) := by
  have h : Continuous (Sum.map (fun θ : UnitS3 => (θ,t)) (fun θ : UnitS3 => (θ,t))) :=
    (continuous_inl.comp (continuous_id.prodMk continuous_const)).sumElim
      (continuous_inr.comp (continuous_id.prodMk continuous_const))
  exact (leftInclusion_isOpenEmbedding e).continuous.comp
    ((actualTwoCapPoint_isOpenEmbedding x d).continuous.comp h)

theorem ct01_raw_compact_seam_injective (t : T) :
    Injective (ct01OriginalCompactSeam x d G t) := by
  intro a b en
  have eq := (actualTwoCapPoint_isOpenEmbedding x d).injective
    ((leftInclusion_isOpenEmbedding e).injective en)
  change Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) a =
    Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) b at eq
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (congrArg Prod.fst (Sum.inl.inj eq))
    | inr b => cases eq
  | inr a =>
    cases b with
    | inl b => cases eq
    | inr b => exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr.inj eq))

#print axioms ct01_raw_compact_seam_cont
#print axioms ct01_raw_compact_seam_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamMap
