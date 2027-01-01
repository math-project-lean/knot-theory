import P043CompactPhysicalMeasureReadback

/-! A proof subcollar for the SAME original B. Its measure, gamma and all
channels remain unchanged. The smaller width only locates a common measure
slice inside B's already stored matched neighborhood. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043SameBOriginalMeasureSeam
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open SourceActualTwoCapMeasurePartition SourceActualIncomingPhysicalMeasure001
open SourceActualTwoCapShrunkCover SourceActualTwoCapMatchedCover
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open KnotHolonomy.ContractRevision20261111.SourceActualOutgoingMeasureSeam004
open KnotHolonomy.ContractRevision20261111.SourceActualIncomingMeasureSeam005
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hn : 0<n) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

include hS

theorem exists_original_seams :
    ∃ delta : ℝ, 0<delta ∧ delta≤B.gamma ∧
      ∀ epsilon : ℝ, 0<epsilon → epsilon≤delta →
        (actualOutgoingMeasureOnX x d S.completion B.nu).restrict
            (range (retainedOriginalInclusion x d S.completion epsilon)) =
          (actualRetainedOriginalMeasureOnX x d S epsilon).restrict
            (actualMeasureOutgoing x d S.completion) ∧
        (actualIncomingMeasureOnX x d S.completion
            (incomingActualPhysicalMeasure x d S hn)).restrict
            (range (retainedOriginalInclusion x d S.completion epsilon)) =
          (actualRetainedOriginalMeasureOnX x d S epsilon).restrict
            (actualMeasureIncoming x d S.completion) := by
  rcases B.physical with
    ⟨hsym,hpos,hsmooth,hdeck,hfinite,hdeckmu,hchart,hnorm,hfiniteout,hdegree,
      hint,hboundary,hW,hdeckW,hV,hVW,hg⟩
  obtain ⟨beta,hbeta,hbetaw,hcover,hcompcover,hmatch,hcompmatch⟩ :=
    exists_sameV_twoCap_refinement x d S.completion B.V hV
  refine ⟨min beta B.gamma,lt_min hbeta B.gamma_pos,min_le_right _ _,?_⟩
  intro epsilon hepsilon hsmall
  constructor
  · have h := actualOutgoingNormalizedMeasure_restrict_samePhysical x d n hn
      S hS anchor B.g B.sigma hchart B.W B.V hW hVW hg epsilon
        (hmatch epsilon (hsmall.trans (min_le_left _ _)))
    exact (congrArg (fun nu => (actualOutgoingMeasureOnX x d S.completion nu).restrict
      (range (retainedOriginalInclusion x d S.completion epsilon))) hnorm).trans h
  · exact actualIncomingNormalizedMeasure_restrict_samePhysical x d S hS hn
      epsilon ((hsmall.trans (min_le_right _ _)).trans B.gamma_le_incoming)

#print axioms exists_original_seams
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043SameBOriginalMeasureSeam

