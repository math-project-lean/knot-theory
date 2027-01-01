import GP041071PieceDerivatives

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041071
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01 SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
local notation "I4" => 𝓘(ℝ,V4)
local notation "TopForm" => V4 [⋀^Fin 4]→L[ℝ] ℝ

def transportedPositive (L : V4 →L[ℝ] V4) (A : TopForm) (w : Fin 4 → V4) : Prop :=
  ∃ v : Fin 4 → V4, (∀ i, L (v i) = w i) ∧ 0 < A v

theorem transportedPositive_agree (L₁ L₂ J : V4 →L[ℝ] V4) (A B : TopForm)
    (hJ : Bijective J) (hL : L₁ = L₂.comp J) (c : ℝ) (hc : 0 < c)
    (h : ∀ v : Fin 4 → V4, A v = c * B (fun i => J (v i))) (w : Fin 4 → V4) :
    transportedPositive L₁ A w ↔ transportedPositive L₂ B w := by
  constructor
  · rintro ⟨v,hv,hpos⟩
    refine ⟨fun i => J (v i), ?_, ?_⟩
    · intro i
      simpa only [hL,ContinuousLinearMap.comp_apply] using hv i
    · rw [h] at hpos
      exact (mul_pos_iff_of_pos_left hc).mp hpos
  · rintro ⟨v,hv,hpos⟩
    choose v' hv' using fun i : Fin 4 => hJ.2 (v i)
    refine ⟨v', ?_, ?_⟩
    · intro i
      rw [hL,ContinuousLinearMap.comp_apply,hv',hv]
    · rw [h,show (fun i => J (v' i)) = v from funext hv']
      exact mul_pos hc hpos

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def piecePositive (p : Piece x d G) (w : Fin 4 → V4) : Prop := by
  letI := G.ambientCharts
  letI := actualPieceChartedSpace x d G
  exact match p with
    | Sum.inl (Sum.inl q) =>
      transportedPositive (mfderiv I4 I4 (outgoingInclusion x d G) q) (physicalCalibratedVolume true) w
    | Sum.inl (Sum.inr q) =>
      transportedPositive (mfderiv I4 I4 (incomingInclusion x d G) q) (physicalCalibratedVolume false) w
    | Sum.inr q =>
      transportedPositive (mfderiv I4 I4 (rightInclusion (actualTwoCapOverlap x d G)) q)
        (G.ambientOrientation.topForm q.val) w

variable (P : GP031044Record.GP01Data x d G)

include P in
theorem outgoingPositive_agree (u : GP031043Outgoing.actualOutgoingCapBand x d) (w : Fin 4 → V4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    piecePositive x d G (Sum.inl (Sum.inl u.val)) w ↔
    piecePositive x d G (Sum.inr (P.outgoing u).val) w := by
  let := G.ambientCharts; let := G.ambientManifold
  let := actualPieceChartedSpace x d G
  let D := P.outgoing
  let f := outgoingInclusion x d G
  let g := rightInclusion (actualTwoCapOverlap x d G)
  let F := outgoingPieceDiffeomorph x d G P
  let H := originalPieceDiffeomorph x d G P
  have hf : ContMDiff I4 I4 ∞ f := contMDiff_subtype_val.comp F.contMDiff
  have hg : ContMDiff I4 I4 ∞ g := contMDiff_subtype_val.comp H.contMDiff
  have e : ∀ q : GP031043Outgoing.actualOutgoingCapBand x d, f q.val = g (D q).val :=
    fun q => (outgoing_original_incidence x d G P _ _).mpr ⟨q,rfl,rfl⟩
  obtain ⟨c,hc,h⟩ := P.outgoing_oriented u
  apply transportedPositive_agree _ _ _ _ _ (D.mfderivToContinuousLinearEquiv (by simp) u).bijective
    (physicalPieceDerivatives_agree hf hg D e u) c hc _ w
  intro v
  have hp := h v
  have hA : mfderiv I4 I4 (fun z : GP031043Outgoing.actualOutgoingCapBand x d => z.val.val) u =
      ContinuousLinearMap.id ℝ V4 := by
    change mfderiv I4 I4 ((Subtype.val : capAttachmentBall x d → V4) ∘
      (Subtype.val : GP031043Outgoing.actualOutgoingCapBand x d → capAttachmentBall x d)) u = _
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := ∞) u.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) u).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id,openInclusion_mfderiv_eq_id]
    rfl
  have hB : mfderiv I4 I4 (fun z => (D z).val.val) u = mfderiv I4 I4 D u := by
    change mfderiv I4 I4 ((Subtype.val : capAttachmentOriginalPiece x d G → Completion.Ambient d.disk)
      ∘ (Subtype.val : actualOriginalSideBand x d G true → capAttachmentOriginalPiece x d G) ∘ D) u = _
    have hs : ContMDiff I4 I4 ∞ ((Subtype.val : actualOriginalSideBand x d G true → capAttachmentOriginalPiece x d G) ∘ D) :=
      contMDiff_subtype_val.comp D.contMDiff
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := ∞) (D u).val).mdifferentiableAt (by simp))
      ((hs u).mdifferentiableAt (by simp)),
      mfderiv_comp u ((contMDiff_subtype_val (n := ∞) (D u)).mdifferentiableAt (by simp))
        ((D.contMDiff u).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id,openInclusion_mfderiv_eq_id]
    rfl
  change physicalCalibratedVolume true (fun i => mfderiv I4 I4
      (fun z : GP031043Outgoing.actualOutgoingCapBand x d => z.val.val) u (v i)) =
    c * G.ambientOrientation.topForm (D u).val.val (fun i => mfderiv I4 I4
      (fun z => (D z).val.val) u (v i)) at hp
  rw [hA,hB] at hp
  exact hp

include P in
theorem incomingPositive_agree (u : GP031042Band.actualIncomingCapBand x d) (w : Fin 4 → V4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    piecePositive x d G (Sum.inl (Sum.inr u.val)) w ↔
    piecePositive x d G (Sum.inr (P.incoming u).val) w := by
  let := G.ambientCharts; let := G.ambientManifold
  let := actualPieceChartedSpace x d G
  let D := P.incoming
  let f := incomingInclusion x d G
  let g := rightInclusion (actualTwoCapOverlap x d G)
  let F := incomingPieceDiffeomorph x d G P
  let H := originalPieceDiffeomorph x d G P
  have hf : ContMDiff I4 I4 ∞ f := contMDiff_subtype_val.comp F.contMDiff
  have hg : ContMDiff I4 I4 ∞ g := contMDiff_subtype_val.comp H.contMDiff
  have e : ∀ q : GP031042Band.actualIncomingCapBand x d, f q.val = g (D q).val :=
    fun q => (incoming_original_incidence x d G P _ _).mpr ⟨q,rfl,rfl⟩
  obtain ⟨c,hc,h⟩ := P.incoming_oriented u
  apply transportedPositive_agree _ _ _ _ _ (D.mfderivToContinuousLinearEquiv (by simp) u).bijective
    (physicalPieceDerivatives_agree hf hg D e u) c hc _ w
  intro v
  have hp := h v
  have hA : mfderiv I4 I4 (fun z : GP031042Band.actualIncomingCapBand x d => z.val.val) u =
      ContinuousLinearMap.id ℝ V4 := by
    change mfderiv I4 I4 ((Subtype.val : incomingCapBall → V4) ∘
      (Subtype.val : GP031042Band.actualIncomingCapBand x d → incomingCapBall)) u = _
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := ∞) u.val).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞) u).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id,openInclusion_mfderiv_eq_id]
    rfl
  have hB : mfderiv I4 I4 (fun z => (D z).val.val) u = mfderiv I4 I4 D u := by
    change mfderiv I4 I4 ((Subtype.val : capAttachmentOriginalPiece x d G → Completion.Ambient d.disk)
      ∘ (Subtype.val : actualOriginalSideBand x d G false → capAttachmentOriginalPiece x d G) ∘ D) u = _
    have hs : ContMDiff I4 I4 ∞ ((Subtype.val : actualOriginalSideBand x d G false → capAttachmentOriginalPiece x d G) ∘ D) :=
      contMDiff_subtype_val.comp D.contMDiff
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := ∞) (D u).val).mdifferentiableAt (by simp))
      ((hs u).mdifferentiableAt (by simp)),
      mfderiv_comp u ((contMDiff_subtype_val (n := ∞) (D u)).mdifferentiableAt (by simp))
        ((D.contMDiff u).mdifferentiableAt (by simp)),
      openInclusion_mfderiv_eq_id,openInclusion_mfderiv_eq_id]
    rfl
  change physicalCalibratedVolume false (fun i => mfderiv I4 I4
      (fun z : GP031042Band.actualIncomingCapBand x d => z.val.val) u (v i)) =
    c * G.ambientOrientation.topForm (D u).val.val (fun i => mfderiv I4 I4
      (fun z => (D z).val.val) u (v i)) at hp
  rw [hA,hB] at hp
  exact hp

#print axioms outgoingPositive_agree
#print axioms incomingPositive_agree
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041071
