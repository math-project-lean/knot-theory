import CT09SignedActualResidualPrism
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualPrismAbsoluteChain
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

private theorem push_comp {A B Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] (f : C(A,B)) (g : C(B,Y)) (i : ℕ) (c : (chains A).X i) :
    (push (g.comp f)).f i c = (push g).f i ((push f).f i c) :=
  ConcreteCategory.congr_hom (congrArg (fun k => k.f i) (integralSingularChainMap_comp f g)) c

private theorem boundary_push {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y]
    (f : C(A,Y)) (v : (chains A).X 2) :
    (chains Y).d 2 1 ((push f).f 2 v) = (push f).f 1 ((chains A).d 2 1 v) :=
  ConcreteCategory.congr_hom ((push f).comm 2 1) v

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "V" => ambientCapsOpen x d G
local notation "U" => ambientRetainedOpen x d G
local notation "J" => AmbientBoundary d.disk
local notation "R" => originalSurfacePortion x d G
local notation "T" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "Out" => outgoingParameterOpen x d

local notation "M" => capAttachmentOriginalPiece x d G
local notation "E" => ct01CurrentRetainedOpenChart x d G

/-- The endpoint of the exact θ-homotopy is the existing canonical collapse.
This uses the two actual native quotient representatives, not uniqueness of
an arbitrary strong deformation retraction. -/
theorem actual_CT09_canonical_collar_homotopy :
    let := actualAmbientTopology x d G
    let i := actual_CT01_retained_W_inclusion x d G
    let k := actual_CT01_retained_W_collapse x d G
    ∃ H : C(unitInterval × ↥U,↥U), (∀ p,H (0,p) = p) ∧
      (∀ p,H (1,p) = i (k p)) := by
  let := actualAmbientTopology x d G
  let i := actual_CT01_retained_W_inclusion x d G
  let k := actual_CT01_retained_W_collapse x d G
  let e := E
  obtain ⟨r,H,hr,h0,h1,hfix,htrace⟩ := actual_CT09_retained_W_common_theta_homotopy x d G
  refine ⟨H,h0,?_⟩
  have step (q : Ambient d.disk) (hq : q ∈ (M : Set (Ambient d.disk))) :
      H (1,e ⟨q,hq⟩) = i (k (e ⟨q,hq⟩)) := by
    induction q using Quotient.inductionOn with
    | h a =>
      rcases a with w|⟨b,s⟩
      · have hx : e ⟨Quotient.mk _ (Sum.inl w),hq⟩ = i w := rfl
        rw [hx,hfix]
        congr 1
        change w = k (e ⟨ambientCore d.disk w,_⟩)
        simp only [k,actual_CT01_retained_W_collapse,ContinuousMap.comp_apply,
          ContinuousMap.coe_mk,e,Homeomorph.symm_apply_apply]
        rfl
      · change H (1,e ⟨ambientEnd d.disk (b,s),hq⟩) =
          i (k (e ⟨ambientEnd d.disk (b,s),hq⟩))
        have hc : k (e ⟨ambientEnd d.disk (b,s),hq⟩) = b.val :=
          actual_CT01_retained_W_end_model x d G b s hq
        rw [hc]
        apply e.symm.injective
        apply Subtype.ext
        have h := htrace 1 b s hq
        change (e.symm (H (1,e ⟨ambientEnd d.disk (b,s),hq⟩))).val =
          ambientEnd d.disk (b,⟨(1-(1:ℝ))*s.val,_⟩) at h
        change _ = (e.symm (e ⟨ambientCore d.disk b.val,_⟩)).val
        rw [e.symm_apply_apply,h]
        have hz : (⟨(1-(1:ℝ))*s.val,by change 0 ≤ (1-(1:ℝ))*s.val; simp⟩ : EndTime) = endTimeZero := Subtype.ext (by change (1-(1:ℝ))*s.val = 0; simp)
        rw [hz]
        exact (core_eq_end_zero (AmbientBoundary d.disk) b).symm
  intro p
  have h := step (e.symm p).val (e.symm p).property
  simpa only [Subtype.coe_eta,e.apply_symm_apply] using h

private def retainedSurfaceInU :
    let := actualAmbientTopology x d G
    C(R,↥U) := by
  let := actualAmbientTopology x d G
  let := G.surfaceCharts
  let := G.ambientCharts
  let e := E
  exact (⟨e,e.continuous⟩ : C(M,↥U)).comp
    ⟨originalSurfacePointInPiece x d G,
      (G.surfaceEmbedding.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Same original h_s cW and the actual selected CT08 cycle, on the same
physical X. No relative substitute or CT06 assumption. -/
theorem actual_CT09_original_absolute_chain_comparison
    (D : EndpointIndexContracts.TopologyData d.disk)
    (hs : RepresentsSurfaceClass d.disk D.sourceCycle D.surface)
    (t : T) (pi po : (chains R).X 2) (a b : (chains Circle).X 1)
    (inc : (chains physicalIncomingDisk).X 2) (out : (chains Out).X 2)
    (hi : SupportedIn 2 (range (exactCT08IncomingClock x d G t)) pi)
    (ho : SupportedIn 2 (range (outgoingOriginalCylinder x d G t)) po) :
    let := actualAmbientTopology x d G
    let r := (push (exactCT08CoreLift x d G)).f 2 D.sourceCycle + pi + po
    let Z := (push (retainedMap x d G)).f 2 r +
      (push (incomingMap x d G)).f 2 inc - (push (physicalCapMap x d G)).f 2 out
    (chains Y).d 2 1 Z = 0 →
    (chains Y).d 2 1 ((push (retainedMap x d G)).f 2 r) =
      (push ((incomingMap x d G).comp (originalIncomingAngleSeam x d t))).f 1 a +
      (push ((physicalCapMap x d G).comp (outgoingSeam x d G t))).f 1 b →
    ∃ bTotal : (chains X).X 3,
      (push (actualCT09SigmaInX x d G)).f 2 Z =
        (push (actualCT09WInX x d G)).f 2 (Classical.choose hs) + (chains X).d 3 2 bTotal := by
  let := actualAmbientTopology x d G
  intro _ r Z hZ hseam
  let cW := Classical.choose hs
  let bW := Classical.choose (Classical.choose_spec hs).2
  obtain ⟨eW,hRep,hEq⟩ := actual_CT09_fixed_hs_capping_chain_comparison x d G D hs t pi po hi ho
  obtain ⟨hDr,ia,oa,hia,hoa,hA⟩ := actual_CT09_CT08_signed_boundary_on_W x d G t r a b hseam
  have hc : (chains W).d 2 1 cW = 0 := Classical.choose hRep
  let aW := (push ia).f 1 a + (push oa).f 1 b
  have he : (chains J).d 2 1 eW = aW :=
    actual_CT09_fixed_hs_boundary_correction_d x d G D hs r eW aW hc hEq hA
  let q := retainedSurfaceInU x d G
  let aT := actualCT09PositiveRetainedBoundary x d G t
  let k := actual_CT01_retained_W_collapse x d G
  let jW := actualCT09WInX x d G
  let jU := singularSubspaceInclusion U
  let jJ := singularSubspaceInclusion (J : Set W)
  let u := (push q).f 2 r
  let iTop := (exactCT08IncomingClock x d G t).comp (prismEnd 1)
  let oTop := (outgoingOriginalCylinder x d G t).comp (prismEnd 1)
  have eI : q.comp iTop = aT.comp ia := by
    apply ContinuousMap.ext
    intro θ
    exact (actual_CT09_positive_boundary_retained_source_posts x d G t θ).1.trans
      (congrArg aT (hia θ).symm)
  have eO : q.comp oTop = aT.comp oa := by
    apply ContinuousMap.ext
    intro θ
    exact (actual_CT09_positive_boundary_retained_source_posts x d G t θ).2.trans
      (congrArg aT (hoa θ).symm)
  have dU : (chains ↥U).d 2 1 u = (push aT).f 1 ((chains J).d 2 1 eW) := by
    rw [boundary_push,hDr,he]
    change ((push q).f 1).hom ((push iTop).f 1 a + (push oTop).f 1 b) =
      ((push aT).f 1).hom ((push ia).f 1 a + (push oa).f 1 b)
    rw [map_add,map_add]
    change (push q).f 1 ((push iTop).f 1 a) + (push q).f 1 ((push oTop).f 1 b) =
      (push aT).f 1 ((push ia).f 1 a) + (push aT).f 1 ((push oa).f 1 b)
    rw [← push_comp iTop q,← push_comp oTop q,← push_comp ia aT,← push_comp oa aT,eI,eO]
  obtain ⟨H,h0,h1⟩ := actual_CT09_canonical_collar_homotopy x d G
  let f₀ := jU
  let f₁ := jW.comp k
  let g₀ := f₀.comp aT
  let g₁ := f₁.comp aT
  let HH : TopCat.Homotopy (TopCat.ofHom f₀) (TopCat.ofHom f₁) :=
    { toContinuousMap := jU.comp H
      map_zero_left := fun p => congrArg jU (h0 p)
      map_one_left := fun p => congrArg jU (h1 p) }
  let KK : TopCat.Homotopy (TopCat.ofHom g₀) (TopCat.ofHom g₁) :=
    { toContinuousMap := HH.toContinuousMap.comp
        (ContinuousMap.fst.prodMk (aT.comp ContinuousMap.snd))
      map_zero_left := fun p => HH.map_zero_left (aT p)
      map_one_left := fun p => HH.map_one_left (aT p) }
  have eEnd : k.comp aT = jJ := by
    apply ContinuousMap.ext
    intro b₀
    exact actual_CT01_retained_W_end_model x d G b₀ _ _
  have eg₁ : g₁ = jW.comp jJ := by
    apply ContinuousMap.ext
    intro b₀
    exact congrArg jW (congrArg (fun z : C(J,W) => z b₀) eEnd)
  let w₀ := (push jW).f 3 bW
  have wD : (push jW).f 2 ((chains W).d 3 2 bW) = (chains X).d 3 2 w₀ :=
    (ConcreteCategory.congr_hom ((push jW).comm 3 2) bW).symm
  have endEq : (push f₁).f 2 u =
      (push jW).f 2 cW + (chains X).d 3 2 w₀ + (push g₁).f 2 eW := by
    rw [eg₁,push_comp jJ jW]
    change (push (jW.comp k)).f 2 ((push q).f 2 r) = _
    rw [push_comp k jW,← push_comp q k]
    change (push jW).f 2 ((push (actualCT09RetainedToW x d G)).f 2 r) = _
    rw [hEq]
    change ((push jW).f 2).hom (_ + _ + _) = _
    rw [map_add,map_add,wD]
  have eqR : f₀.comp q = (actualCT09SigmaInX x d G).comp (retainedMap x d G) := by
    apply ContinuousMap.ext
    intro p
    rfl
  obtain ⟨C,hC⟩ := actual_CT09_signed_same_prism_difference aT f₀ f₁ g₀ g₁ HH KK
    (fun _ _ => rfl) u eW ((push jW).f 2 cW) w₀ dU endEq
  apply actual_CT09_closed_signed_residual_from_prism x d G D hs t r inc out eW hc hZ
  refine ⟨C,?_⟩
  rw [← eqR,push_comp q f₀]
  exact hC

#print axioms actual_CT09_canonical_collar_homotopy
#print axioms actual_CT09_original_absolute_chain_comparison
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualPrismAbsoluteChain
