import KnotHolonomy.ProofExecution20261021.Task0304BallSafeSeamOpenCharts
import KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedCoverAssembly
import Batteries.Tactic.OpenPrivate

/-! A positive ordinary atlas on every ONE supplied ball-safe packet.
The inherited P.Sigma topology and original physical maps remain fixed.
The old C1 existential producer is not called. Existing given-data chart
helpers are reused; local family/clock composition is instantiated anew. -/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveAtlas
open Set Function Filter _root_.Topology _root_.Manifold _root_.IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceRelativeMorse SurfaceOuterCollar SurfaceNativeDiskRecognition
open SurfaceRegularSublevelAtlas SurfaceLocalGeometry SurfaceBoundaryAtlas
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology
open Task0304BallSafeSeamOpenCharts
open Task0304OriginalRetainedSurfaceImagesDisjoint
open Task0304AnnulusLiteralRealCoordinate Task0304NativeCircleChartClockFactor
open Task0304CircleFamilyCoherence Task0304NativeSeamPlaneDifferential

open private actual_minus_plus_disjoint
  actual_supplied_profile_annulus_F_cap_intersection
  actual_supplied_profile_annulus_S_cap_intersection from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket

open private sign_square sign_product angleCLM angleCLM_involutive
  angleEquiv angleEquiv_apply angleEquiv_symm_apply angleCLM_det
  angleChart angleChart_source angleChart_target positive_ordered_overlap_reverse
  angleChart_maximal angleCLM_eq_familyReflection same_angle_ordered_overlap_positive CircleMember
  circleMember_maximal circleMember_ordered_positive circleMember_source_in_range CapMember
  capMember_ordered_positive capMember_source_in_strict_cap familyReflection_comp circleMember_angleChart
  existing_native_clock_certificate actual_raw_seam_good actual_raw_seam_maximal annulusControlTime
  annulusOpenToInterior annulusInteriorToOpen annulus_normalized_open_embedding annulus_normalized_injective
  annulus_AP02_raw_circle_conditions annulus_AP02_normalized_center annulusClockArc annulusClockArc_isOpen
  annulusPhysicalLift cap_family_raw_point_supply cap_family_same_raw_maximal_supply actual_annulus_raw_good
  seam_annulus_selected_AS03_positive positive_ordered_overlap_comp union_family_positive five_family_union_oriented
  ControlledSeamMember controlled_seam_member_to_circle_member from
  KnotHolonomy.ProofExecution20261021.Task0304ActualOrientedCoverAssembly

/-- The same physical embedding admits one ordinary smooth structure and an
actual maximal-chart cover with all ordered transition determinants positive. -/
theorem ball_safe_packet_actual_positive_atlas
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    ∃ cSigma : ChartedSpace Plane P.Sigma,
      letI : ChartedSpace Plane P.Sigma := cSigma
      ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
        letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
        (∀ d ∈ atlas Plane P.Sigma, ∀ y ∈ d.target,
          ContDiffAt ℝ ∞ (fun z : Plane => P.iSigma (d.symm z)) y ∧
            Function.Injective (fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) y)) ∧
        ContMDiff (𝓡 2) 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) ∞ P.iSigma ∧
        (∀ p : P.Sigma, Function.Injective
          (mfderiv (𝓡 2) 𝓘(ℝ,KnotHolonomy.Unknotting.SphereChart.E4) P.iSigma p)) ∧
        ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
          (∀ p : P.Sigma, ∃ chi ∈ C, p ∈ chi.source) ∧
          C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
          (∀ chi ∈ C, ∀ psi ∈ C,
            ∀ y ∈ (chi.symm.trans psi).source,
              0 < LinearMap.det (fderiv ℝ (chi.symm.trans psi) y).toLinearMap) := by
  classical
  let Kprime := P.Kprime
  let v := P.v
  let e := P.e
  let SF := P.SF
  let FF := P.FF
  let fF := P.fF
  let fS := P.fS
  let bcF := P.bcF
  let bcS := P.bcS
  let epsF := P.epsF
  let epsS := P.epsS
  letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
  letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  let qF := P.qF
  let qS := P.qS
  let J := P.J
  let H := P.H
  let A := P.A
  let F := P.F
  let aF := P.aF
  let aS := P.aS
  let RF := P.RF
  let RS := P.RS
  let iF := P.iF
  let iS := P.iS
  let K := P.K
  let Sigma := P.Sigma
  let iSigma := P.iSigma
  let minusEndpoint : ↥(Icc (-1 : ℝ) 1) := ⟨-1,le_rfl,by norm_num⟩
  let plusEndpoint : ↥(Icc (-1 : ℝ) 1) := ⟨1,by norm_num,le_rfl⟩
  have hP := P.facts
  unfold ballSafePacketFacts at hP
  rcases hP with ⟨hBoundary,hBasis,hBasisSmooth,
    hJSmooth,hJF,hJS,hJzero,hJder,
    hUopen,hUaxis,hJinj,hDelta,hDeltaF,hDeltaS,
    hTcompact,hTU,hTembed,hAopen,hAaxis,hAT,hAembed,
    hVopen,hVaxis,hVA,hVder,
    hVgopen,hVgaxis,hVgV,hCaptureF,hCaptureS,hVgder,
    hKappa,hKappaF,hKappaS,hTau,hTauDelta,hTauF,hTauS,hTauKappa,
    hcSmooth,hcInj,hcBounds,hcSum,hcFirst,hcSecond,hcDer,hcFirstIff,hcSecondIff,
    hcFirstDer,hcSecondDer,hcFval,hcSval,hGraph,
    hHball,hHstrict,hHbefore,hHafter,hH_smooth0,hH_injective0,hH_deriv_inj0,
    hA_compact0,hF_smooth0,hF_embed0,hF_deriv_inj0,
    hK_compact,hSigma_compact,hActualiSigma_embed0,hActualjF_embed,
    hActualjS_embed,hActualjA_embed,hActualiSigma_jF,hActualiSigma_jS,hActualiSigma_jA,hBall⟩
  have hH_smooth : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) ∞ H := hH_smooth0
  have hH_injective : Injective H := hH_injective0
  have hH_deriv_inj : ∀ p : Circle × ℝ,
      Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) H p) := hH_deriv_inj0
  have hA_compact : IsCompact (univ : Set A) := hA_compact0
  have hF_smooth : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ,E4) ∞ F := hF_smooth0
  have hF_embed : _root_.Topology.IsEmbedding F := hF_embed0
  have hF_deriv_inj : ∀ p : A,
      Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ,E4) F p) := hF_deriv_inj0
  have hActualiSigma_embed : _root_.Topology.IsEmbedding iSigma := hActualiSigma_embed0
  obtain ⟨haF_pos,haF_width0,haS_pos,haS_width0,hRemaining⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  obtain ⟨seamF,seamS⟩ := ball_safe_packet_actual_seam_open_charts m hm h2 w P
  obtain ⟨eta0F,heta0F_pos,heta0F_lt_aF,heta0F_lt_epsF_sub_aF,
    DF,hDF_value,hDF_fF,hDF_sign,
    etaF,hetaF,hetaF_lt_eta0F,VF,hVFone,hVF_sub,rhoF,hrhoF_zero,hrhoF_value,hrhoF_sign,
    hGF_smooth,hGF_injective,hGF_deriv_inj,hGF_positive0,hGF_equals_F_nonpos,
    hmemF,hGF_openEmbedding,hGF_openEmbeddingLift,hSeamFEndpoint⟩ := seamF
  obtain ⟨eta0S,heta0S_pos,heta0S_lt_aS,heta0S_lt_epsS_sub_aS,
    D,hD_value,hD_fS,hD_sign,
    etaS,hetaS,hetaS_lt_eta0S,VS,hVSminus,hVS_sub,rhoS,hrhoS_zero,hrhoS_value,hrhoS_sign,
    hGS_smooth,hGS_injective,hGS_deriv_inj,hGS_positive0,hGS_equals_F_nonpos,
    hmemS,hGS_openEmbedding,hGS_openEmbeddingLift,hSeamSEndpoint⟩ := seamS
  let T0F : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0F) eta0F,isOpen_Ioo⟩
  let T0S : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0S) eta0S,isOpen_Ioo⟩
  let TchartF : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaF) etaF,isOpen_Ioo⟩
  let TS : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaS) etaS,isOpen_Ioo⟩
  let liftF : ↥TchartF → ↥T0F := fun s => ⟨s.val,by
    obtain ⟨hl,hr⟩ := s.property
    constructor <;> linarith⟩
  let liftS : ↥TS → ↥T0S := fun s => ⟨s.val,by
    obtain ⟨hl,hr⟩ := s.property
    constructor <;> linarith⟩
  let GF : Circle × ↥TchartF → E4 := fun p => H (p.1,(rhoF p.2 : ℝ))
  let GS : Circle × ↥TS → E4 := fun p => H (p.1,(rhoS p.2 : ℝ))
  change ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) ∞ GF at hGF_smooth
  change ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) ∞ GS at hGS_smooth
  change Injective GF at hGF_injective
  change Injective GS at hGS_injective
  change (∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) GF p)) at hGF_deriv_inj
  change (∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) GS p)) at hGS_deriv_inj
  change (∀ p, GF p ∈ K) at hmemF
  change (∀ p, GS p ∈ K) at hmemS
  change _root_.Topology.IsOpenEmbedding (fun p => (⟨GF p,hmemF p⟩ : ↥K)) at hGF_openEmbedding
  change _root_.Topology.IsOpenEmbedding (fun p => (⟨GS p,hmemS p⟩ : ↥K)) at hGS_openEmbedding
  have hGF_equals_iF_nonneg : ∀ p : Circle × ↥TchartF, 0 ≤ p.2.val →
      GF p = iF (DF (p.1,liftF p.2)).val := by
    intro p hp
    rw [hDF_value]
    exact hGF_positive0 p hp
  have hGS_equals_iS_nonneg : ∀ p : Circle × ↥TS, 0 ≤ p.2.val →
      GS p = iS (D (p.1,liftS p.2)).val := by
    intro p hp
    rw [hD_value]
    exact hGS_positive0 p hp
  have hVgU : P.Vg ⊆ P.U := fun p hp => hTU (hAT (hVA (hVgV hp)))
  have hgraph : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
      (z,(0,(P.cF r.val,P.cS r.val))) ∈ P.Vg := by
    intro z r
    exact (hGraph z r.val 0 (by rw [abs_zero]; exact hTau.le)).1
  have hF_intersectF := actual_supplied_profile_annulus_F_cap_intersection
    P.SF (Diffeomorph.refl (I := 𝓡 1) (M := Circle) (n := ∞))
    P.iF P.qF (fun _ => rfl) P.epsS P.zeroS rfl
    P.delta hDelta hDeltaF P.cF P.cS P.J P.F P.U P.Vg
    hJinj hTU hVgU hgraph hCaptureF hJF
    (fun r => by rw [hcSval]; exact hcSecondIff r) (fun _ _ => rfl)
  have hF_intersectS := actual_supplied_profile_annulus_S_cap_intersection
    w.surface P.e P.iS P.qS (fun _ => rfl) P.epsF P.zeroF rfl
    P.delta hDelta hDeltaS P.cF P.cS P.J P.F P.U P.Vg
    hJinj hTU hVgU hgraph hCaptureS hJS
    (fun r => by rw [hcFval]; exact hcFirstIff r) (fun _ _ => rfl)
  have hF_plus (z : Circle) :
      F (z,plusEndpoint) = iF (curve fF bcF (qF z,aF)) :=
    (hF_intersectF z plusEndpoint _).mpr ⟨rfl,rfl⟩
  have hF_minus (z : Circle) :
      F (z,minusEndpoint) = iS (curve fS bcS (qS z,aS)) :=
    (hF_intersectS z minusEndpoint _).mpr ⟨rfl,rfl⟩
  have hcapdis0 : Disjoint (iF '' RF) (iS '' RS) :=
    original_retained_surface_images_disjoint SF w.surface _ _ FF v aF aS haF_pos haS_pos
  have hKminus_Kplus_disjoint : Disjoint
      (iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1/2 : ℝ)})
      (iF '' RF ∪ F '' {p : A | (1/2 : ℝ) ≤ p.2.val}) := by
    apply actual_minus_plus_disjoint F hF_embed.injective (iF '' RF) (iS '' RS) hcapdis0
    · rintro a ⟨x,hx,he⟩
      exact ((hF_intersectF a.1 a.2 x).mp he.symm).1
    · rintro a ⟨x,hx,he⟩
      exact ((hF_intersectS a.1 a.2 x).mp he.symm).1

  -- Given-data topology/strict-cap inputs. The same original helper constants
  -- are reapplied to the actual P maps; no existential producer is invoked.

  have hiF : _root_.Topology.IsEmbedding iF := by
    exact (_root_.Topology.IsEmbedding.subtypeVal).comp FF.embedding.isEmbedding
  have hiS : _root_.Topology.IsEmbedding iS := by
    exact v.embedding.isEmbedding

  have hRF_closed : IsClosed RF :=
    isClosed_le fF.contMDiff.continuous continuous_const
  have hRS_closed : IsClosed RS :=
    isClosed_le fS.contMDiff.continuous continuous_const
  have hRF_compact : IsCompact RF := hRF_closed.isCompact
  have hRS_compact : IsCompact RS := hRS_closed.isCompact
  have hCapF_compact : IsCompact (iF '' RF) :=
    hRF_compact.image hiF.continuous
  have hCapS_compact : IsCompact (iS '' RS) :=
    hRS_compact.image hiS.continuous
  have hCapF_closed : IsClosed (iF '' RF) := hCapF_compact.isClosed
  have hCapS_closed : IsClosed (iS '' RS) := hCapS_compact.isClosed
  have hRangeF_compact : IsCompact (Set.range F) := by
    simpa only [Set.image_univ] using hA_compact.image hF_smooth.continuous
  have hRangeF_closed : IsClosed (Set.range F) := hRangeF_compact.isClosed
  have hCaps_disjoint : Disjoint (iF '' RF) (iS '' RS) := by
    exact hKminus_Kplus_disjoint.symm.mono
      (by
        intro z hz
        exact Or.inl hz)
      (by
        intro z hz
        exact Or.inl hz)

  -- These are existing coordinate-zero points, not newly selected charts.
  let zero0F : ↥T0F := ⟨0, by
    constructor <;> linarith only [heta0F_pos]⟩
  let zero0S : ↥T0S := ⟨0, by
    constructor <;> linarith only [heta0S_pos]⟩
  -- Obtain the cut levels from the SAME DF/D value fields at zero.
  -- No separate curve_value theorem or reconstructed collar is used.
  have hcurveF_level (z : Circle) :
      fF (curve fF bcF (qF z, aF)) = 1 - aF := by
    have hlevel := hDF_fF (z, zero0F)
    rw [hDF_value] at hlevel
    simpa only [zero0F, add_zero] using hlevel
  have hcurveS_level (z : Circle) :
      fS (curve fS bcS (qS z, aS)) = 1 - aS := by
    have hlevel := hD_fS (z, zero0S)
    rw [hD_value] at hlevel
    simpa only [zero0S, add_zero] using hlevel

  have hF_intersectF_level :
      ∀ (p : A) (x : SF.core.carrier), F p = iF x →
        p.2.val = 1 ∧ fF x = 1 - aF := by
    intro p x hpx
    obtain ⟨hr, hx⟩ := (hF_intersectF p.1 p.2 x).mp hpx
    refine ⟨hr, ?_⟩
    rw [hx]
    exact hcurveF_level p.1
  have hF_intersectS_level :
      ∀ (p : A) (y : w.surface.core.carrier), F p = iS y →
        p.2.val = -1 ∧ fS y = 1 - aS := by
    intro p y hpy
    obtain ⟨hr, hy⟩ := (hF_intersectS p.1 p.2 y).mp hpy
    refine ⟨hr, ?_⟩
    rw [hy]
    exact hcurveS_level p.1

  have hCutF :
      ∀ x : SF.core.carrier, fF x = 1 - aF →
        iF x ∈ Set.range GF ∧ iF x ∈ Set.range F := by
    exact
      KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse.same_packet_same_cut_inverse_capture
        fF aF eta0F etaF heta0F_pos hetaF
        DF.toEquiv hDF_fF liftF (by intro s; rfl) iF GF F
        hGF_equals_iF_nonneg
        (by
          intro p hp
          obtain ⟨r, hr, heq⟩ := hGF_equals_F_nonpos p hp
          exact ⟨r, heq⟩)
  have hCutS :
      ∀ y : w.surface.core.carrier, fS y = 1 - aS →
        iS y ∈ Set.range GS ∧ iS y ∈ Set.range F := by
    exact
      KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse.same_packet_same_cut_inverse_capture
        fS aS eta0S etaS heta0S_pos hetaS
        D.toEquiv hD_fS liftS (by intro s; rfl) iS GS F
        hGS_equals_iS_nonneg
        (by
          intro p hp
          obtain ⟨r, hr, heq⟩ := hGS_equals_F_nonpos p hp
          exact ⟨r, heq⟩)

  have hEndF :
      ∀ p : A, p.2.val = 1 →
        F p ∈ Set.range GF ∧ F p ∈ iF '' RF := by
    rintro ⟨z, r⟩ hr
    have hr' : r = plusEndpoint := Subtype.ext hr
    subst r
    have hend :
        F (z, plusEndpoint) = iF (curve fF bcF (qF z, aF)) := hF_plus z
    constructor
    · rw [hend]
      exact (hCutF _ (hcurveF_level z)).1
    · exact ⟨curve fF bcF (qF z, aF), (hcurveF_level z).le, hend.symm⟩
  have hEndS :
      ∀ p : A, p.2.val = -1 →
        F p ∈ Set.range GS ∧ F p ∈ iS '' RS := by
    rintro ⟨z, r⟩ hr
    have hr' : r = minusEndpoint := Subtype.ext hr
    subst r
    have hend :
        F (z, minusEndpoint) = iS (curve fS bcS (qS z, aS)) := hF_minus z
    constructor
    · rw [hend]
      exact (hCutS _ (hcurveS_level z)).1
    · exact ⟨curve fS bcS (qS z, aS), (hcurveS_level z).le, hend.symm⟩

  let FI : Set SF.core.carrier := {x | fF x < 1 - aF}
  let SI : Set w.surface.core.carrier := {y | fS y < 1 - aS}
  let AI : Set A := {p | -1 < p.2.val ∧ p.2.val < 1}

  -- Exactly one literal-cover application.
  -- Important: this result is on the unlifted subtype ↥K.
  rcases
      KnotHolonomy.ProofExecution20261021.Task0304SamePacketExistingGeometryReuse.same_packet_literal_interior_cover
        fF fS (1 - aF) (1 - aS) iF iS F GS GF
        hiF hiS hF_embed hCapF_closed hCapS_closed hRangeF_closed
        hCaps_disjoint hF_intersectF_level hF_intersectS_level hCutF hCutS hEndF hEndS hmemS hmemF with
    ⟨hmemFI, hmemSI, hmemAI, hFI_openEmbedding, hSI_openEmbedding, hAI_openEmbedding, hPhysicalFiveCover⟩

  -- Definitional aliases for those exact result maps; no further theorem call.
  let jGS0 : Circle × ↥TS → ↥K := fun p => ⟨GS p, hmemS p⟩
  let jGF0 : Circle × ↥TchartF → ↥K := fun p => ⟨GF p, hmemF p⟩
  let jFI0 : ↥FI → ↥K := fun p => ⟨iF p.val, hmemFI p⟩
  let jSI0 : ↥SI → ↥K := fun p => ⟨iS p.val, hmemSI p⟩
  let jAI0 : ↥AI → ↥K := fun p => ⟨F p.val, hmemAI p⟩
  change ((range jGS0 ∪ range jGF0) ∪
    ((range jFI0 ∪ range jSI0) ∪ range jAI0)) = univ at hPhysicalFiveCover

  -- Reinstantiate the five-family/clock argument on the SAME P data above.
  have haF_width : aF < epsF := haF_width0
  have haS_width : aS < epsS := haS_width0
  obtain ⟨hCapFPhysical, hCapSPhysical⟩ :=
    Task0304CapOpenEmbeddingApplication.given_one_packet_strict_cap_recharts_on_same_sigma
      m hm h2 w Kprime v e aF aS haF_pos haS_pos TchartF TS F GF GS
      hF_embed hKminus_Kplus_disjoint hF_intersectF_level hF_intersectS_level
      hCutF hCutS hEndF hEndS hmemS hmemF
  have hGoodPhysicalCover : ∀ s : Sigma,
      ∃ raw : OpenPartialHomeomorph Sigma Plane,
        s ∈ raw.source ∧ ∀ q ∈ raw.target,
          ContDiffAt ℝ ∞ (fun z : Plane => iSigma (raw.symm z)) q ∧
            Injective (fderiv ℝ (fun z : Plane => iSigma (raw.symm z)) q) := by
    intro s
    have hscover : s.down ∈
        ((range jGS0 ∪ range jGF0) ∪
          ((range jFI0 ∪ range jSI0) ∪ range jAI0)) := by
      rw [hPhysicalFiveCover]
      trivial
    rcases hscover with (⟨p,hp⟩ | ⟨p,hp⟩) | ((⟨p,hp⟩ | ⟨p,hp⟩) | ⟨p,hp⟩)
    · obtain ⟨raw, ht, hi, hc, hg⟩ := actual_raw_seam_good
        etaS K GS hmemS hGS_openEmbedding hGS_smooth hGS_deriv_inj p
      have hs : (ULift.up (⟨GS p,hmemS p⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        exact hp
      exact ⟨raw, hs ▸ hc, hg⟩
    · obtain ⟨raw, ht, hi, hc, hg⟩ := actual_raw_seam_good
        etaF K GF hmemF hGF_openEmbedding hGF_smooth hGF_deriv_inj p
      have hs : (ULift.up (⟨GF p,hmemF p⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        exact hp
      exact ⟨raw, hs ▸ hc, hg⟩
    · obtain ⟨param,E,pI,raw,hE,hsm,hsrc,hpos,hstrict,hpIp,hpI,
          ht,hi,hforward,hgood,hmem,hcenter,hvalue⟩ :=
        cap_family_raw_point_supply SF (Diffeomorph.refl (𝓡 1) Circle ∞)
          aF haF_pos haF_width K iF hCapFPhysical p.val p.property
      have hs : (ULift.up (⟨iF p.val,hmem⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        apply Subtype.val_injective
        exact congrArg Subtype.val hp
      exact ⟨raw, hs ▸ hcenter, hgood⟩
    · obtain ⟨param,E,pI,raw,hE,hsm,hsrc,hpos,hstrict,hpIp,hpI,
          ht,hi,hforward,hgood,hmem,hcenter,hvalue⟩ :=
        cap_family_raw_point_supply w.surface e
          aS haS_pos haS_width K iS hCapSPhysical p.val p.property
      have hs : (ULift.up (⟨iS p.val,hmem⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        apply Subtype.val_injective
        exact congrArg Subtype.val hp
      exact ⟨raw, hs ▸ hcenter, hgood⟩
    · obtain ⟨raw,hcenter,hgood⟩ := actual_annulus_raw_good K F
        hF_smooth hF_deriv_inj hmemAI hAI_openEmbedding p
      have hs : (ULift.up (⟨F p.val,hmemAI p⟩ : ↥K) : Sigma) = s := by
        apply ULift.down_injective
        exact hp
      exact ⟨raw, hs ▸ hcenter, hgood⟩
  obtain ⟨cSigma, hM, hAtlas⟩ :=
    Task0304PhysicalCoverOrdinaryManifold.physical_cover_ordinary_manifold
      iSigma hActualiSigma_embed hGoodPhysicalCover
  letI : ChartedSpace Plane Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ Sigma := hM
  obtain ⟨hiSigma_smooth, hiSigma_immersion⟩ :=
    Task0304PhysicalAtlasImmersion.physical_atlas_smooth_immersion
      iSigma hActualiSigma_embed (fun p q hq => hAtlas _ (chart_mem_atlas Plane p) q hq)
  -- Next: choose each ORIGINAL global seam sign once and construct the five families.
  let eF_seam : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    Diffeomorph.refl (𝓡 1) Circle ∞
  let qF_seam : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := SF.core.carrier) := fun z =>
    ⟨SF.boundary.map z, by
      rw [← SF.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  let qS_seam : Circle → KnotHolonomy.Geometry.SurfaceBoundaryAtlas.Boundary (S := w.surface.core.carrier) := fun z =>
    ⟨w.surface.boundary.map (e z), by
      rw [← w.surface.boundary.wholeBoundary]
      exact ⟨e z, rfl⟩⟩

  have hetaF_lt_aF : etaF < aF :=
    lt_trans hetaF_lt_eta0F heta0F_lt_aF
  have hetaF_lt_width_sub_aF : etaF < epsF - aF :=
    lt_trans hetaF_lt_eta0F heta0F_lt_epsF_sub_aF
  have hetaS_lt_aS : etaS < aS :=
    lt_trans hetaS_lt_eta0S heta0S_lt_aS
  have hetaS_lt_width_sub_aS : etaS < epsS - aS :=
    lt_trans hetaS_lt_eta0S heta0S_lt_epsS_sub_aS

  have hEndpointF_seam :
      ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : SF.core.carrier),
        F (z, r) = iF p → p = curve fF bcF (qF_seam z, aF) := by
    intro z r p h
    change p = curve P.fF P.bcF (P.qF z,P.aF)
    exact ((hF_intersectF z r p).mp h).2
  have hEndpointS_seam :
      ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : w.surface.core.carrier),
        F (z, r) = iS p → p = curve fS bcS (qS_seam z, aS) := by
    intro z r p h
    change p = curve P.fS P.bcS (P.qS z,P.aS)
    exact ((hF_intersectS z r p).mp h).2

  have hGF_positive :
      ∀ p : Circle × ↥TchartF, 0 ≤ p.2.val →
        GF p = iF (curve fF bcF (qF_seam p.1, aF + p.2.val)) := by
    intro p hp
    change GF p = P.iF (curve P.fF P.bcF (P.qF p.1,P.aF+p.2.val))
    exact hGF_positive0 p hp
  have hGS_positive :
      ∀ p : Circle × ↥TS, 0 ≤ p.2.val →
        GS p = iS (curve fS bcS (qS_seam p.1, aS + p.2.val)) := by
    intro p hp
    change GS p = P.iS (curve P.fS P.bcS (P.qS p.1,P.aS+p.2.val))
    exact hGS_positive0 p hp
  have hNegativeF_seam :
      ∀ p : Circle × ↥TchartF, p.2.val ≤ 0 →
        ∃ r : ↥(Icc (-1 : ℝ) 1), GF p = F (p.1, r) := by
    intro p hp
    obtain ⟨r, hrho, hvalue⟩ := hGF_equals_F_nonpos p hp
    exact ⟨r, hvalue⟩
  have hNegativeS_seam :
      ∀ p : Circle × ↥TS, p.2.val ≤ 0 →
        ∃ r : ↥(Icc (-1 : ℝ) 1), GS p = F (p.1, r) := by
    intro p hp
    obtain ⟨r, hrho, hvalue⟩ := hGS_equals_F_nonpos p hp
    exact ⟨r, hvalue⟩

  obtain ⟨epsilonF, hepsilonF, hSelectedF⟩ :=
    Task0304ControlledSeamFamily.controlled_seam_family.{u, 0} SF eF_seam
  obtain ⟨epsilonS, hepsilonS, hSelectedS⟩ :=
    Task0304ControlledSeamFamily.controlled_seam_family.{u, u} w.surface e

  let C_GF : Set (OpenPartialHomeomorph Sigma Plane) :=
    {chi | ControlledSeamMember SF TchartF K GF hmemF iF aF epsilonF chi}
  let C_GS0 : Set (OpenPartialHomeomorph Sigma Plane) :=
    {chi | ControlledSeamMember w.surface TS K GS hmemS iS aS epsilonS chi}

  have hC_GF_point_cover :
      ∀ p0 : Circle × ↥TchartF,
        ∃ chi ∈ C_GF,
          (ULift.up (⟨GF p0, hmemF p0⟩ : ↥K) : Sigma) ∈ chi.source := by
    intro p0
    obtain ⟨raw, hrawTarget, hrawInverse, hrawCenter, hrawMax⟩ :=
      actual_raw_seam_maximal etaF K hAtlas GF hmemF hGF_openEmbedding
        hGF_smooth hGF_deriv_inj p0
    obtain ⟨deltaChi, hdeltaChi, phaseChi, hphaseChi, hclockChi, hSelectedRest⟩ :=
      hSelectedF K iF hiF.injective etaF aF hetaF hetaF_lt_aF hetaF_lt_width_sub_aF
        F hEndpointF_seam GF hmemF hGF_openEmbedding hGF_positive hNegativeF_seam p0 raw hrawTarget hrawInverse hrawCenter hrawMax
    obtain ⟨chi, hsourceChi, hcenterChi, hinverseChi, htargetChi, hmaxChi, hcapEdge⟩ :=
      hSelectedRest
    have hcapEdges :
        ∀ cap : OpenPartialHomeomorph Sigma Plane,
          CapMember SF K iF aF cap →
          ∀ y ∈ (chi.symm.trans cap).source,
            0 < LinearMap.det (fderiv ℝ (chi.symm.trans cap) y).toLinearMap := by
      intro cap hcap y hy
      rcases hcap with
        ⟨param, E, hE, hsmooth, hcontain, hpositiveParam, hstrict,
          hcapTarget, hcapInverse, hcapGood, hcapMax⟩
      have htargetSubset : cap.target ⊆ param.target := by
        intro x hx
        simpa only [hcapTarget] using hx
      change y ∈ chi.target ∧ chi.symm y ∈ cap.source at hy
      exact hcapEdge param hsmooth E hE hcontain hpositiveParam hstrict
        cap htargetSubset hcapInverse hcapMax y hy.1 hy.2
    have hstrong : ControlledSeamMember SF TchartF K GF hmemF iF aF epsilonF chi := by
      refine ⟨p0, deltaChi, phaseChi, raw, hdeltaChi, hphaseChi, ?_, hrawTarget,
        ?_, hrawMax, hsourceChi, ?_, ?_, hmaxChi, hcapEdges⟩
      · exact hclockChi
      · intro x
        exact hrawInverse x
      · exact htargetChi
      · intro x
        exact hinverseChi x
    exact ⟨chi, hstrong, hcenterChi⟩
  have hC_GS0_point_cover :
      ∀ p0 : Circle × ↥TS,
        ∃ chi ∈ C_GS0,
          (ULift.up (⟨GS p0, hmemS p0⟩ : ↥K) : Sigma) ∈ chi.source := by
    intro p0
    obtain ⟨raw, hrawTarget, hrawInverse, hrawCenter, hrawMax⟩ :=
      actual_raw_seam_maximal etaS K hAtlas GS hmemS hGS_openEmbedding
        hGS_smooth hGS_deriv_inj p0
    obtain ⟨deltaChi, hdeltaChi, phaseChi, hphaseChi, hclockChi, hSelectedRest⟩ :=
      hSelectedS K iS hiS.injective etaS aS hetaS hetaS_lt_aS hetaS_lt_width_sub_aS
        F hEndpointS_seam GS hmemS hGS_openEmbedding hGS_positive hNegativeS_seam p0 raw hrawTarget hrawInverse hrawCenter hrawMax
    obtain ⟨chi, hsourceChi, hcenterChi, hinverseChi, htargetChi, hmaxChi, hcapEdge⟩ :=
      hSelectedRest
    have hcapEdges :
        ∀ cap : OpenPartialHomeomorph Sigma Plane,
          CapMember w.surface K iS aS cap →
          ∀ y ∈ (chi.symm.trans cap).source,
            0 < LinearMap.det (fderiv ℝ (chi.symm.trans cap) y).toLinearMap := by
      intro cap hcap y hy
      rcases hcap with
        ⟨param, E, hE, hsmooth, hcontain, hpositiveParam, hstrict,
          hcapTarget, hcapInverse, hcapGood, hcapMax⟩
      have htargetSubset : cap.target ⊆ param.target := by
        intro x hx
        simpa only [hcapTarget] using hx
      change y ∈ chi.target ∧ chi.symm y ∈ cap.source at hy
      exact hcapEdge param hsmooth E hE hcontain hpositiveParam hstrict
        cap htargetSubset hcapInverse hcapMax y hy.1 hy.2
    have hstrong : ControlledSeamMember w.surface TS K GS hmemS iS aS epsilonS chi := by
      refine ⟨p0, deltaChi, phaseChi, raw, hdeltaChi, hphaseChi, ?_, hrawTarget,
        ?_, hrawMax, hsourceChi, ?_, ?_, hmaxChi, hcapEdges⟩
      · exact hclockChi
      · intro x
        exact hrawInverse x
      · exact htargetChi
      · intro x
        exact hinverseChi x
    exact ⟨chi, hstrong, hcenterChi⟩

  have hC_GF_range_cover :
      ∀ x : Sigma, x.down.val ∈ range GF → ∃ chi ∈ C_GF, x ∈ chi.source := by
    intro x hx
    obtain ⟨p0, hp0⟩ := hx
    obtain ⟨chi, hchi, hcenter⟩ := hC_GF_point_cover p0
    have hx : (ULift.up (⟨GF p0, hmemF p0⟩ : ↥K) : Sigma) = x := by
      apply ULift.ext
      apply Subtype.ext
      exact hp0
    exact ⟨chi, hchi, by simpa only [hx] using hcenter⟩
  have hC_GS0_range_cover :
      ∀ x : Sigma, x.down.val ∈ range GS → ∃ chi ∈ C_GS0, x ∈ chi.source := by
    intro x hx
    obtain ⟨p0, hp0⟩ := hx
    obtain ⟨chi, hchi, hcenter⟩ := hC_GS0_point_cover p0
    have hx : (ULift.up (⟨GS p0, hmemS p0⟩ : ↥K) : Sigma) = x := by
      apply ULift.ext
      apply Subtype.ext
      exact hp0
    exact ⟨chi, hchi, by simpa only [hx] using hcenter⟩

  have hC_GF_circle : ∀ chi ∈ C_GF, CircleMember TchartF K GF hmemF epsilonF chi := by
    intro chi hchi
    exact controlled_seam_member_to_circle_member SF TchartF K GF hmemF iF aF epsilonF chi hchi
  have hC_GS0_circle : ∀ chi ∈ C_GS0, CircleMember TS K GS hmemS epsilonS chi := by
    intro chi hchi
    exact controlled_seam_member_to_circle_member w.surface TS K GS hmemS iS aS epsilonS chi hchi
  have hC_GF_maximal :
      ∀ chi ∈ C_GF, chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    exact circleMember_maximal TchartF K GF hmemF epsilonF chi (hC_GF_circle chi hchi)
  have hC_GS0_maximal :
      ∀ chi ∈ C_GS0, chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    exact circleMember_maximal TS K GS hmemS epsilonS chi (hC_GS0_circle chi hchi)

  let b : ℝ := -epsilonF * epsilonS
  have hb : b = 1 ∨ b = -1 := by
    rcases hepsilonF with hF | hF <;> rcases hepsilonS with hS | hS <;>
      norm_num [b, hF, hS]
  have hb_epsilonS : b * epsilonS = -epsilonF := by
    have hSS : epsilonS * epsilonS = 1 := sign_square hepsilonS
    dsimp only [b]
    calc
      (-epsilonF * epsilonS) * epsilonS = -epsilonF * (epsilonS * epsilonS) := by ring
      _ = -epsilonF := by rw [hSS]; ring

  let C_GS : Set (OpenPartialHomeomorph Sigma Plane) := angleChart b hb '' C_GS0

  have hC_GS_circle :
      ∀ chi ∈ C_GS, CircleMember TS K GS hmemS (b * epsilonS) chi := by
    intro chi hchi
    rcases hchi with ⟨chi0, hchi0, rfl⟩
    exact circleMember_angleChart TS K GS hmemS epsilonS chi0
      (hC_GS0_circle chi0 hchi0) b hb

  have hC_GS_maximal :
      ∀ chi ∈ C_GS, chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    rcases hchi with ⟨chi0, hchi0, rfl⟩
    exact angleChart_maximal b hb chi0 (hC_GS0_maximal chi0 hchi0)

  have hC_GF_actual_cover :
      ∀ x : Sigma, x.down.val ∈ range GF → ∃ chi ∈ C_GF, x ∈ chi.source :=
    hC_GF_range_cover
  have hC_GS_actual_cover :
      ∀ x : Sigma, x.down.val ∈ range GS → ∃ chi ∈ C_GS, x ∈ chi.source := by
    intro x hx
    obtain ⟨chi0, hchi0, hcenter0⟩ := hC_GS0_range_cover x hx
    refine ⟨angleChart b hb chi0, ⟨chi0, hchi0, rfl⟩, ?_⟩
    simpa only [angleChart_source] using hcenter0

  have hC_GF_source :
      ∀ chi ∈ C_GF, ∀ x ∈ chi.source, x.down.val ∈ range GF := by
    intro chi hchi
    exact circleMember_source_in_range TchartF K GF hmemF epsilonF chi
      (hC_GF_circle chi hchi)
  have hC_GS_source :
      ∀ chi ∈ C_GS, ∀ x ∈ chi.source, x.down.val ∈ range GS := by
    intro chi hchi
    rcases hchi with ⟨chi0, hchi0, rfl⟩
    intro x hx
    have hx0 : x ∈ chi0.source := by
      simpa only [angleChart_source] using hx
    exact circleMember_source_in_range TS K GS hmemS epsilonS chi0
      (hC_GS0_circle chi0 hchi0) x hx0

  have hC_GF_positive :
      ∀ chi ∈ C_GF, ∀ psi ∈ C_GF, union_family_positive chi psi := by
    intro chi hchi psi hpsi p hpChi hpPsi
    exact circleMember_ordered_positive TchartF K GF hGF_injective hmemF
      epsilonF hepsilonF chi psi (hC_GF_circle chi hchi) (hC_GF_circle psi hpsi)
      p hpChi hpPsi
  have hC_GS_positive :
      ∀ chi ∈ C_GS, ∀ psi ∈ C_GS, union_family_positive chi psi := by
    intro chi hchi psi hpsi
    rcases hchi with ⟨chi0, hchi0, rfl⟩
    rcases hpsi with ⟨psi0, hpsi0, rfl⟩
    intro p hpChi hpPsi
    have hpChi0 : p ∈ chi0.source := by
      simpa only [angleChart_source] using hpChi
    have hpPsi0 : p ∈ psi0.source := by
      simpa only [angleChart_source] using hpPsi
    have hrawPositive : 0 < LinearMap.det
        (fderiv ℝ (fun y : Plane => psi0 (chi0.symm y)) (chi0 p)).toLinearMap :=
      circleMember_ordered_positive TS K GS hGS_injective hmemS
        epsilonS hepsilonS chi0 psi0 (hC_GS0_circle chi0 hchi0)
        (hC_GS0_circle psi0 hpsi0) p hpChi0 hpPsi0
    exact same_angle_ordered_overlap_positive b hb chi0 psi0
      (hC_GS0_maximal chi0 hchi0) (hC_GS0_maximal psi0 hpsi0)
      p hpChi0 hpPsi0 hrawPositive

  let C_F : Set (OpenPartialHomeomorph Sigma Plane) :=
    {chi | CapMember SF K iF aF chi}
  let C_S0 : Set (OpenPartialHomeomorph Sigma Plane) :=
    {chi | CapMember w.surface K iS aS chi}
  let C_S : Set (OpenPartialHomeomorph Sigma Plane) := angleChart b hb '' C_S0
  have hCapFAt : ∀ p : SF.core.carrier, fF p < 1-aF →
      ∃ chi ∈ C_F, ∃ hmem : iF p ∈ K,
        (ULift.up (⟨iF p,hmem⟩ : ↥K) : Sigma) ∈ chi.source := by
    intro p hp
    obtain ⟨param,E,pI,raw,hE,hsm,hsrc,hpos,hstrict,hpIp,hpI,
        ht,hi,hforward,hgood,hmem,hcenter,hvalue⟩ :=
      cap_family_raw_point_supply SF (Diffeomorph.refl (𝓡 1) Circle ∞)
        aF haF_pos haF_width K iF hCapFPhysical p hp
    obtain ⟨chi,hmember,hcenter',ht',hi',hv'⟩ :=
      cap_family_same_raw_maximal_supply SF K hAtlas iF aF
        param E hE hsm hsrc hpos hstrict raw ht hi hgood p hmem hcenter
    exact ⟨chi,hmember,hmem,hcenter'⟩
  have hCapSAt : ∀ p : w.surface.core.carrier, fS p < 1-aS →
      ∃ chi ∈ C_S0, ∃ hmem : iS p ∈ K,
        (ULift.up (⟨iS p,hmem⟩ : ↥K) : Sigma) ∈ chi.source := by
    intro p hp
    obtain ⟨param,E,pI,raw,hE,hsm,hsrc,hpos,hstrict,hpIp,hpI,
        ht,hi,hforward,hgood,hmem,hcenter,hvalue⟩ :=
      cap_family_raw_point_supply w.surface e
        aS haS_pos haS_width K iS hCapSPhysical p hp
    obtain ⟨chi,hmember,hcenter',ht',hi',hv'⟩ :=
      cap_family_same_raw_maximal_supply w.surface K hAtlas iS aS
        param E hE hsm hsrc hpos hstrict raw ht hi hgood p hmem hcenter
    exact ⟨chi,hmember,hmem,hcenter'⟩
  have hCapFMax : ∀ chi ∈ C_F,
      chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    rcases hchi with ⟨param,E,hE,hsm,hsrc,hpos,hstrict,ht,hi,hgood,hmax⟩
    exact hmax
  have hCapS0Max : ∀ chi ∈ C_S0,
      chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    intro chi hchi
    rcases hchi with ⟨param,E,hE,hsm,hsrc,hpos,hstrict,ht,hi,hgood,hmax⟩
    exact hmax
  have hCapSMax : ∀ chi ∈ C_S,
      chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := by
    rintro chi ⟨raw,hraw,rfl⟩
    exact angleChart_maximal b hb raw (hCapS0Max raw hraw)
  have hCapFPositive : ∀ chi ∈ C_F, ∀ psi ∈ C_F,
      union_family_positive chi psi := by
    intro chi hchi psi hpsi p hpchi hppsi
    exact capMember_ordered_positive SF K hAtlas iF hiF.injective aF chi psi hchi hpsi
      p hpchi hppsi
  have hCapSPositive : ∀ chi ∈ C_S, ∀ psi ∈ C_S,
      union_family_positive chi psi := by
    rintro chi ⟨raw,hraw,rfl⟩ psi ⟨raw',hraw',rfl⟩ p hp hp'
    exact same_angle_ordered_overlap_positive b hb raw raw'
      (hCapS0Max raw hraw) (hCapS0Max raw' hraw') p hp hp'
      (capMember_ordered_positive w.surface K hAtlas iS hiS.injective aS raw raw'
        hraw hraw' p hp hp')
  have hCapFSource : ∀ chi ∈ C_F, ∀ p ∈ chi.source,
      iSigma p ∈ iF '' {x | fF x < 1-aF} := by
    intro chi hchi p hp
    exact capMember_source_in_strict_cap SF K iF aF chi hchi p hp
  have hCapSSource : ∀ chi ∈ C_S, ∀ p ∈ chi.source,
      iSigma p ∈ iS '' {x | fS x < 1-aS} := by
    rintro chi ⟨raw,hraw,rfl⟩ p hp
    exact capMember_source_in_strict_cap w.surface K iS aS raw hraw p hp
  have hCapFCover : ∀ p : Sigma, iSigma p ∈ iF '' {x | fF x < 1-aF} →
      ∃ chi ∈ C_F, p ∈ chi.source := by
    rintro p ⟨x,hx,hxp⟩
    obtain ⟨chi,hchi,hmem,hcenter⟩ := hCapFAt x hx
    have heq : (ULift.up (⟨iF x,hmem⟩ : ↥K) : Sigma) = p := by
      apply ULift.down_injective
      exact Subtype.val_injective hxp
    exact ⟨chi,hchi,heq ▸ hcenter⟩
  have hCapSCover : ∀ p : Sigma, iSigma p ∈ iS '' {x | fS x < 1-aS} →
      ∃ chi ∈ C_S, p ∈ chi.source := by
    rintro p ⟨x,hx,hxp⟩
    obtain ⟨raw,hraw,hmem,hcenter⟩ := hCapSAt x hx
    have heq : (ULift.up (⟨iS x,hmem⟩ : ↥K) : Sigma) = p := by
      apply ULift.down_injective
      exact Subtype.val_injective hxp
    exact ⟨angleChart b hb raw,⟨raw,hraw,rfl⟩,heq ▸ hcenter⟩

  let T_A : TopologicalSpace.Opens ℝ := annulusControlTime
  let J_A : Circle × ↥T_A → E4 := fun p => F (annulusOpenToInterior p).val
  have hJ_A_original (p : Circle × ↥T_A) : J_A p = H (p.1, p.2.val) := by
    rfl
  have hmemJ_A : ∀ p : Circle × ↥T_A, J_A p ∈ K := by
    intro p
    exact hmemAI (annulusOpenToInterior p)
  have hJ_A_openEmbedding : _root_.Topology.IsOpenEmbedding
      (fun p : Circle × ↥T_A => (⟨J_A p, hmemJ_A p⟩ : ↥K)) := by
    exact annulus_normalized_open_embedding K F hmemAI hAI_openEmbedding
  have hJ_A_injective : Injective J_A := by
    exact annulus_normalized_injective K F hmemAI hAI_openEmbedding

  obtain ⟨hAIOpen_AP02, cAI_AP02, hAIManifold_AP02, hAnnulusAt⟩ :=
    Task0304AnnulusPhysicalControlledChart.actual_annulus_literal_chart_on_same_physical_sigma
      K hAtlas F hF_smooth hF_deriv_inj hmemAI hAI_openEmbedding
  /- Explicit two-layer global choice is the function/proof-preserving equivalent
     of choose chiAIAt ... rawAAt ... using hAnnulusAt. Every later construction
     uses the literal SAME rawAAt base.1, whose total physical inverse stays in scope. -/
  let chiAIAt : Circle → OpenPartialHomeomorph ↥ActualAnnulusInterior Plane :=
    fun z0 => Classical.choose (hAnnulusAt z0)
  have hParamAt (z0 : Circle) := Classical.choose_spec (hAnnulusAt z0)
  have hSrcAt (z0 : Circle) := (hParamAt z0).1
  have hTargetAt (z0 : Circle) := (hParamAt z0).2.1
  have hForwardAt (z0 : Circle) := (hParamAt z0).2.2.1
  have hGoodAt (z0 : Circle) := (hParamAt z0).2.2.2.1
  have hChartAt (z0 : Circle) := (hParamAt z0).2.2.2.2.1
  let rawAAt : Circle → OpenPartialHomeomorph (ULift.{u} ↥K) Plane :=
    fun z0 => Classical.choose ((hParamAt z0).2.2.2.2.2)
  have hRawAt (z0 : Circle) := Classical.choose_spec ((hParamAt z0).2.2.2.2.2)
  have hRawTargetAt (z0 : Circle) := (hRawAt z0).1
  have hRawInverseAt (z0 : Circle) := (hRawAt z0).2.1
  have hRawSourceAt (z0 : Circle) := (hRawAt z0).2.2.1
  have hRawMaxAt (z0 : Circle) := (hRawAt z0).2.2.2
  let U_A : (Circle × ↥T_A) → ℝ → Set (ULift.{u} ↥K) := fun base delta =>
    annulusPhysicalLift T_A K J_A hmemJ_A '' (annulusClockArc base.1 delta ×ˢ univ)

  have hAnnulusAnyClock :
      ∀ (base : Circle × ↥T_A) (delta phase : ℝ),
        0 < delta → (phase = 1 ∨ phase = -1) →
        (∀ theta : ℝ, |theta| < delta →
          base.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) base.1).source ∧
            0 < phase * deriv (nativeCircleChartClock base.1) theta) →
        ∃ chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane,
          CircleMember T_A K J_A hmemJ_A epsilonF chi ∧
          annulusPhysicalLift T_A K J_A hmemJ_A base ∈ chi.source ∧
          (∀ p : Circle × ↥T_A, p.1 ∈ annulusClockArc base.1 delta →
            annulusPhysicalLift T_A K J_A hmemJ_A p ∈ chi.source) ∧
          chi.source = (rawAAt base.1).source ∩ U_A base delta ∧
          chi.target = familyReflection (epsilonF * phase) ⁻¹'
            ((rawAAt base.1).target ∩ (rawAAt base.1).symm ⁻¹' U_A base delta) ∧
          (∀ x : Plane, chi.symm x =
            (rawAAt base.1).symm (familyReflection (epsilonF * phase) x)) := by
    intro base delta phase hdelta hphase hclock
    let chiAI := chiAIAt base.1
    let rawA := rawAAt base.1
    have hAIsource := hSrcAt base.1
    have hAItarget := hTargetAt base.1
    have hAIapply := hForwardAt base.1
    have hrawAtarget := hRawTargetAt base.1
    have hrawAinverse := hRawInverseAt base.1
    have hrawAforward := hRawSourceAt base.1
    have hrawAmax := hRawMaxAt base.1
    obtain ⟨hrawNativeTarget, hrawNativeInverse⟩ :=
      annulus_AP02_raw_circle_conditions K F base chiAI rawA
        hAIsource hAItarget hAIapply hrawAtarget hrawAinverse
    have hrawCenter : annulusPhysicalLift T_A K J_A hmemJ_A base ∈ rawA.source := by
      change (ULift.up
        (⟨F (annulusOpenToInterior base).val,
          hmemAI (annulusOpenToInterior base)⟩ : ↥K) : ULift.{u} ↥K) ∈ rawA.source
      exact annulus_AP02_normalized_center K F hmemAI base chiAI rawA
        hAIsource (fun a ha => (hrawAforward a ha).1)
    have hcoefficient : epsilonF * phase = 1 ∨ epsilonF * phase = -1 :=
      sign_product hepsilonF hphase
    let R : Plane ≃L[ℝ] Plane := angleEquiv (epsilonF * phase) hcoefficient
    have hRinverse : ∀ x : Plane,
        R.symm x = familyReflection (epsilonF * phase) x := by
      intro x
      simpa only [R, angleEquiv_symm_apply] using
        (angleCLM_eq_familyReflection (epsilonF * phase) x)
    have hRinverseFun : (R.symm : Plane → Plane) = familyReflection (epsilonF * phase) :=
      funext hRinverse
    have hLiftOpen : _root_.Topology.IsOpenEmbedding
        (annulusPhysicalLift T_A K J_A hmemJ_A) := by
      exact Homeomorph.ulift.symm.isOpenEmbedding.comp hJ_A_openEmbedding
    have hUOpen : IsOpen (U_A base delta) :=
      hLiftOpen.isOpenMap _ ((annulusClockArc_isOpen base.1 delta).prod isOpen_univ)
    let chi : OpenPartialHomeomorph (ULift.{u} ↥K) Plane :=
      (rawA.restrOpen (U_A base delta) hUOpen).transHomeomorph R.toHomeomorph
    have hsource : chi.source = rawA.source ∩ U_A base delta := by
      rfl
    have htargetR : chi.target =
        R.symm ⁻¹' (rawA.target ∩ rawA.symm ⁻¹' U_A base delta) := by
      rfl
    have htarget : chi.target = familyReflection (epsilonF * phase) ⁻¹'
        (rawA.target ∩ rawA.symm ⁻¹' U_A base delta) := by
      simpa only [hRinverseFun] using htargetR
    have hinverse : ∀ x : Plane,
        chi.symm x = rawA.symm (familyReflection (epsilonF * phase) x) := by
      intro x
      change rawA.symm (R.symm x) = rawA.symm (familyReflection (epsilonF * phase) x)
      rw [hRinverse x]
    have hsmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chi chi.source := by
      change ContMDiffOn (𝓡 2) (𝓡 2) ∞
        (fun q => R (rawA q)) (rawA.source ∩ U_A base delta)
      exact R.toContinuousLinearMap.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hrawAmax).mono inter_subset_left)
    have hinverseSmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ chi.symm chi.target := by
      change ContMDiffOn (𝓡 2) (𝓡 2) ∞
        (fun x => rawA.symm (R.symm x))
        (R.symm ⁻¹' (rawA.target ∩ rawA.symm ⁻¹' U_A base delta))
      exact (contMDiffOn_symm_of_mem_maximalAtlas hrawAmax).comp
        R.symm.toContinuousLinearMap.contMDiff.contMDiffOn (fun x hx => hx.1)
    have hmaximal : chi ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) :=
      chi.mem_maximalAtlas_of_contMDiffOn hsmooth hinverseSmooth
    have hAllArc : ∀ p : Circle × ↥T_A,
        p.1 ∈ annulusClockArc base.1 delta →
          annulusPhysicalLift T_A K J_A hmemJ_A p ∈ chi.source := by
      intro p hpArc
      have hpCircleSource : p.1 ∈ (extChartAt (𝓡 1) base.1).source := by
        rcases hpArc with ⟨theta, hthetaInterval, hangle⟩
        have hthetaAbs : |theta| < delta := abs_lt.mpr hthetaInterval
        have hthetaSource := (hclock theta hthetaAbs).1
        change base.1 * Circle.exp theta = p.1 at hangle
        rw [hangle] at hthetaSource
        exact hthetaSource
      have hpAISource : annulusOpenToInterior p ∈ chiAI.source := by
        rw [hAIsource]
        exact hpCircleSource
      have hpRawSource : annulusPhysicalLift T_A K J_A hmemJ_A p ∈ rawA.source := by
        change (ULift.up
          (⟨F (annulusOpenToInterior p).val,
            hmemAI (annulusOpenToInterior p)⟩ : ↥K) : ULift.{u} ↥K) ∈ rawA.source
        exact (hrawAforward (annulusOpenToInterior p) hpAISource).1
      rw [hsource]
      exact ⟨hpRawSource, ⟨p, ⟨hpArc, mem_univ _⟩, rfl⟩⟩
    have hbaseArc : base.1 ∈ annulusClockArc base.1 delta := by
      exact ⟨0, ⟨by linarith, hdelta⟩, by simp⟩
    have hcenter : annulusPhysicalLift T_A K J_A hmemJ_A base ∈ chi.source := by
      rw [hsource]
      exact ⟨hrawCenter, ⟨base, ⟨hbaseArc, mem_univ _⟩, rfl⟩⟩
    refine ⟨chi, ?_, hcenter, hAllArc, hsource, htarget, hinverse⟩
    refine ⟨base, delta, phase, rawA, hdelta, hphase, hclock,
      hrawNativeTarget, ?_, hrawAmax, ?_, ?_, ?_, hmaximal⟩
    · intro x hx
      simpa only [familyNativeParameter, J_A] using hrawNativeInverse x hx
    · change chi.source = rawA.source ∩ U_A base delta
      exact hsource
    · change chi.target = familyReflection (epsilonF * phase) ⁻¹'
        (rawA.target ∩ rawA.symm ⁻¹' U_A base delta)
      exact htarget
    · intro x hx
      exact hinverse x

  /- All admissible CircleMember charts; clock selection occurs ONLY in coverage.
     Mixed-edge matching can instead provide its existing seam delta/phase and use
     hAllArc together with the globally retained SAME rawAAt/chiAIAt witnesses. -/
  let C_A : Set (OpenPartialHomeomorph (ULift.{u} ↥K) Plane) :=
    {chi | CircleMember T_A K J_A hmemJ_A epsilonF chi}
  have hC_A_parameter_cover : ∀ base : Circle × ↥T_A,
      ∃ chi ∈ C_A, annulusPhysicalLift T_A K J_A hmemJ_A base ∈ chi.source := by
    intro base
    obtain ⟨delta, hdelta, phase, hphase, hclock⟩ :=
      existing_native_clock_certificate base.1
    obtain ⟨chi, hmember, hcenter, _hAllArc, _hsource, _htarget, _hinverse⟩ :=
      hAnnulusAnyClock base delta phase hdelta hphase hclock
    exact ⟨chi, hmember, hcenter⟩
  have hC_A_actual_cover : ∀ q : ULift.{u} ↥K, q.down.val ∈ range J_A →
      ∃ chi ∈ C_A, q ∈ chi.source := by
    intro q hq
    obtain ⟨base, hbase⟩ := hq
    obtain ⟨chi, hmember, hcenter⟩ := hC_A_parameter_cover base
    have hphysicalPoint : annulusPhysicalLift T_A K J_A hmemJ_A base = q := by
      apply ULift.ext
      apply Subtype.ext
      exact hbase
    exact ⟨chi, hmember, hphysicalPoint ▸ hcenter⟩
  have hC_A_maximal : C_A ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) := by
    intro chi hchi
    exact circleMember_maximal T_A K J_A hmemJ_A epsilonF chi hchi

  have hSeamToAnnulus :
      ∀ (eta : ℝ) (heta : 0 < eta) (V : TopologicalSpace.Opens ℝ)
        (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ)
          ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ↥V ∞)
        (r0 sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
        (hzero : (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = r0)
        (hnonpos : ∀ s, s.val ≤ 0 ↔ sigma * ((rho s : ℝ) - r0) ≤ 0)
        (hnonneg : ∀ s, 0 ≤ s.val ↔ 0 ≤ sigma * ((rho s : ℝ) - r0))
        (G : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) → E4)
        (hG_original : ∀ p, G p = H (p.1, (rho p.2 : ℝ)))
        (hmemG : ∀ p, G p ∈ K)
        (cG : ℝ) (hcG : cG = 1 ∨ cG = -1)
        (hcompatible : sigma * epsilonF * cG = 1)
        (baseG : Circle × ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
        (delta phase : ℝ) (hdelta : 0 < delta)
        (hphase : phase = 1 ∨ phase = -1)
        (hclock : ∀ theta : ℝ, |theta| < delta →
          baseG.1 * Circle.exp theta ∈ (extChartAt (𝓡 1) baseG.1).source ∧
            0 < phase * deriv (nativeCircleChartClock baseG.1) theta)
        (rawG chiG : OpenPartialHomeomorph (ULift.{u} ↥K) Plane)
        (hrawGtarget : rawG.target = seam_plane_to_native_model ⁻¹'
          (extChartAt ((𝓡 1).prod 𝓘(ℝ)) baseG).target)
        (hrawGinverse : ∀ y : Plane, (rawG.symm y).down.val = G
          ((extChartAt ((𝓡 1).prod 𝓘(ℝ)) baseG).symm (seam_plane_to_native_model y)))
        (hrawGmax : rawG ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K))
        (UG : Set (ULift.{u} ↥K))
        (hUG : UG = annulusPhysicalLift
          (⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) K G hmemG ''
            (annulusClockArc baseG.1 delta ×ˢ univ))
        (hchiGsource : chiG.source = rawG.source ∩ UG)
        (hchiGtarget : chiG.target = familyReflection (cG * phase) ⁻¹'
          (rawG.target ∩ rawG.symm ⁻¹' UG))
        (hchiGinverse : ∀ y : Plane,
          chiG.symm y = rawG.symm (familyReflection (cG * phase) y))
        (hchiGmax : chiG ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K))
        (chiA : OpenPartialHomeomorph (ULift.{u} ↥K) Plane) (hchiA : chiA ∈ C_A)
        (q : ULift.{u} ↥K) (hqG : q ∈ chiG.source) (hqA : q ∈ chiA.source),
        0 < LinearMap.det
          (fderiv ℝ (fun z : Plane => chiA (chiG.symm z)) (chiG q)).toLinearMap := by
    intro eta heta V rho r0 sigma hsigma hzero hnonpos hnonneg
      G hG_original hmemG cG hcG hcompatible baseG delta phase hdelta hphase hclock
      rawG chiG hrawGtarget hrawGinverse hrawGmax
      UG hUG hchiGsource hchiGtarget hchiGinverse hchiGmax chiA hchiA q hqG hqA
    let T_G : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta, isOpen_Ioo⟩
    have hchiAMember : CircleMember T_A K J_A hmemJ_A epsilonF chiA := hchiA
    have hqUG : q ∈ annulusPhysicalLift T_G K G hmemG ''
        (annulusClockArc baseG.1 delta ×ˢ univ) := by
      have hq := hqG
      rw [hchiGsource] at hq
      rw [hUG] at hq
      exact hq.2
    obtain ⟨pG, hpGArc, hpGPhysical⟩ := hqUG
    have hqJA : q.down.val ∈ range J_A :=
      circleMember_source_in_range T_A K J_A hmemJ_A epsilonF chiA hchiAMember q hqA
    obtain ⟨pA, hpAValue⟩ := hqJA
    have hpAPhysical : annulusPhysicalLift T_A K J_A hmemJ_A pA = q := by
      apply ULift.ext
      apply Subtype.ext
      exact hpAValue
    have hGValue : G pG = q.down.val := by
      exact congrArg (fun s : ULift.{u} ↥K => s.down.val) hpGPhysical
    have hHValue : H (pG.1, (rho pG.2 : ℝ)) = H (pA.1, pA.2.val) := by
      calc
        H (pG.1, (rho pG.2 : ℝ)) = G pG := (hG_original pG).symm
        _ = q.down.val := hGValue
        _ = J_A pA := hpAValue.symm
        _ = H (pA.1, pA.2.val) := hJ_A_original pA
    have hSameCircle : pG.1 = pA.1 :=
      congrArg Prod.fst (hH_injective hHValue)
    have hpAArc : pA.1 ∈ annulusClockArc baseG.1 delta := by
      rw [← hSameCircle]
      exact hpGArc.1
    let baseA : Circle × ↥T_A := (baseG.1, pA.2)
    /- Reuse the SAME supplied seam delta/phase/clock, with the literal SAME
       angular center. The annulus time component is pA.2 and is never identified
       with the seam's time subtype. -/
    obtain ⟨chiM, hchiMMember, _hchiMCenter, hchiMAllArc,
        hchiMsource, hchiMtarget, hchiMinverse⟩ :=
      hAnnulusAnyClock baseA delta phase hdelta hphase hclock
    have hqM : q ∈ chiM.source := by
      have hpAM := hchiMAllArc pA hpAArc
      rw [hpAPhysical] at hpAM
      exact hpAM
    have hcoefA : epsilonF * phase = 1 ∨ epsilonF * phase = -1 :=
      sign_product hepsilonF hphase
    have hcoefG : cG * phase = 1 ∨ cG * phase = -1 :=
      sign_product hcG hphase
    let Ra : Plane ≃L[ℝ] Plane := angleEquiv (epsilonF * phase) hcoefA
    let Rg : Plane ≃L[ℝ] Plane := angleEquiv (cG * phase) hcoefG
    have hRaInvol : ∀ x : Plane, Ra (Ra x) = x := by
      intro x
      simpa only [Ra, angleEquiv_apply] using
        (angleCLM_involutive (epsilonF * phase) hcoefA x)
    have hRaFunction : (Ra : Plane → Plane) = familyReflection (epsilonF * phase) := by
      funext x
      simpa only [Ra, angleEquiv_apply] using
        (angleCLM_eq_familyReflection (epsilonF * phase) x)
    have hRgFunction : (Rg : Plane → Plane) = familyReflection (cG * phase) := by
      funext x
      simpa only [Rg, angleEquiv_apply] using
        (angleCLM_eq_familyReflection (cG * phase) x)
    have hMtargetR : chiM.target = Ra ⁻¹'
        ((rawAAt baseG.1).target ∩ (rawAAt baseG.1).symm ⁻¹' U_A baseA delta) := by
      rw [hRaFunction]
      exact hchiMtarget
    have hGtargetR : chiG.target = Rg ⁻¹'
        (rawG.target ∩ rawG.symm ⁻¹' UG) := by
      rw [hRgFunction]
      exact hchiGtarget
    have hMinverseR : ∀ x : Plane, x ∈ chiM.target →
        chiM.symm x = (rawAAt baseG.1).symm (Ra x) := by
      intro x hx
      rw [hRaFunction]
      exact hchiMinverse x
    have hGinverseR : ∀ x : Plane, x ∈ chiG.target →
        chiG.symm x = rawG.symm (Rg x) := by
      intro x hx
      rw [hRgFunction]
      exact hchiGinverse x
    have hdetRa : LinearMap.det Ra.toContinuousLinearMap.toLinearMap = epsilonF * phase := by
      change LinearMap.det (angleCLM (epsilonF * phase)).toLinearMap = epsilonF * phase
      exact angleCLM_det (epsilonF * phase)
    have hdetRg : LinearMap.det Rg.toContinuousLinearMap.toLinearMap = cG * phase := by
      change LinearMap.det (angleCLM (cG * phase)).toLinearMap = cG * phase
      exact angleCLM_det (cG * phase)
    have hAinverseAS03 : ∀ x : Plane, ((rawAAt baseG.1).symm x).down.val =
        H (((chiAIAt baseG.1).symm x).val.1,
          ((chiAIAt baseG.1).symm x).val.2.val) := by
      intro x
      exact hRawInverseAt baseG.1 x
    have hGinverseAS03 : ∀ y : Plane,
        let p : Circle × ↥T_G :=
          (extChartAt ((𝓡 1).prod 𝓘(ℝ)) baseG).symm (seam_plane_to_native_model y)
        (rawG.symm y).down.val = H (p.1, (rho p.2 : ℝ)) := by
      intro y
      exact (hrawGinverse y).trans (hG_original _)
    have hGM : 0 < LinearMap.det
        (fderiv ℝ (fun z : Plane => chiM (chiG.symm z)) (chiG q)).toLinearMap :=
      seam_annulus_selected_AS03_positive K H hH_injective eta heta V rho
        r0 sigma hsigma hzero hnonpos hnonneg baseG
        (chiAIAt baseG.1) (hForwardAt baseG.1)
        (rawAAt baseG.1) rawG chiM chiG
        (hRawTargetAt baseG.1) hAinverseAS03 hrawGtarget hGinverseAS03
        (hRawMaxAt baseG.1) hrawGmax
        (U_A baseA delta) UG Ra Rg hRaInvol
        hMtargetR hGtargetR hMinverseR hGinverseR
        epsilonF cG phase hphase hcompatible hdetRa hdetRg q hqM hqG
    have hMmax : chiM ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) :=
      circleMember_maximal T_A K J_A hmemJ_A epsilonF chiM hchiMMember
    have hAmax : chiA ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (ULift.{u} ↥K) :=
      hC_A_maximal hchiA
    have hMA : 0 < LinearMap.det
        (fderiv ℝ (fun z : Plane => chiA (chiM.symm z)) (chiM q)).toLinearMap :=
      circleMember_ordered_positive T_A K J_A hJ_A_injective hmemJ_A epsilonF hepsilonF
        chiM chiA hchiMMember hchiAMember q hqM hqA
    exact positive_ordered_overlap_comp chiG chiM chiA hchiGmax hMmax hAmax
      q hqG hqM hqA hGM hMA

  have hCapToGF : ∀ cap ∈ C_F, ∀ seam ∈ C_GF,
      union_family_positive cap seam := by
    intro cap hcap seam hseam q hqcap hqseam
    have hseamMax := hC_GF_maximal seam hseam
    rcases hseam with ⟨base,delta,phase,raw,hdelta,hphase,hclock,
      hrawTarget,hrawInverse,hrawMax,hsource,htarget,hinverse,hmax,hcapEdge⟩
    have hy : seam q ∈ (seam.symm.trans cap).source := by
      refine ⟨seam.map_source hqseam, ?_⟩
      change seam.symm (seam q) ∈ cap.source
      rw [seam.left_inv hqseam]
      exact hqcap
    exact positive_ordered_overlap_reverse seam cap hseamMax (hCapFMax cap hcap)
      q hqseam hqcap (hcapEdge cap hcap (seam q) hy)
  have hGSToCap : ∀ seam ∈ C_GS, ∀ cap ∈ C_S,
      union_family_positive seam cap := by
    rintro seam ⟨seam0,hseam0,rfl⟩ cap ⟨cap0,hcap0,rfl⟩ q hqseam hqcap
    change q ∈ seam0.source at hqseam
    change q ∈ cap0.source at hqcap
    have hseamMax := hC_GS0_maximal seam0 hseam0
    rcases hseam0 with ⟨base,delta,phase,raw,hdelta,hphase,hclock,
      hrawTarget,hrawInverse,hrawMax,hsource,htarget,hinverse,hmax,hcapEdge⟩
    have hy : seam0 q ∈ (seam0.symm.trans cap0).source := by
      refine ⟨seam0.map_source hqseam, ?_⟩
      change seam0.symm (seam0 q) ∈ cap0.source
      rw [seam0.left_inv hqseam]
      exact hqcap
    exact same_angle_ordered_overlap_positive b hb seam0 cap0
      hseamMax (hCapS0Max cap0 hcap0) q hqseam hqcap
      (hcapEdge cap0 hcap0 (seam0 q) hy)
  have hGFToA : ∀ seam ∈ C_GF, ∀ ann ∈ C_A,
      union_family_positive seam ann := by
    intro seam hseam ann hann q hqseam hqann
    rcases hseam with ⟨base,delta,phase,raw,hdelta,hphase,hclock,
      hrawTarget,hrawInverse,hrawMax,hsource,htarget,hinverse,hmax,hcapEdge⟩
    let UG : Set Sigma := annulusPhysicalLift TchartF K GF hmemF ''
      (annulusClockArc base.1 delta ×ˢ univ)
    have hsource' : seam.source = raw.source ∩ UG := hsource
    have htarget' : seam.target = familyReflection (epsilonF*phase) ⁻¹'
        (raw.target ∩ raw.symm ⁻¹' UG) := htarget
    have hcompat : (1:ℝ)*epsilonF*epsilonF = 1 := by
      simpa only [one_mul] using sign_square hepsilonF
    apply hSeamToAnnulus etaF hetaF VF rhoF 1 1 (Or.inl rfl) hrhoF_zero
      (fun s => by simpa only [one_mul,sub_nonpos] using (hrhoF_sign s).1)
      (fun s => by simpa only [one_mul,sub_nonneg] using (hrhoF_sign s).2)
      GF (fun p => rfl) hmemF epsilonF hepsilonF hcompat
      base delta phase hdelta hphase hclock raw seam
      hrawTarget hrawInverse hrawMax UG rfl hsource' htarget' hinverse hmax
      ann hann q hqseam hqann
  have hGSToA : ∀ seam ∈ C_GS, ∀ ann ∈ C_A,
      union_family_positive seam ann := by
    rintro seam ⟨seam0,hseam0,rfl⟩ ann hann q hqseam hqann
    rcases hseam0 with ⟨base,delta,phase,raw,hdelta,hphase,hclock,
      hrawTarget,hrawInverse,hrawMax,hsource,htarget,hinverse,hmax,hcapEdge⟩
    let UG : Set Sigma := annulusPhysicalLift TS K GS hmemS ''
      (annulusClockArc base.1 delta ×ˢ univ)
    have hsource' : (angleChart b hb seam0).source = raw.source ∩ UG := hsource
    have hReflection (y : Plane) :
        familyReflection (epsilonS*phase) (angleEquiv b hb y) =
          familyReflection ((b*epsilonS)*phase) y := by
      change familyReflection (epsilonS*phase) (angleCLM b y) = _
      rw [angleCLM_eq_familyReflection, familyReflection_comp]
      congr 1
      ring
    have htarget' : (angleChart b hb seam0).target =
        familyReflection ((b*epsilonS)*phase) ⁻¹'
          (raw.target ∩ raw.symm ⁻¹' UG) := by
      rw [angleChart_target,htarget]
      ext y
      change familyReflection (epsilonS*phase) (angleEquiv b hb y) ∈
        (raw.target ∩ raw.symm ⁻¹' UG) ↔
        familyReflection ((b*epsilonS)*phase) y ∈ (raw.target ∩ raw.symm ⁻¹' UG)
      rw [hReflection]
    have hinverse' : ∀ y : Plane,
        (angleChart b hb seam0).symm y =
          raw.symm (familyReflection ((b*epsilonS)*phase) y) := by
      intro y
      change seam0.symm (angleEquiv b hb y) = _
      rw [hinverse,hReflection]
    have hcompat : (-1:ℝ)*epsilonF*(b*epsilonS) = 1 := by
      rw [hb_epsilonS]
      nlinarith [sign_square hepsilonF]
    have hnonpos : ∀ s : ↥TS,
        s.val ≤ 0 ↔ (-1:ℝ)*((rhoS s:ℝ)-(-1)) ≤ 0 := by
      intro s
      constructor
      · intro hs
        have hh := (hrhoS_sign s).1.mp hs
        linarith
      · intro hs
        exact (hrhoS_sign s).1.mpr (by linarith)
    have hnonneg : ∀ s : ↥TS,
        0 ≤ s.val ↔ 0 ≤ (-1:ℝ)*((rhoS s:ℝ)-(-1)) := by
      intro s
      constructor
      · intro hs
        have hh := (hrhoS_sign s).2.mp hs
        linarith
      · intro hs
        exact (hrhoS_sign s).2.mpr (by linarith)
    exact hSeamToAnnulus etaS hetaS VS rhoS (-1) (-1) (Or.inr rfl) hrhoS_zero
      hnonpos hnonneg GS (fun p => rfl) hmemS
      (b*epsilonS) (sign_product hb hepsilonS) hcompat
      base delta phase hdelta hphase hclock raw (angleChart b hb seam0)
      hrawTarget hrawInverse hrawMax UG rfl hsource' htarget' hinverse'
      (angleChart_maximal b hb seam0 hmax) ann hann q hqseam hqann
  have hAToGS : ∀ ann ∈ C_A, ∀ seam ∈ C_GS,
      union_family_positive ann seam := by
    intro ann hann seam hseam q hqann hqseam
    exact positive_ordered_overlap_reverse seam ann
      (hC_GS_maximal seam hseam) (hC_A_maximal hann) q hqseam hqann
      (hGSToA seam hseam ann hann q hqseam hqann)

  obtain ⟨hmemF_NE,hmemS_NE,hCF_CS_NE,hCF_AI_NE,hCS_AI_NE,
      hCF_PS_NE,hCS_PF_NE,hPF_PS_NE⟩ :=
    Task0304FiveFamilyNonedgeDisjointness.actual_five_family_nonedge_disjointness
      m hm h2 w Kprime v e aF aS etaF etaS haF_pos haS_pos hetaF hetaS
      (lt_trans hetaF_lt_eta0F heta0F_lt_epsF_sub_aF)
      (lt_trans hetaS_lt_eta0S heta0S_lt_epsS_sub_aS)
      VF VS rhoF rhoS hVF_sub hVS_sub H hH_injective
      hKminus_Kplus_disjoint hF_intersectF hF_intersectS
      hGF_positive hGS_positive hGF_equals_F_nonpos hGS_equals_F_nonpos
  have hC_A_source : ∀ chi ∈ C_A, ∀ p ∈ chi.source,
      iSigma p ∈ F '' ActualAnnulusInterior := by
    intro chi hchi p hp
    obtain ⟨a,ha⟩ := circleMember_source_in_range T_A K J_A hmemJ_A
      epsilonF chi hchi p hp
    exact ⟨(annulusOpenToInterior a).val,(annulusOpenToInterior a).property,ha⟩
  have hDisjoint02 : ∀ chi ∈ C_F, ∀ psi ∈ C_A,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCF_AI_NE.mono (hCapFSource chi hchi) (hC_A_source psi hpsi)
  have hDisjoint03 : ∀ chi ∈ C_F, ∀ psi ∈ C_GS,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCF_PS_NE.mono (hCapFSource chi hchi) (hC_GS_source psi hpsi)
  have hDisjoint04 : ∀ chi ∈ C_F, ∀ psi ∈ C_S,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCF_CS_NE.mono (hCapFSource chi hchi) (hCapSSource psi hpsi)
  have hDisjoint13 : ∀ chi ∈ C_GF, ∀ psi ∈ C_GS,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hPF_PS_NE.mono (hC_GF_source chi hchi) (hC_GS_source psi hpsi)
  have hDisjoint14 : ∀ chi ∈ C_GF, ∀ psi ∈ C_S,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCS_PF_NE.symm.mono (hC_GF_source chi hchi) (hCapSSource psi hpsi)
  have hDisjoint24 : ∀ chi ∈ C_A, ∀ psi ∈ C_S,
      Disjoint chi.source psi.source := by
    intro chi hchi psi hpsi
    exact hCS_AI_NE.symm.mono (hC_A_source chi hchi) (hCapSSource psi hpsi)
  have hFiveFamilyCover : ∀ p : Sigma,
      (∃ chi ∈ C_F,p ∈ chi.source) ∨
      (∃ chi ∈ C_GF,p ∈ chi.source) ∨
      (∃ chi ∈ C_A,p ∈ chi.source) ∨
      (∃ chi ∈ C_GS,p ∈ chi.source) ∨
      (∃ chi ∈ C_S,p ∈ chi.source) := by
    intro s
    have hs : s.down ∈ ((range jGS0 ∪ range jGF0) ∪
        ((range jFI0 ∪ range jSI0) ∪ range jAI0)) := by
      rw [hPhysicalFiveCover]
      trivial
    rcases hs with (⟨p,hp⟩ | ⟨p,hp⟩) | ((⟨p,hp⟩ | ⟨p,hp⟩) | ⟨p,hp⟩)
    · exact .inr (.inr (.inr (.inl (hC_GS_actual_cover s
        ⟨p,congrArg Subtype.val hp⟩))))
    · exact .inr (.inl (hC_GF_actual_cover s ⟨p,congrArg Subtype.val hp⟩))
    · exact .inl (hCapFCover s ⟨p.val,p.property,congrArg Subtype.val hp⟩)
    · exact .inr (.inr (.inr (.inr (hCapSCover s
        ⟨p.val,p.property,congrArg Subtype.val hp⟩))))
    · have hJ : J_A (annulusInteriorToOpen p) = s.down.val := by
        change F p.val = s.down.val
        exact congrArg Subtype.val hp
      exact .inr (.inr (.inl (hC_A_actual_cover s ⟨annulusInteriorToOpen p,hJ⟩)))

  have hC_A_positive : ∀ chi ∈ C_A, ∀ psi ∈ C_A,
      union_family_positive chi psi := by
    intro chi hchi psi hpsi p hp hp'
    exact circleMember_ordered_positive T_A K J_A hJ_A_injective hmemJ_A
      epsilonF hepsilonF chi psi hchi hpsi p hp hp'
  have hUnion := five_family_union_oriented C_F C_GF C_A C_GS C_S
    hCapFMax hC_GF_maximal hC_A_maximal hC_GS_maximal hCapSMax
    hCapFPositive hC_GF_positive hC_A_positive hC_GS_positive hCapSPositive
    hCapToGF hGFToA hAToGS hGSToCap
    hDisjoint02 hDisjoint03 hDisjoint04 hDisjoint13 hDisjoint14 hDisjoint24
    hFiveFamilyCover
  let C : Set (OpenPartialHomeomorph Sigma Plane) := C_F ∪ C_GF ∪ C_A ∪ C_GS ∪ C_S
  have hCoverC : ∀ p : Sigma, ∃ chi ∈ C,p ∈ chi.source := hUnion.1
  have hMaximalC : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ Sigma := hUnion.2.1
  have hPositiveC : ∀ chi ∈ C, ∀ psi ∈ C,
      ∀ y ∈ (chi.symm.trans psi).source,
        0 < LinearMap.det (fderiv ℝ (chi.symm.trans psi) y).toLinearMap := by
    intro chi hchi psi hpsi y hy
    have hpchi : chi.symm y ∈ chi.source := chi.map_target hy.1
    have hppsi : chi.symm y ∈ psi.source := hy.2
    have hpoint := hUnion.2.2 chi hchi psi hpsi (chi.symm y) hpchi hppsi
    have heq : chi (chi.symm y) = y := chi.right_inv hy.1
    change 0 < LinearMap.det
      (fderiv ℝ (fun z : Plane => psi (chi.symm z)) y).toLinearMap
    simpa only [heq] using hpoint

  exact ⟨cSigma,hM,hAtlas,hiSigma_smooth,hiSigma_immersion,
    C,hCoverC,hMaximalC,hPositiveC⟩

end KnotHolonomy.ProofExecution20261021.Task0304BallSafePositiveAtlas
