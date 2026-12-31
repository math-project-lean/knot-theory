import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionBothSeams
import Batteries.Tactic.OpenPrivate

/-! Given-data open neighborhoods of the actual two seam clocks on SAME P.
The two existing halfchart constructors keep every original P value fixed.
Only their set-image/topology glue is supplied here; no new surface atlas,
positive cover, H1 surjection or full filling is assumed or asserted. -/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u v

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeSeamOpenCharts
open Set Function _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceRelativeMorse SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology
open Task0304OriginalSurfacePositiveRoundingHalfChartConnection
open Task0304OriginalSliceRoundingHalfChartConnection
open Task0304OriginalRetainedSurfaceImagesDisjoint

open private actual_union_isOpen_range positive_seam_ambient_isEmbedding from
  KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionBothSeams
open private negative_seam_ambient_isEmbedding from
  KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionNegativeSeam
open private actual_supplied_profile_annulus_F_cap_intersection
  actual_supplied_profile_annulus_S_cap_intersection from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket

private theorem annulus_image_iff
    (H : Circle × ℝ → E4) (hH : Injective H)
    (eta : ℝ) (V : TopologicalSpace.Opens ℝ)
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ)
      ↥(⟨Ioo (-eta) eta,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ↥V ∞)
    (p : Circle × ↥(Icc (-1 : ℝ) 1)) :
    H (p.1,p.2.val) ∈ range
      (fun q : Circle × ↥(⟨Ioo (-eta) eta,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) =>
        H (q.1,(rho q.2 : ℝ))) ↔ p.2.val ∈ V := by
  constructor
  · rintro ⟨q,hq⟩
    have ht : (rho q.2 : ℝ) = p.2.val := congrArg Prod.snd (hH hq)
    rw [← ht]
    exact (rho q.2).property
  · intro hp
    refine ⟨(p.1,rho.symm ⟨p.2.val,hp⟩),?_⟩
    change H (p.1,(rho (rho.symm ⟨p.2.val,hp⟩) : ℝ)) = H (p.1,p.2.val)
    rw [rho.apply_symm_apply]

private theorem cap_image_iff
    {X : Type v} (f : X → ℝ) (i : X → E4) (hi : Injective i)
    (a eta0 eta : ℝ) (heta : 0 < eta) (heta0 : eta < eta0)
    (D : (Circle × ↥(Ioo (-eta0) eta0)) ≃
      {x : X // |(1-f x)-a| < eta0})
    (hD : ∀ q, f (D q).val = 1-(a+q.2.val))
    (G : Circle × ↥(Ioo (-eta) eta) → E4)
    (hpos : ∀ q, 0 ≤ q.2.val →
      G q = i (D (q.1,⟨q.2.val,by
        obtain ⟨hl,hr⟩ := q.2.property
        constructor <;> linarith⟩)).val)
    (hneg : ∀ q, q.2.val ≤ 0 → ∀ x, G q = i x → f x = 1-a)
    (p : {x : X // f x ≤ 1-a}) :
    i p.val ∈ range G ↔ 1-a-eta < f p.val := by
  constructor
  · rintro ⟨q,hq⟩
    by_cases hs : 0 ≤ q.2.val
    · have he := hi ((hpos q hs).symm.trans hq)
      have hv := hD (q.1,⟨q.2.val,by
        obtain ⟨hl,hr⟩ := q.2.property
        constructor <;> linarith⟩)
      rw [he] at hv
      linarith [q.2.property.2]
    · have hv := hneg q (le_of_lt (lt_of_not_ge hs)) p.val hq
      linarith
  · intro hp
    have ht0 : 0 ≤ 1-f p.val-a := by linarith [p.property]
    have habs : |(1-f p.val)-a| < eta0 := by
      rw [abs_of_nonneg ht0]
      linarith
    let p0 : {x : X // |(1-f x)-a| < eta0} := ⟨p.val,habs⟩
    let q0 := D.symm p0
    have hDq : (D q0).val = p.val := congrArg Subtype.val (D.apply_symm_apply p0)
    have ht : q0.2.val = 1-f p.val-a := by
      have hv := hD q0
      rw [hDq] at hv
      linarith
    let s : ↥(Ioo (-eta) eta) := ⟨q0.2.val,by
      rw [ht]
      constructor <;> linarith⟩
    have hs : 0 ≤ s.val := by change 0 ≤ q0.2.val; rw [ht]; exact ht0
    have hg := hpos (q0.1,s) hs
    have hlift : (⟨s.val,by
        obtain ⟨hl,hr⟩ := s.property
        constructor <;> linarith⟩ : ↥(Ioo (-eta0) eta0)) = q0.2 := Subtype.ext rfl
    rw [hlift] at hg
    exact ⟨(q0.1,s),hg.trans (congrArg i hDq)⟩

/-- Both actual seam neighborhoods on SAME supplied P, including all scalar
and physical halfchart data needed for the later ordinary/positive atlas. -/
theorem ball_safe_packet_actual_seam_open_charts
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    (∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < P.aF ∧ eta0 < P.epsF-P.aF ∧
      let T0 : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0) eta0,isOpen_Ioo⟩
      let U0 : TopologicalSpace.Opens P.SF.core.carrier :=
        ⟨{p | |(1-P.fF p)-P.aF| < eta0},
          isOpen_lt (((continuous_const.sub P.fF.contMDiff.continuous).sub
            continuous_const).abs) continuous_const⟩
      ∃ D : Diffeomorph ((𝓡 1).prod 𝓘(ℝ)) boundaryModel (Circle × ↥T0) ↥U0 ∞,
        (∀ q, (D q).val = curve P.fF P.bcF (P.qF q.1,P.aF+q.2.val)) ∧
        (∀ q, P.fF (D q).val = 1-(P.aF+q.2.val)) ∧
        (∀ q, P.fF (D q).val ≤ 1-P.aF ↔ 0 ≤ q.2.val) ∧
        ∃ (eta : ℝ) (heta : 0 < eta) (hetaeta0 : eta < eta0),
          ∃ V : TopologicalSpace.Opens ℝ, (1 : ℝ) ∈ V ∧ (V : Set ℝ) ⊆ Ioo (0 : ℝ) 2 ∧
            let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta,isOpen_Ioo⟩
            ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
              (rho ⟨0,by constructor <;> linarith⟩ : ℝ) = 1 ∧
              (∀ s, (P.cF (rho s)).val = P.aF+s.val) ∧
              (∀ s, (s.val ≤ 0 ↔ (rho s : ℝ) ≤ 1) ∧ (0 ≤ s.val ↔ (1 : ℝ) ≤ (rho s : ℝ))) ∧
              let G : Circle × ↥T → E4 := fun q => P.H (q.1,(rho q.2 : ℝ))
              ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) ∞ G ∧ Injective G ∧
              (∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) G p)) ∧
              (∀ p, 0 ≤ p.2.val → G p = P.iF (curve P.fF P.bcF (P.qF p.1,P.aF+p.2.val))) ∧
              (∀ p, p.2.val ≤ 0 → ∃ r : ↥(Icc (-1 : ℝ) 1),
                r.val = (rho p.2 : ℝ) ∧ G p = P.F (p.1,r)) ∧
              ∃ hmem : ∀ p, G p ∈ P.K,
                _root_.Topology.IsOpenEmbedding (fun p => (⟨G p,hmem p⟩ : ↥P.K)) ∧
                _root_.Topology.IsOpenEmbedding
                  (fun p => (ULift.up (⟨G p,hmem p⟩ : ↥P.K) : P.Sigma)) ∧
                (∀ z : Circle, P.jA (ULift.up (z,⟨1,by norm_num,le_rfl⟩)) ∈
                  range (fun p => (ULift.up (⟨G p,hmem p⟩ : ↥P.K) : P.Sigma)))) ∧
    (∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < P.aS ∧ eta0 < P.epsS-P.aS ∧
      let T0 : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0) eta0,isOpen_Ioo⟩
      let U0 : TopologicalSpace.Opens w.surface.core.carrier :=
        ⟨{p | |(1-P.fS p)-P.aS| < eta0},
          isOpen_lt (((continuous_const.sub P.fS.contMDiff.continuous).sub
            continuous_const).abs) continuous_const⟩
      ∃ D : Diffeomorph ((𝓡 1).prod 𝓘(ℝ)) boundaryModel (Circle × ↥T0) ↥U0 ∞,
        (∀ q, (D q).val = curve P.fS P.bcS (P.qS q.1,P.aS+q.2.val)) ∧
        (∀ q, P.fS (D q).val = 1-(P.aS+q.2.val)) ∧
        (∀ q, P.fS (D q).val ≤ 1-P.aS ↔ 0 ≤ q.2.val) ∧
        ∃ (eta : ℝ) (heta : 0 < eta) (hetaeta0 : eta < eta0),
          ∃ V : TopologicalSpace.Opens ℝ, (-1 : ℝ) ∈ V ∧ (V : Set ℝ) ⊆ Ioo (-2 : ℝ) 0 ∧
            let T : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta) eta,isOpen_Ioo⟩
            ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
              (rho ⟨0,by constructor <;> linarith⟩ : ℝ) = -1 ∧
              (∀ s, (P.cS (rho s)).val = P.aS+s.val) ∧
              (∀ s, (s.val ≤ 0 ↔ (-1 : ℝ) ≤ (rho s : ℝ)) ∧ (0 ≤ s.val ↔ (rho s : ℝ) ≤ -1)) ∧
              let G : Circle × ↥T → E4 := fun q => P.H (q.1,(rho q.2 : ℝ))
              ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) ∞ G ∧ Injective G ∧
              (∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ,E4) G p)) ∧
              (∀ p, 0 ≤ p.2.val → G p = P.iS (curve P.fS P.bcS (P.qS p.1,P.aS+p.2.val))) ∧
              (∀ p, p.2.val ≤ 0 → ∃ r : ↥(Icc (-1 : ℝ) 1),
                r.val = (rho p.2 : ℝ) ∧ G p = P.F (p.1,r)) ∧
              ∃ hmem : ∀ p, G p ∈ P.K,
                _root_.Topology.IsOpenEmbedding (fun p => (⟨G p,hmem p⟩ : ↥P.K)) ∧
                _root_.Topology.IsOpenEmbedding
                  (fun p => (ULift.up (⟨G p,hmem p⟩ : ↥P.K) : P.Sigma)) ∧
                (∀ z : Circle, P.jA (ULift.up (z,⟨-1,le_rfl,by norm_num⟩)) ∈
                  range (fun p => (ULift.up (⟨G p,hmem p⟩ : ↥P.K) : P.Sigma)))) := by
  classical
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  obtain ⟨haF,haFeps,haS,haSeps,hRemaining⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  have h := P.facts
  unfold ballSafePacketFacts at h
  rcases h with ⟨hBoundary,hBasis,hBasisSmooth,
    hJSmooth,hJF,hJS,hJzero,hJder,
    hUopen,hUaxis,hJinj,hDelta,hDeltaF,hDeltaS,
    hTcompact,hTU,hTembed,hAopen,hAaxis,hAT,hAembed,
    hVopen,hVaxis,hVA,hVder,
    hVgopen,hVgaxis,hVgV,hCaptureF,hCaptureS,hVgder,
    hKappa,hKappaF,hKappaS,hTau,hTauDelta,hTauF,hTauS,hTauKappa,
    hcSmooth,hcInj,hcBounds,hcSum,hcFirst,hcSecond,hcDer,hcFirstIff,hcSecondIff,
    hcFirstDer,hcSecondDer,hcFval,hcSval,hGraph,
    hHball,hHstrict,hHbefore,hHafter,hHSmooth,hHinj,hHimmersion,
    hAcompact,hFSmooth,hFembed,hFimmersion,
    hKcompact,hSigmaCompact,hiSigma,hjF,hjS,hjA,hjFvalue,hjSvalue,hjAvalue,hBall⟩
  obtain ⟨eta0F,heta0F,heta0Fa,heta0Feps,DF,hDFcurve,hDFvalue,hDFsign,
      etaF,hetaF,hetaF0,VF,hVFone,hVFwindow,rhoF,hrhoFzero,hrhoFvalue,hrhoFsign,
      hGFsm,hGFinj,hGFimm,hGFposD,hGFneg⟩ :=
    original_surface_positive_rounding_halfchart_connection
      P.SF P.iF P.epsS (collarWidth_spec P.fS P.bcS).1
      P.c hcSmooth hcSecond (hcFirstDer 1 (by norm_num))
      P.cF P.cS hcFval hcSval P.J hJF hHSmooth hHinj hHimmersion haF haFeps
  obtain ⟨eta0S,heta0S,heta0Sa,heta0Seps,DS,hDScurve,hDSvalue,hDSsign,
      etaS,hetaS,hetaS0,VS,hVSminus,hVSwindow,rhoS,hrhoSzero,hrhoSvalue,hrhoSsign,
      hGSsm,hGSinj,hGSimm,hGSposD,hGSneg⟩ :=
    original_surface_rounding_halfchart_connection
      w.surface P.e P.iS P.epsF (collarWidth_spec P.fF P.bcF).1
      P.c hcSmooth hcFirst (hcSecondDer (-1) (by norm_num))
      P.cF P.cS hcFval hcSval P.J hJS hHSmooth hHinj hHimmersion haS haSeps
  let TF : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaF) etaF,isOpen_Ioo⟩
  let TS : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaS) etaS,isOpen_Ioo⟩
  let GF : Circle × ↥TF → E4 := fun p => P.H (p.1,(rhoF p.2 : ℝ))
  let GS : Circle × ↥TS → E4 := fun p => P.H (p.1,(rhoS p.2 : ℝ))
  have hGFpos : ∀ p : Circle × ↥TF, 0 ≤ p.2.val →
      GF p = P.iF (curve P.fF P.bcF (P.qF p.1,P.aF+p.2.val)) := by
    intro p hp
    have hh := hGFposD p hp
    change GF p = P.iF (DF _).val at hh
    rw [hDFcurve] at hh
    exact hh
  have hGSpos : ∀ p : Circle × ↥TS, 0 ≤ p.2.val →
      GS p = P.iS (curve P.fS P.bcS (P.qS p.1,P.aS+p.2.val)) := by
    intro p hp
    have hh := hGSposD p hp
    change GS p = P.iS (DS _).val at hh
    rw [hDScurve] at hh
    exact hh
  have hVgU : P.Vg ⊆ P.U := fun p hp => hTU (hAT (hVA (hVgV hp)))
  have hgraph : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
      (z,(0,(P.cF r.val,P.cS r.val))) ∈ P.Vg := by
    intro z r
    exact (hGraph z r.val 0 (by rw [abs_zero]; exact hTau.le)).1
  have hFint := actual_supplied_profile_annulus_F_cap_intersection
    P.SF (Diffeomorph.refl (I := 𝓡 1) (M := Circle) (n := ∞))
    P.iF P.qF (fun _ => rfl) P.epsS P.zeroS rfl
    P.delta hDelta hDeltaF P.cF P.cS P.J P.F P.U P.Vg
    hJinj hTU hVgU hgraph hCaptureF hJF
    (fun r => by rw [hcSval]; exact hcSecondIff r) (fun _ _ => rfl)
  have hSint := actual_supplied_profile_annulus_S_cap_intersection
    w.surface P.e P.iS P.qS (fun _ => rfl) P.epsF P.zeroF rfl
    P.delta hDelta hDeltaS P.cF P.cS P.J P.F P.U P.Vg
    hJinj hTU hVgU hgraph hCaptureS hJS
    (fun r => by rw [hcFval]; exact hcFirstIff r) (fun _ _ => rfl)
  have hcutF (z : Circle) :
      P.fF (curve P.fF P.bcF (P.qF z,P.aF)) = 1-P.aF :=
    collarHomeomorph_value P.fF P.bcF (P.qF z,P.cF 1)
  have hcutS (z : Circle) :
      P.fS (curve P.fS P.bcS (P.qS z,P.aS)) = 1-P.aS :=
    collarHomeomorph_value P.fS P.bcS (P.qS z,P.cS (-1))
  have hdis : Disjoint (P.iF '' P.RF) (P.iS '' P.RS) :=
    original_retained_surface_images_disjoint P.SF w.surface
      (Task0304PhysicalCompactSeifertBundle.barePhysicalBoundaryRepresentative m hm)
      P.Kprime P.FF P.v P.aF P.aS haF haS
  have hiFemb : _root_.Topology.IsEmbedding P.iF :=
    (_root_.Topology.IsEmbedding.subtypeVal).comp P.FF.embedding.isEmbedding
  have hiSemb : _root_.Topology.IsEmbedding P.iS := P.v.embedding.isEmbedding
  have hmemF : ∀ p : Circle × ↥TF, GF p ∈ P.K := by
    intro p
    by_cases hs : 0 ≤ p.2.val
    · let x := (DF (p.1,⟨p.2.val,by
        obtain ⟨hl,hr⟩ := p.2.property
        constructor <;> linarith⟩)).val
      have hx : x ∈ P.RF := by
        change P.fF x ≤ 1-P.aF
        have hv := hDFvalue (p.1,⟨p.2.val,by
          obtain ⟨hl,hr⟩ := p.2.property
          constructor <;> linarith⟩)
        change P.fF x = 1-(P.aF+p.2.val) at hv
        linarith
      exact Or.inl (Or.inl ⟨x,hx,(hGFposD p hs).symm⟩)
    · obtain ⟨r,hr,hg⟩ := hGFneg p (le_of_lt (lt_of_not_ge hs))
      exact Or.inl (Or.inr ⟨(p.1,r),hg.symm⟩)
  have hmemS : ∀ p : Circle × ↥TS, GS p ∈ P.K := by
    intro p
    by_cases hs : 0 ≤ p.2.val
    · let x := (DS (p.1,⟨p.2.val,by
        obtain ⟨hl,hr⟩ := p.2.property
        constructor <;> linarith⟩)).val
      have hx : x ∈ P.RS := by
        change P.fS x ≤ 1-P.aS
        have hv := hDSvalue (p.1,⟨p.2.val,by
          obtain ⟨hl,hr⟩ := p.2.property
          constructor <;> linarith⟩)
        change P.fS x = 1-(P.aS+p.2.val) at hv
        linarith
      exact Or.inr ⟨x,hx,(hGSposD p hs).symm⟩
    · obtain ⟨r,hr,hg⟩ := hGSneg p (le_of_lt (lt_of_not_ge hs))
      exact Or.inl (Or.inr ⟨(p.1,r),hg.symm⟩)
  have hNoS : ∀ p : ↥P.RS, P.iS p.val ∉ range GF := by
    intro p hp
    obtain ⟨q,hq⟩ := hp
    by_cases hs : 0 ≤ q.2.val
    · let x := (DF (q.1,⟨q.2.val,by
        obtain ⟨hl,hr⟩ := q.2.property
        constructor <;> linarith⟩)).val
      have hx : x ∈ P.RF := by
        change P.fF x ≤ 1-P.aF
        have hv := hDFvalue (q.1,⟨q.2.val,by
          obtain ⟨hl,hr⟩ := q.2.property
          constructor <;> linarith⟩)
        change P.fF x = 1-(P.aF+q.2.val) at hv
        linarith
      exact (Set.disjoint_left.mp hdis)
        ⟨x,hx,(hGFposD q hs).symm.trans hq⟩ ⟨p.val,p.property,rfl⟩
    · obtain ⟨r,hr,hg⟩ := hGFneg q (le_of_lt (lt_of_not_ge hs))
      have he := (hSint q.1 r p.val).mp (hg.symm.trans hq)
      have hpositive := (hVFwindow (rhoF q.2).property).1
      rw [← hr,he.1] at hpositive
      norm_num at hpositive
  have hNoF : ∀ p : ↥P.RF, P.iF p.val ∉ range GS := by
    intro p hp
    obtain ⟨q,hq⟩ := hp
    by_cases hs : 0 ≤ q.2.val
    · let x := (DS (q.1,⟨q.2.val,by
        obtain ⟨hl,hr⟩ := q.2.property
        constructor <;> linarith⟩)).val
      have hx : x ∈ P.RS := by
        change P.fS x ≤ 1-P.aS
        have hv := hDSvalue (q.1,⟨q.2.val,by
          obtain ⟨hl,hr⟩ := q.2.property
          constructor <;> linarith⟩)
        change P.fS x = 1-(P.aS+q.2.val) at hv
        linarith
      exact (Set.disjoint_left.mp hdis) ⟨p.val,p.property,rfl⟩
        ⟨x,hx,(hGSposD q hs).symm.trans hq⟩
    · obtain ⟨r,hr,hg⟩ := hGSneg q (le_of_lt (lt_of_not_ge hs))
      have he := (hFint q.1 r p.val).mp (hg.symm.trans hq)
      have hnegative := (hVSwindow (rhoS q.2).property).2
      rw [← hr,he.1] at hnegative
      norm_num at hnegative
  have hAnnF : ∀ p : P.A, P.F p ∈ range GF ↔ p.2.val ∈ VF :=
    annulus_image_iff P.H hHinj etaF VF rhoF
  have hAnnS : ∀ p : P.A, P.F p ∈ range GS ↔ p.2.val ∈ VS :=
    annulus_image_iff P.H hHinj etaS VS rhoS
  have hNegCutF : ∀ q : Circle × ↥TF, q.2.val ≤ 0 → ∀ x,
      GF q = P.iF x → P.fF x = 1-P.aF := by
    intro q hs x hx
    obtain ⟨r,hr,hg⟩ := hGFneg q hs
    have he := (hFint q.1 r x).mp (hg.symm.trans hx)
    rw [he.2]
    exact hcutF q.1
  have hNegCutS : ∀ q : Circle × ↥TS, q.2.val ≤ 0 → ∀ x,
      GS q = P.iS x → P.fS x = 1-P.aS := by
    intro q hs x hx
    obtain ⟨r,hr,hg⟩ := hGSneg q hs
    have he := (hSint q.1 r x).mp (hg.symm.trans hx)
    rw [he.2]
    exact hcutS q.1
  have hPreF : ∀ p : ↥P.RF, P.iF p.val ∈ range GF ↔
      1-P.aF-etaF < P.fF p.val :=
    cap_image_iff P.fF P.iF hiFemb.injective P.aF eta0F etaF hetaF hetaF0
      DF.toEquiv hDFvalue GF hGFposD hNegCutF
  have hPreS : ∀ p : ↥P.RS, P.iS p.val ∈ range GS ↔
      1-P.aS-etaS < P.fS p.val :=
    cap_image_iff P.fS P.iS hiSemb.injective P.aS eta0S etaS hetaS hetaS0
      DS.toEquiv hDSvalue GS hGSposD hNegCutS
  have hRFclosed : IsClosed P.RF := isClosed_le P.fF.contMDiff.continuous continuous_const
  have hRSclosed : IsClosed P.RS := isClosed_le P.fS.contMDiff.continuous continuous_const
  have hiF : Continuous P.iF := continuous_subtype_val.comp P.FF.embedding.contMDiff.continuous
  have hiS : Continuous P.iS := P.v.embedding.contMDiff.continuous
  have hOpenS : IsOpen (range (fun p => (⟨GS p,hmemS p⟩ : ↥P.K))) :=
    actual_union_isOpen_range P.RF P.RS hRFclosed hRSclosed P.iF P.F P.iS
      hiF hFSmooth.continuous hiS GS hmemS
      (fun p : P.A => p.2.val ∈ (VS : Set ℝ))
      (fun p : ↥P.RS => 1-P.aS-etaS < P.fS p.val)
      (VS.isOpen.preimage (continuous_subtype_val.comp continuous_snd))
      (isOpen_lt continuous_const (P.fS.contMDiff.continuous.comp continuous_subtype_val))
      hNoF hAnnS hPreS
  have hUnionSwap : (P.iS '' P.RS ∪ range P.F) ∪ P.iF '' P.RF = P.K := by
    ext x
    simp only [BallSafeChosenPacket.K,Set.mem_union]
    tauto
  let hmemSwap : ∀ p : Circle × ↥TF,
      GF p ∈ (P.iS '' P.RS ∪ range P.F) ∪ P.iF '' P.RF := by
    intro p
    rw [hUnionSwap]
    exact hmemF p
  have hOpenSwap : IsOpen (range (fun p =>
      (⟨GF p,hmemSwap p⟩ : ↥((P.iS '' P.RS ∪ range P.F) ∪ P.iF '' P.RF)))) :=
    actual_union_isOpen_range P.RS P.RF hRSclosed hRFclosed P.iS P.F P.iF
      hiS hFSmooth.continuous hiF GF hmemSwap
      (fun p : P.A => p.2.val ∈ (VF : Set ℝ))
      (fun p : ↥P.RF => 1-P.aF-etaF < P.fF p.val)
      (VF.isOpen.preimage (continuous_subtype_val.comp continuous_snd))
      (isOpen_lt continuous_const (P.fF.contMDiff.continuous.comp continuous_subtype_val))
      hNoS hAnnF hPreF
  have hOpenF : IsOpen (range (fun p => (⟨GF p,hmemF p⟩ : ↥P.K))) := by
    let eK := Homeomorph.setCongr hUnionSwap
    have heq : (fun p => (⟨GF p,hmemF p⟩ : ↥P.K)) =
        eK ∘ (fun p =>
          (⟨GF p,hmemSwap p⟩ : ↥((P.iS '' P.RS ∪ range P.F) ∪ P.iF '' P.RF))) := by
      funext p
      apply Subtype.ext
      rfl
    rw [heq,Set.range_comp]
    exact eK.isOpenMap _ hOpenSwap
  have hEmbF : _root_.Topology.IsEmbedding GF :=
    positive_seam_ambient_isEmbedding TF VF rhoF hVFwindow P.H hHSmooth.continuous hHinj
  have hEmbS : _root_.Topology.IsEmbedding GS :=
    negative_seam_ambient_isEmbedding TS VS rhoS hVSwindow P.H hHSmooth.continuous hHinj
  have hopenF : _root_.Topology.IsOpenEmbedding
      (fun p => (⟨GF p,hmemF p⟩ : ↥P.K)) := ⟨hEmbF.codRestrict P.K hmemF,hOpenF⟩
  have hopenS : _root_.Topology.IsOpenEmbedding
      (fun p => (⟨GS p,hmemS p⟩ : ↥P.K)) := ⟨hEmbS.codRestrict P.K hmemS,hOpenS⟩
  have hopenFLift : _root_.Topology.IsOpenEmbedding
      (fun p => (ULift.up (⟨GF p,hmemF p⟩ : ↥P.K) : P.Sigma)) :=
    (Homeomorph.ulift : P.Sigma ≃ₜ ↥P.K).symm.isOpenEmbedding.comp hopenF
  have hopenSLift : _root_.Topology.IsOpenEmbedding
      (fun p => (ULift.up (⟨GS p,hmemS p⟩ : ↥P.K) : P.Sigma)) :=
    (Homeomorph.ulift : P.Sigma ≃ₜ ↥P.K).symm.isOpenEmbedding.comp hopenS
  constructor
  · refine ⟨eta0F,heta0F,heta0Fa,heta0Feps,DF,hDFcurve,hDFvalue,hDFsign,
      etaF,hetaF,hetaF0,VF,hVFone,hVFwindow,rhoF,hrhoFzero,hrhoFvalue,hrhoFsign,
      hGFsm,hGFinj,hGFimm,hGFpos,hGFneg,hmemF,hopenF,hopenFLift,?_⟩
    intro z
    let zeroT : ↥TF := ⟨0,by constructor <;> linarith⟩
    refine ⟨(z,zeroT),?_⟩
    apply ULift.down_injective
    apply Subtype.ext
    change P.H (z,(rhoF zeroT : ℝ)) = P.H (z,1)
    have hz : (rhoF zeroT : ℝ) = 1 := hrhoFzero
    rw [hz]
  · refine ⟨eta0S,heta0S,heta0Sa,heta0Seps,DS,hDScurve,hDSvalue,hDSsign,
      etaS,hetaS,hetaS0,VS,hVSminus,hVSwindow,rhoS,hrhoSzero,hrhoSvalue,hrhoSsign,
      hGSsm,hGSinj,hGSimm,hGSpos,hGSneg,hmemS,hopenS,hopenSLift,?_⟩
    intro z
    let zeroT : ↥TS := ⟨0,by constructor <;> linarith⟩
    refine ⟨(z,zeroT),?_⟩
    apply ULift.down_injective
    apply Subtype.ext
    change P.H (z,(rhoS zeroT : ℝ)) = P.H (z,-1)
    have hz : (rhoS zeroT : ℝ) = -1 := hrhoSzero
    rw [hz]

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeSeamOpenCharts
