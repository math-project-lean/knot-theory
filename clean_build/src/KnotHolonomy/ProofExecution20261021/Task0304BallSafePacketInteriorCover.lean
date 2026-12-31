import KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover
import KnotHolonomy.ProofExecution20261021.Task0304OriginalRetainedSurfaceImagesDisjoint
import Batteries.Tactic.OpenPrivate

/-! Three actual strict interiors and two literal endpoint circles on ONE packet.
The endpoint circles are seam sets, not two-dimensional charts or open sets.
Every cap, annulus, inclusion and parameter comes from the supplied P. -/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketInteriorCover
open Set Function _root_.Topology
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket
open Task0304OriginalSurfaceActualCurveCutProduct
open Task0304OriginalRetainedSurfaceImagesDisjoint

open private actual_supplied_profile_annulus_F_cap_intersection
  actual_supplied_profile_annulus_S_cap_intersection
  from KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket
open private literal_interior_cover
  from KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover

private theorem actual_clock_cut_coordinates
    (S : CompactOrientedSurface.{u})
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (q : Circle → Boundary (S := S.core.carrier))
    (hq : ∀ z : Circle, (q z).val = S.boundary.map (e z)) :
    let f := initialRelativeFunction (S := S.core.carrier)
    let bc := core_boundary_conditions S.core
    let eps := collarWidth f bc
    ∀ t : ↥(Icc (0 : ℝ) eps),
      (∀ z : Circle, f (curve f bc (q z,t.val)) = 1 - t.val) ∧
      ∀ x : S.core.carrier, f x = 1 - t.val →
        ∃ z : Circle, x = curve f bc (q z,t.val) := by
  intro f bc eps t
  letI := nativeBoundaryChartedSpace (S := S.core.carrier)
  letI : Fact (0 < eps) := ⟨(collarWidth_spec f bc).1⟩
  letI := nativeTopstripChartedSpace f bc
  let q0 : Circle → Boundary (S := S.core.carrier) := fun z =>
    ⟨S.boundary.map z, by
      rw [← S.boundary.wholeBoundary]
      exact ⟨z,rfl⟩⟩
  obtain ⟨d,hzero,hvalue,hsmooth,hcurve,hlevel,hretained⟩ :=
    original_surface_actual_curve_cut_product S
  have hq0 (z : Circle) : q z = q0 (e z) := by
    apply Subtype.ext
    exact hq z
  refine ⟨?_,?_⟩
  · intro z
    have hx : curve f bc (q0 (e z),t.val) ∈
        {x : S.core.carrier | f x = 1 - t.val} := by
      rw [hlevel t]
      exact ⟨e z,rfl⟩
    change f (curve f bc (q0 (e z),t.val)) = 1 - t.val at hx
    rw [hq0 z]
    exact hx
  · intro x hx
    have hx0 : x ∈ {x : S.core.carrier | f x = 1 - t.val} := hx
    rw [hlevel t] at hx0
    obtain ⟨z,hz⟩ := hx0
    refine ⟨e.symm z,?_⟩
    have hqinv : q (e.symm z) = q0 z := by
      rw [hq0]
      simp
    rw [hqinv]
    exact hz.symm

/-- The actual strict-interior embeddings cover the same Sigma except for its
literal two endpoint circles. No seam chart or positive atlas is asserted. -/
theorem ball_safe_packet_strict_interiors_and_endpoint_cover
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    let FI := {x : P.SF.core.carrier | P.fF x < 1 - P.aF}
    let SI := {x : w.surface.core.carrier | P.fS x < 1 - P.aS}
    let AI : Set P.A := {p | -1 < p.2.val ∧ p.2.val < 1}
    let minus : ↥(Icc (-1 : ℝ) 1) := ⟨-1,le_rfl,by norm_num⟩
    let plus : ↥(Icc (-1 : ℝ) 1) := ⟨1,by norm_num,le_rfl⟩
    let seamS : Circle → P.Sigma := fun z => P.jA (ULift.up (z,minus))
    let seamF : Circle → P.Sigma := fun z => P.jA (ULift.up (z,plus))
    ∃ hFI : ∀ p : ↥FI, P.iF p.val ∈ P.K,
    ∃ hSI : ∀ p : ↥SI, P.iS p.val ∈ P.K,
    ∃ hAI : ∀ p : ↥AI, P.F p.val ∈ P.K,
    let jFI : ↥FI → P.Sigma := fun p => ULift.up ⟨P.iF p.val,hFI p⟩
    let jSI : ↥SI → P.Sigma := fun p => ULift.up ⟨P.iS p.val,hSI p⟩
    let jAI : ↥AI → P.Sigma := fun p => ULift.up ⟨P.F p.val,hAI p⟩
    _root_.Topology.IsOpenEmbedding jFI ∧
    _root_.Topology.IsOpenEmbedding jSI ∧
    _root_.Topology.IsOpenEmbedding jAI ∧
      ((range seamS ∪ range seamF) ∪ ((range jFI ∪ range jSI) ∪ range jAI)) = univ := by
  classical
  intro FI SI AI minus plus seamS seamF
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
  have hVgU : P.Vg ⊆ P.U := fun p hp => hTU (hAT (hVA (hVgV hp)))
  have hgraph : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
      (z, (0, (P.cF r.val,P.cS r.val))) ∈ P.Vg := by
    intro z r
    exact (hGraph z r.val 0 (by rw [abs_zero]; exact hTau.le)).1
  have hcapF := actual_supplied_profile_annulus_F_cap_intersection
    P.SF (Diffeomorph.refl (I := 𝓡 1) (M := Circle) (n := ∞))
    P.iF P.qF (fun _ => rfl) P.epsS P.zeroS rfl
    P.delta hDelta hDeltaF P.cF P.cS P.J P.F P.U P.Vg
    hJinj hTU hVgU hgraph hCaptureF hJF
    (fun r => by rw [hcSval]; exact hcSecondIff r) (fun _ _ => rfl)
  have hcapS := actual_supplied_profile_annulus_S_cap_intersection
    w.surface P.e P.iS P.qS (fun _ => rfl) P.epsF P.zeroF rfl
    P.delta hDelta hDeltaS P.cF P.cS P.J P.F P.U P.Vg
    hJinj hTU hVgU hgraph hCaptureS hJS
    (fun r => by rw [hcFval]; exact hcFirstIff r) (fun _ _ => rfl)
  have hcutF := actual_clock_cut_coordinates P.SF
    (Diffeomorph.refl (I := 𝓡 1) (M := Circle) (n := ∞))
    P.qF (fun _ => rfl) (P.cF 1)
  have hcutS := actual_clock_cut_coordinates w.surface P.e
    P.qS (fun _ => rfl) (P.cS (-1))
  have haF : 0 < P.aF := by
    change 0 < (P.cF 1).val
    rw [hcFval]
    have hh := hcSum 1
    rw [hcSecond 1 le_rfl,add_zero] at hh
    exact hh
  have haS : 0 < P.aS := by
    change 0 < (P.cS (-1)).val
    rw [hcSval]
    have hh := hcSum (-1)
    rw [hcFirst (-1) le_rfl,zero_add] at hh
    exact hh
  have hiF : _root_.Topology.IsEmbedding P.iF :=
    (_root_.Topology.IsEmbedding.subtypeVal).comp P.FF.embedding.isEmbedding
  have hiS : _root_.Topology.IsEmbedding P.iS := P.v.embedding.isEmbedding
  have hRF : IsClosed P.RF :=
    isClosed_le P.fF.contMDiff.continuous continuous_const
  have hRS : IsClosed P.RS :=
    isClosed_le P.fS.contMDiff.continuous continuous_const
  have hci : IsClosed (P.iF '' P.RF) :=
    (hRF.isCompact.image hiF.continuous).isClosed
  have hcj : IsClosed (P.iS '' P.RS) :=
    (hRS.isCompact.image hiS.continuous).isClosed
  have hcF : IsClosed (range P.F) := by
    have hFcont : Continuous P.F := hFembed.continuous
    have hh : IsCompact (P.F '' (univ : Set P.A)) :=
      (isCompact_univ : IsCompact (univ : Set P.A)).image hFcont
    simpa only [image_univ] using hh.isClosed
  have hdis : Disjoint (P.iF '' P.RF) (P.iS '' P.RS) :=
    original_retained_surface_images_disjoint P.SF w.surface _ _
      P.FF P.v P.aF P.aS haF haS
  have hFx : ∀ p x, P.F p = P.iF x →
      p.2.val = 1 ∧ P.fF x = 1 - P.aF := by
    intro p x hx
    obtain ⟨hr,hxcurve⟩ := (hcapF p.1 p.2 x).mp hx
    refine ⟨hr,?_⟩
    rw [hxcurve]
    exact hcutF.1 p.1
  have hFy : ∀ p y, P.F p = P.iS y →
      p.2.val = -1 ∧ P.fS y = 1 - P.aS := by
    intro p y hy
    obtain ⟨hr,hycurve⟩ := (hcapS p.1 p.2 y).mp hy
    refine ⟨hr,?_⟩
    rw [hycurve]
    exact hcutS.1 p.1
  let GF : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z => P.F (z,plus)
  let GS : Circle → KnotHolonomy.Unknotting.SphereChart.E4 := fun z => P.F (z,minus)
  have cutF : ∀ x, P.fF x = 1 - P.aF →
      P.iF x ∈ range GF ∧ P.iF x ∈ range P.F := by
    intro x hx
    obtain ⟨z,hz⟩ := hcutF.2 x hx
    have heq : P.F (z,plus) = P.iF x := (hcapF z plus x).mpr ⟨rfl,hz⟩
    exact ⟨⟨z,heq⟩,⟨(z,plus),heq⟩⟩
  have cutS : ∀ y, P.fS y = 1 - P.aS →
      P.iS y ∈ range GS ∧ P.iS y ∈ range P.F := by
    intro y hy
    obtain ⟨z,hz⟩ := hcutS.2 y hy
    have heq : P.F (z,minus) = P.iS y := (hcapS z minus y).mpr ⟨rfl,hz⟩
    exact ⟨⟨z,heq⟩,⟨(z,minus),heq⟩⟩
  have endF : ∀ p : P.A, p.2.val = 1 →
      P.F p ∈ range GF ∧ P.F p ∈ P.iF '' P.RF := by
    intro p hp
    have heq : p.2 = plus := Subtype.ext hp
    have hx : P.F p = P.iF (curve P.fF P.bcF (P.qF p.1,P.aF)) :=
      (hcapF p.1 p.2 _).mpr ⟨hp,rfl⟩
    refine ⟨⟨p.1,?_⟩,⟨curve P.fF P.bcF (P.qF p.1,P.aF),?_,hx.symm⟩⟩
    · change P.F (p.1,plus) = P.F p
      rw [← heq]
    · exact (hcutF.1 p.1).le
  have endS : ∀ p : P.A, p.2.val = -1 →
      P.F p ∈ range GS ∧ P.F p ∈ P.iS '' P.RS := by
    intro p hp
    have heq : p.2 = minus := Subtype.ext hp
    have hx : P.F p = P.iS (curve P.fS P.bcS (P.qS p.1,P.aS)) :=
      (hcapS p.1 p.2 _).mpr ⟨hp,rfl⟩
    refine ⟨⟨p.1,?_⟩,⟨curve P.fS P.bcS (P.qS p.1,P.aS),?_,hx.symm⟩⟩
    · change P.F (p.1,minus) = P.F p
      rw [← heq]
    · exact (hcutS.1 p.1).le
  have hmemS : ∀ z : Circle, GS z ∈ P.K :=
    fun z => Or.inl (Or.inr ⟨(z,minus),rfl⟩)
  have hmemF : ∀ z : Circle, GF z ∈ P.K :=
    fun z => Or.inl (Or.inr ⟨(z,plus),rfl⟩)
  obtain ⟨hFI,hSI,hAI,hjFI,hjSI,hjAI,hcover⟩ :=
    literal_interior_cover P.fF P.fS (1 - P.aF) (1 - P.aS)
      P.iF P.iS P.F GS GF hiF hiS hFembed hci hcj hcF hdis
      hFx hFy cutF cutS endF endS hmemS hmemF
  change ∀ p : ↥FI, P.iF p.val ∈ P.K at hFI
  change ∀ p : ↥SI, P.iS p.val ∈ P.K at hSI
  change ∀ p : ↥AI, P.F p.val ∈ P.K at hAI
  change _root_.Topology.IsOpenEmbedding
    (fun p : ↥FI => (⟨P.iF p.val,hFI p⟩ : ↥P.K)) at hjFI
  change _root_.Topology.IsOpenEmbedding
    (fun p : ↥SI => (⟨P.iS p.val,hSI p⟩ : ↥P.K)) at hjSI
  change _root_.Topology.IsOpenEmbedding
    (fun p : ↥AI => (⟨P.F p.val,hAI p⟩ : ↥P.K)) at hjAI
  change ((range (fun z => (⟨GS z,hmemS z⟩ : ↥P.K)) ∪
    range (fun z => (⟨GF z,hmemF z⟩ : ↥P.K))) ∪
    ((range (fun x : ↥FI => (⟨P.iF x.val,hFI x⟩ : ↥P.K)) ∪
      range (fun x : ↥SI => (⟨P.iS x.val,hSI x⟩ : ↥P.K))) ∪
        range (fun x : ↥AI => (⟨P.F x.val,hAI x⟩ : ↥P.K)))) = univ at hcover
  refine ⟨hFI,hSI,hAI,?_,?_,?_,?_⟩
  · exact (Homeomorph.ulift.symm : ↥P.K ≃ₜ P.Sigma).isOpenEmbedding.comp hjFI
  · exact (Homeomorph.ulift.symm : ↥P.K ≃ₜ P.Sigma).isOpenEmbedding.comp hjSI
  · exact (Homeomorph.ulift.symm : ↥P.K ≃ₜ P.Sigma).isOpenEmbedding.comp hjAI
  · ext p
    constructor
    · intro _
      trivial
    · intro _
      have hp : p.down ∈
          ((range (fun z => (⟨GS z,hmemS z⟩ : ↥P.K)) ∪
            range (fun z => (⟨GF z,hmemF z⟩ : ↥P.K))) ∪
            ((range (fun x : ↥FI => (⟨P.iF x.val,hFI x⟩ : ↥P.K)) ∪
              range (fun x : ↥SI => (⟨P.iS x.val,hSI x⟩ : ↥P.K))) ∪
                range (fun x : ↥AI => (⟨P.F x.val,hAI x⟩ : ↥P.K)))) := by
        rw [hcover]
        trivial
      rcases hp with ((hs | hf) | ((hfi | hsi) | hai))
      · obtain ⟨z,hz⟩ := hs
        exact Or.inl (Or.inl ⟨z,congrArg ULift.up hz⟩)
      · obtain ⟨z,hz⟩ := hf
        exact Or.inl (Or.inr ⟨z,congrArg ULift.up hz⟩)
      · obtain ⟨x,hx⟩ := hfi
        exact Or.inr (Or.inl (Or.inl ⟨x,congrArg ULift.up hx⟩))
      · obtain ⟨x,hx⟩ := hsi
        exact Or.inr (Or.inl (Or.inr ⟨x,congrArg ULift.up hx⟩))
      · obtain ⟨x,hx⟩ := hai
        exact Or.inr (Or.inr ⟨x,congrArg ULift.up hx⟩)

end KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketInteriorCover
