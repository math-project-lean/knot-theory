import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketInteriorCover
import KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketTopology
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaCapRightHomotopies
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaH1CapSurjection
import Batteries.Tactic.OpenPrivate

/-! Open cap complements and actual cap retractions on ONE supplied packet.
U omits precisely the retained S image; V omits precisely the retained F image.
The full original P and its physical maps are never selected again. -/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeOpenCapRetractions
open Set Function _root_.Topology CategoryTheory
open KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse SurfaceHomology
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology
open Task0304OriginalRetainedSurfaceImagesDisjoint
open Task0304ActualC0InclusionIntersection Task0304ActualH1CoverSurjection

open private closedPaste_two
  from KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaCapRightHomotopies
open private h1_right_homotopy_apply
  from KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaH1CapSurjection
open private actual_clock_cut_coordinates
  from KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketInteriorCover
open private actual_supplied_profile_annulus_F_cap_intersection
  actual_supplied_profile_annulus_S_cap_intersection
  from KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket

private theorem retract_from_closed_annulus
    (Cap X : Type u) [TopologicalSpace Cap] [TopologicalSpace X]
    (inc : C(Cap,X)) (hinc : _root_.Topology.IsEmbedding inc)
    (ann : Set X) (hcap : IsClosed (range inc)) (hann : IsClosed ann)
    (hcover : range inc ∪ ann = univ)
    (annHom : C(unitInterval × ↥ann,X))
    (hzero : ∀ x : ↥ann, annHom (0,x) = x.val)
    (hfix : ∀ (t : unitInterval) (x : ↥ann),
      x.val ∈ range inc → annHom (t,x) = x.val)
    (hone : ∀ x : ↥ann, annHom (1,x) ∈ range inc) :
    ∃ ret : C(X,Cap), ret.comp inc = ContinuousMap.id Cap ∧
      (inc.comp ret).Homotopic (ContinuousMap.id X) := by
  classical
  let s : Set (unitInterval × X) := Prod.snd ⁻¹' range inc
  let t : Set (unitInterval × X) := Prod.snd ⁻¹' ann
  have hs : IsClosed s := hcap.preimage continuous_snd
  have ht : IsClosed t := hann.preimage continuous_snd
  have hc : s ∪ t = univ := by
    change (Prod.snd ⁻¹' range inc) ∪ (Prod.snd ⁻¹' ann) = univ
    rw [← preimage_union,hcover]
    rfl
  let f : C(↥s,X) := ⟨fun p => p.val.2,
    continuous_snd.comp continuous_subtype_val⟩
  let toAnn : C(↥t,unitInterval × ↥ann) :=
    ⟨fun p => (p.val.1,⟨p.val.2,p.property⟩),
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun p => p.property))⟩
  let g : C(↥t,X) := annHom.comp toAnn
  have hfg : ∀ p (hp : p ∈ s) (hq : p ∈ t), f ⟨p,hp⟩ = g ⟨p,hq⟩ := by
    intro p hp hq
    exact (hfix p.1 ⟨p.2,hq⟩ hp).symm
  obtain ⟨H,hHs,hHt⟩ := closedPaste_two s t hs ht hc f g hfg
  have hHfix (a : unitInterval) (p : Cap) : H (a,inc p) = inc p := by
    exact hHs ⟨(a,inc p),⟨p,rfl⟩⟩
  have hHzero (x : X) : H (0,x) = x := by
    have hx : x ∈ range inc ∪ ann := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact hHs ⟨(0,x),hx⟩
    · exact (hHt ⟨(0,x),hx⟩).trans (hzero ⟨x,hx⟩)
  have hHone (x : X) : H (1,x) ∈ range inc := by
    have hx : x ∈ range inc ∪ ann := by rw [hcover]; trivial
    rcases hx with hx | hx
    · have he : H (1,x) = x := hHs ⟨(1,x),hx⟩
      exact he.symm ▸ hx
    · have he : H (1,x) = annHom (1,⟨x,hx⟩) := hHt ⟨(1,x),hx⟩
      exact he.symm ▸ hone ⟨x,hx⟩
  let finish : C(X,X) := ⟨fun x => H (1,x),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let finishRange : C(X,range inc) := ⟨fun x => ⟨finish x,hHone x⟩,
    finish.continuous.subtype_mk hHone⟩
  let ret : C(X,Cap) :=
    (⟨hinc.toHomeomorph.symm,hinc.toHomeomorph.symm.continuous⟩ :
      C(range inc,Cap)).comp finishRange
  have hret (x : X) : inc (ret x) = H (1,x) := by
    change inc (hinc.toHomeomorph.symm (finishRange x)) = (finishRange x).val
    have hh := congrArg (fun y : range inc => y.val)
      (hinc.toHomeomorph.apply_symm_apply (finishRange x))
    simpa only [Topology.IsEmbedding.toHomeomorph_apply_coe] using hh
  have hleft : ret.comp inc = ContinuousMap.id Cap := by
    apply ContinuousMap.ext
    intro p
    apply hinc.injective
    exact (hret (inc p)).trans (hHfix 1 p)
  let hom : (ContinuousMap.id X).Homotopy (inc.comp ret) :=
    { toContinuousMap := H
      map_zero_left := hHzero
      map_one_left := fun x => (hret x).symm }
  exact ⟨ret,hleft,⟨hom.symm⟩⟩

private def annulusSlide (endpoint : ↥(Icc (-1 : ℝ) 1)) :
    C(unitInterval × (Circle × ↥(Icc (-1 : ℝ) 1)),
      Circle × ↥(Icc (-1 : ℝ) 1)) where
  toFun p := (p.2.1,⟨(1 - (p.1 : ℝ)) * p.2.2.val + (p.1 : ℝ) * endpoint.val,by
    have ht := p.1.property
    have hr := p.2.2.property
    have he := endpoint.property
    have hlo := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [hr.1] : 0 ≤ p.2.2.val + 1)
    have hel := mul_nonneg ht.1 (by linarith [he.1] : 0 ≤ endpoint.val + 1)
    have hhi := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hr.2)
    have heh := mul_nonneg ht.1 (sub_nonneg.mpr he.2)
    constructor <;> nlinarith only [hlo,hel,hhi,heh]⟩)
  continuous_toFun := by
    apply Continuous.prodMk (continuous_fst.comp continuous_snd)
    apply Continuous.subtype_mk
    have ht : Continuous (fun p : unitInterval × (Circle × ↥(Icc (-1 : ℝ) 1)) =>
        (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hr : Continuous (fun p : unitInterval × (Circle × ↥(Icc (-1 : ℝ) 1)) =>
        p.2.2.val) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact ((continuous_const.sub ht).mul hr).add (ht.mul continuous_const)

private theorem annulusSlide_zero (endpoint : ↥(Icc (-1 : ℝ) 1))
    (a : Circle × ↥(Icc (-1 : ℝ) 1)) : annulusSlide endpoint (0,a) = a := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [annulusSlide]

private theorem annulusSlide_fixed (endpoint : ↥(Icc (-1 : ℝ) 1))
    (t : unitInterval) (a : Circle × ↥(Icc (-1 : ℝ) 1)) (ha : a.2 = endpoint) :
    annulusSlide endpoint (t,a) = a := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (1 - (t : ℝ)) * a.2.val + (t : ℝ) * endpoint.val = a.2.val
    rw [ha]
    ring

/-- The same retained caps are deformation retracts of an actual open cover,
and in the original genus-zero branch their actual F inclusion is H1-surjective. -/
theorem ball_safe_open_caps_retractions_and_h1_surjection
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    let U : Set P.Sigma := {x | P.iSigma x ∉ P.iS '' P.RS}
    let V : Set P.Sigma := {x | P.iSigma x ∉ P.iF '' P.RF}
    IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
    ∃ (incF : C(ULift.{u} ↥P.RF,↥U)) (retF : C(↥U,ULift.{u} ↥P.RF)),
      (∀ p, (incF p).val = P.jF p) ∧
      retF.comp incF = ContinuousMap.id (ULift.{u} ↥P.RF) ∧
      (incF.comp retF).Homotopic (ContinuousMap.id ↥U) ∧
    ∃ (incS : C(↥P.RS,↥V)) (retS : C(↥V,↥P.RS)),
      (∀ p, (incS p).val = P.jS p) ∧
      retS.comp incS = ContinuousMap.id ↥P.RS ∧
      (incS.comp retS).Homotopic (ContinuousMap.id ↥V) ∧
      (∃ x0 : ↥(U ∩ V), ∀ x : ↥(U ∩ V), Nonempty (Path x0 x)) ∧
    ∃ jFcont : C(ULift.{u} ↥P.RF,P.Sigma),
      (∀ p, jFcont p = P.jF p) ∧
      (HasClassicalGenus w.surface.core 0 →
        Function.Surjective (H1Functor.map (TopCat.ofHom jFcont)).hom) := by
  classical
  intro U V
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
  have hFEmb : _root_.Topology.IsEmbedding P.F := hFembed
  have hJFEmb : _root_.Topology.IsEmbedding P.jF := hjF
  have hJSEmb : _root_.Topology.IsEmbedding P.jS := hjS
  have hJAEmb : _root_.Topology.IsEmbedding P.jA := hjA
  have hSigmaEmb : _root_.Topology.IsEmbedding P.iSigma := hiSigma
  have hVgU : P.Vg ⊆ P.U := fun p hp => hTU (hAT (hVA (hVgV hp)))
  have hgraph : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
      (z,(0,(P.cF r.val,P.cS r.val))) ∈ P.Vg := by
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
  obtain ⟨haF,haFeps,haS,haSeps,jF0,hjF0,EF,hEF,hTF,hRSzero⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  have hiF : _root_.Topology.IsEmbedding P.iF :=
    _root_.Topology.IsEmbedding.subtypeVal.comp P.FF.embedding.isEmbedding
  have hiS : _root_.Topology.IsEmbedding P.iS := P.v.embedding.isEmbedding
  have hRF : IsClosed P.RF := isClosed_le P.fF.contMDiff.continuous continuous_const
  have hRS : IsClosed P.RS := isClosed_le P.fS.contMDiff.continuous continuous_const
  letI : CompactSpace ↥P.RF := isCompact_iff_compactSpace.mp hRF.isCompact
  letI : CompactSpace ↥P.RS := isCompact_iff_compactSpace.mp hRS.isCompact
  have hImageF : IsClosed (P.iF '' P.RF) := (hRF.isCompact.image hiF.continuous).isClosed
  have hImageS : IsClosed (P.iS '' P.RS) := (hRS.isCompact.image hiS.continuous).isClosed
  have hAnn : IsClosed (range P.F) := by
    have hh : IsCompact (P.F '' (univ : Set P.A)) := isCompact_univ.image hFEmb.continuous
    simpa only [image_univ] using hh.isClosed
  have hDis : Disjoint (P.iF '' P.RF) (P.iS '' P.RS) :=
    original_retained_surface_images_disjoint P.SF w.surface _ _ P.FF P.v P.aF P.aS haF haS
  have hU : IsOpen U := hImageS.isOpen_compl.preimage hSigmaEmb.continuous
  have hV : IsOpen V := hImageF.isOpen_compl.preimage hSigmaEmb.continuous
  have hCover : U ∪ V = univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      by_cases hs : P.iSigma x ∈ P.iS '' P.RS
      · exact Or.inr (fun hf => Set.disjoint_left.mp hDis hf hs)
      · exact Or.inl hs
  have hjFU (p : ULift.{u} ↥P.RF) : P.jF p ∈ U := by
    intro hs
    exact Set.disjoint_left.mp hDis ⟨p.down.val,p.down.property,rfl⟩ hs
  have hjSV (p : ↥P.RS) : P.jS p ∈ V := by
    intro hf
    exact Set.disjoint_left.mp hDis hf ⟨p.val,p.property,rfl⟩
  have hAnnF (a : P.A) : P.F a ∈ P.iF '' P.RF ↔ a.2.val = 1 := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ((hcapF a.1 a.2 x).mp he.symm).1
    · intro hr
      refine ⟨curve P.fF P.bcF (P.qF a.1,P.aF),(hcutF.1 a.1).le,?_⟩
      exact ((hcapF a.1 a.2 _).mpr ⟨hr,rfl⟩).symm
  have hAnnS (a : P.A) : P.F a ∈ P.iS '' P.RS ↔ a.2.val = -1 := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ((hcapS a.1 a.2 x).mp he.symm).1
    · intro hr
      refine ⟨curve P.fS P.bcS (P.qS a.1,P.aS),(hcutS.1 a.1).le,?_⟩
      exact ((hcapS a.1 a.2 _).mpr ⟨hr,rfl⟩).symm
  have hAU (a : P.A) : P.jA (ULift.up a) ∈ U ↔ -1 < a.2.val := by
    change (P.F a ∉ P.iS '' P.RS) ↔ -1 < a.2.val
    rw [hAnnS]
    constructor
    · intro hn
      by_contra hh
      exact hn (le_antisymm (le_of_not_gt hh) a.2.property.1)
    · intro ht he
      rw [he] at ht
      exact (lt_irrefl _ ht)
  have hAV (a : P.A) : P.jA (ULift.up a) ∈ V ↔ a.2.val < 1 := by
    change (P.F a ∉ P.iF '' P.RF) ↔ a.2.val < 1
    rw [hAnnF]
    constructor
    · intro hn
      by_contra hh
      exact hn (le_antisymm a.2.property.2 (le_of_not_gt hh))
    · intro ht he
      rw [he] at ht
      exact (lt_irrefl _ ht)
  let XU := ↥U
  let XV := ↥V
  let CapF := ULift.{u} ↥P.RF
  let CapS := ↥P.RS
  let incF : C(CapF,XU) := ⟨fun p => ⟨P.jF p,hjFU p⟩,
    hJFEmb.continuous.subtype_mk hjFU⟩
  let incS : C(CapS,XV) := ⟨fun p => ⟨P.jS p,hjSV p⟩,
    hJSEmb.continuous.subtype_mk hjSV⟩
  have hincF : _root_.Topology.IsEmbedding incF :=
    _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hJFEmb
  have hincS : _root_.Topology.IsEmbedding incS :=
    _root_.Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hJSEmb
  let eU : C(XU,KnotHolonomy.Unknotting.SphereChart.E4) :=
    ⟨fun x => P.iSigma x.val,hSigmaEmb.continuous.comp continuous_subtype_val⟩
  let eV : C(XV,KnotHolonomy.Unknotting.SphereChart.E4) :=
    ⟨fun x => P.iSigma x.val,hSigmaEmb.continuous.comp continuous_subtype_val⟩
  have heU : Injective eU := fun x y h => Subtype.ext (hSigmaEmb.injective h)
  have heV : Injective eV := fun x y h => Subtype.ext (hSigmaEmb.injective h)
  let annF : Set XU := eU ⁻¹' range P.F
  let annS : Set XV := eV ⁻¹' range P.F
  have hcapFclosed : IsClosed (range incF) := (isCompact_range incF.continuous).isClosed
  have hcapSclosed : IsClosed (range incS) := (isCompact_range incS.continuous).isClosed
  have hannF : IsClosed annF := hAnn.preimage eU.continuous
  have hannS : IsClosed annS := hAnn.preimage eV.continuous
  have hcoverF : range incF ∪ annF = univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      rcases x.val.down.property with (hf | ha) | hs
      · obtain ⟨p,hp,he⟩ := hf
        exact Or.inl ⟨ULift.up ⟨p,hp⟩,heU he⟩
      · exact Or.inr ha
      · exact False.elim (x.property hs)
  have hcoverS : range incS ∪ annS = univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      rcases x.val.down.property with (hf | ha) | hs
      · exact False.elim (x.property hf)
      · exact Or.inr ha
      · obtain ⟨p,hp,he⟩ := hs
        exact Or.inl ⟨⟨p,hp⟩,heV he⟩
  let invA : C(↥(range P.F),P.A) :=
    ⟨hFEmb.toHomeomorph.symm,hFEmb.toHomeomorph.symm.continuous⟩
  let parF : C(↥annF,P.A) := invA.comp
    ⟨fun x => ⟨eU x.val,x.property⟩,
      (eU.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.property)⟩
  let parS : C(↥annS,P.A) := invA.comp
    ⟨fun x => ⟨eV x.val,x.property⟩,
      (eV.continuous.comp continuous_subtype_val).subtype_mk (fun x => x.property)⟩
  have hparF (x : ↥annF) : P.F (parF x) = eU x.val :=
    congrArg Subtype.val (hFEmb.toHomeomorph.apply_symm_apply ⟨eU x.val,x.property⟩)
  have hparS (x : ↥annS) : P.F (parS x) = eV x.val :=
    congrArg Subtype.val (hFEmb.toHomeomorph.apply_symm_apply ⟨eV x.val,x.property⟩)
  have hparF_gt (x : ↥annF) : -1 < (parF x).2.val := by
    apply (hAU (parF x)).mp
    have he : P.jA (ULift.up (parF x)) = x.val.val := hSigmaEmb.injective (hparF x)
    rw [he]
    exact x.val.property
  have hparS_lt (x : ↥annS) : (parS x).2.val < 1 := by
    apply (hAV (parS x)).mp
    have he : P.jA (ULift.up (parS x)) = x.val.val := hSigmaEmb.injective (hparS x)
    rw [he]
    exact x.val.property
  have hAnnCapF (x : ↥annF) (hx : x.val ∈ range incF) : (parF x).2.val = 1 := by
    obtain ⟨p,hp⟩ := hx
    have he : eU x.val = P.iF p.down.val := (congrArg eU hp).symm
    exact ((hcapF (parF x).1 (parF x).2 p.down.val).mp ((hparF x).trans he)).1
  have hAnnCapS (x : ↥annS) (hx : x.val ∈ range incS) : (parS x).2.val = -1 := by
    obtain ⟨p,hp⟩ := hx
    have he : eV x.val = P.iS p.val := (congrArg eV hp).symm
    exact ((hcapS (parS x).1 (parS x).2 p.val).mp ((hparS x).trans he)).1
  have hEndCapF (a : P.A) (x : XU) (hx : eU x = P.F a) (ha : a.2.val = 1) :
      x ∈ range incF := by
    let p : CapF := ULift.up ⟨curve P.fF P.bcF (P.qF a.1,P.aF),(hcutF.1 a.1).le⟩
    refine ⟨p,heU ?_⟩
    exact ((hcapF a.1 a.2 _).mpr ⟨ha,rfl⟩).symm.trans hx.symm
  have hEndCapS (a : P.A) (x : XV) (hx : eV x = P.F a) (ha : a.2.val = -1) :
      x ∈ range incS := by
    let p : CapS := ⟨curve P.fS P.bcS (P.qS a.1,P.aS),(hcutS.1 a.1).le⟩
    refine ⟨p,heV ?_⟩
    exact ((hcapS a.1 a.2 _).mpr ⟨ha,rfl⟩).symm.trans hx.symm
  let plus : ↥(Icc (-1 : ℝ) 1) := ⟨1,by norm_num,le_rfl⟩
  let minus : ↥(Icc (-1 : ℝ) 1) := ⟨-1,le_rfl,by norm_num⟩
  let paramF : C(unitInterval × ↥annF,P.A) := (annulusSlide plus).comp
    ⟨fun p => (p.1,parF p.2),continuous_fst.prodMk (parF.continuous.comp continuous_snd)⟩
  let paramS : C(unitInterval × ↥annS,P.A) := (annulusSlide minus).comp
    ⟨fun p => (p.1,parS p.2),continuous_fst.prodMk (parS.continuous.comp continuous_snd)⟩
  have hparamF (p : unitInterval × ↥annF) : -1 < (paramF p).2.val := by
    have hm := mul_nonneg p.1.property.1 (sub_nonneg.mpr (parF p.2).2.property.2)
    have hb := hparF_gt p.2
    change -1 < (1 - (p.1 : ℝ)) * (parF p.2).2.val + (p.1 : ℝ) * 1
    nlinarith
  have hparamS (p : unitInterval × ↥annS) : (paramS p).2.val < 1 := by
    have hm := mul_nonneg p.1.property.1 (by linarith [(parS p.2).2.property.1] :
      0 ≤ (parS p.2).2.val + 1)
    have hb := hparS_lt p.2
    change (1 - (p.1 : ℝ)) * (parS p.2).2.val + (p.1 : ℝ) * (-1) < 1
    nlinarith
  let annHomF : C(unitInterval × ↥annF,XU) :=
    ⟨fun p => ⟨P.jA (ULift.up (paramF p)),(hAU (paramF p)).mpr (hparamF p)⟩,
      (hJAEmb.continuous.comp (continuous_uliftUp.comp paramF.continuous)).subtype_mk
        (fun p => (hAU (paramF p)).mpr (hparamF p))⟩
  let annHomS : C(unitInterval × ↥annS,XV) :=
    ⟨fun p => ⟨P.jA (ULift.up (paramS p)),(hAV (paramS p)).mpr (hparamS p)⟩,
      (hJAEmb.continuous.comp (continuous_uliftUp.comp paramS.continuous)).subtype_mk
        (fun p => (hAV (paramS p)).mpr (hparamS p))⟩
  have hAnnZeroF (x : ↥annF) : annHomF (0,x) = x.val := by
    apply heU
    change P.F (annulusSlide plus (0,parF x)) = eU x.val
    rw [annulusSlide_zero]
    exact hparF x
  have hAnnZeroS (x : ↥annS) : annHomS (0,x) = x.val := by
    apply heV
    change P.F (annulusSlide minus (0,parS x)) = eV x.val
    rw [annulusSlide_zero]
    exact hparS x
  have hAnnFixF (t : unitInterval) (x : ↥annF) (hx : x.val ∈ range incF) :
      annHomF (t,x) = x.val := by
    apply heU
    change P.F (annulusSlide plus (t,parF x)) = eU x.val
    rw [annulusSlide_fixed plus t (parF x) (Subtype.ext (hAnnCapF x hx))]
    exact hparF x
  have hAnnFixS (t : unitInterval) (x : ↥annS) (hx : x.val ∈ range incS) :
      annHomS (t,x) = x.val := by
    apply heV
    change P.F (annulusSlide minus (t,parS x)) = eV x.val
    rw [annulusSlide_fixed minus t (parS x) (Subtype.ext (hAnnCapS x hx))]
    exact hparS x
  have hAnnOneF (x : ↥annF) : annHomF (1,x) ∈ range incF := by
    apply hEndCapF (paramF (1,x)) (annHomF (1,x)) rfl
    change (1 - (1 : ℝ)) * (parF x).2.val + (1 : ℝ) * 1 = 1
    norm_num
  have hAnnOneS (x : ↥annS) : annHomS (1,x) ∈ range incS := by
    apply hEndCapS (paramS (1,x)) (annHomS (1,x)) rfl
    change (1 - (1 : ℝ)) * (parS x).2.val + (1 : ℝ) * (-1) = -1
    norm_num
  obtain ⟨retF,hLeftF,hRightF⟩ := retract_from_closed_annulus CapF XU incF hincF
    annF hcapFclosed hannF hcoverF annHomF hAnnZeroF hAnnFixF hAnnOneF
  obtain ⟨retS,hLeftS,hRightS⟩ := retract_from_closed_annulus CapS XV incS hincS
    annS hcapSclosed hannS hcoverS annHomS hAnnZeroS hAnnFixS hAnnOneS
  let Mid := Circle × ↥(Ioo (-1 : ℝ) 1)
  let toA : Mid → P.A := fun p => (p.1,⟨p.2.val,p.2.property.1.le,p.2.property.2.le⟩)
  have hToA : Continuous toA := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk (fun p => (toA p).2.property))
  have hMidMem (p : Mid) : P.jA (ULift.up (toA p)) ∈ U ∩ V :=
    ⟨(hAU (toA p)).mpr p.2.property.1,(hAV (toA p)).mpr p.2.property.2⟩
  let mid : C(Mid,↥(U ∩ V)) := ⟨fun p => ⟨P.jA (ULift.up (toA p)),hMidMem p⟩,
    (hJAEmb.continuous.comp (continuous_uliftUp.comp hToA)).subtype_mk hMidMem⟩
  have hMidSurj : Surjective mid := by
    intro x
    rcases x.val.down.property with (hf | ha) | hs
    · exact False.elim (x.property.2 hf)
    · obtain ⟨a,ha⟩ := ha
      have he : P.jA (ULift.up a) = x.val := hSigmaEmb.injective ha
      have hlow : -1 < a.2.val := (hAU a).mp (he.symm ▸ x.property.1)
      have hhigh : a.2.val < 1 := (hAV a).mp (he.symm ▸ x.property.2)
      let z : Mid := (a.1,⟨a.2.val,hlow,hhigh⟩)
      refine ⟨z,?_⟩
      apply Subtype.ext
      change P.jA (ULift.up (toA z)) = x.val
      have hto : toA z = a := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          rfl
      rw [hto]
      exact he
    · exact False.elim (x.property.1 hs)
  have hIoo : IsPathConnected (Ioo (-1 : ℝ) 1) :=
    (convex_Ioo (𝕜 := ℝ) _ _).isPathConnected ⟨0,by norm_num⟩
  letI : PathConnectedSpace ↥(Ioo (-1 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp hIoo
  letI : PathConnectedSpace Mid := inferInstance
  let base : Mid := ((1 : Circle),⟨0,by norm_num⟩)
  have hPaths : ∃ x0 : ↥(U ∩ V), ∀ x : ↥(U ∩ V), Nonempty (Path x0 x) := by
    refine ⟨mid base,?_⟩
    intro x
    obtain ⟨a,rfl⟩ := hMidSurj x
    exact ⟨(PathConnectedSpace.somePath base a).map mid.continuous⟩
  let uIncl : C(XU,P.Sigma) := ⟨Subtype.val,continuous_subtype_val⟩
  let jFcont : C(CapF,P.Sigma) := uIncl.comp incF
  refine ⟨hU,hV,hCover,incF,retF,(fun _ => rfl),hLeftF,hRightF,
    incS,retS,(fun _ => rfl),hLeftS,hRightS,hPaths,jFcont,(fun _ => rfl),?_⟩
  intro gr0
  have hVzero : Subsingleton (H1Q XV) := by
    refine ⟨fun x y => ?_⟩
    have hz (a : H1Q XV) : a = 0 := by
      have hh := h1_right_homotopy_apply incS retS hRightS a
      have hr : (H1Functor.map (TopCat.ofHom retS)).hom a = 0 :=
        (hRSzero gr0).elim _ _
      rw [hr,map_zero] at hh
      exact hh.symm
    exact (hz x).trans (hz y).symm
  have hIncFsurj : Surjective (H1Functor.map (TopCat.ofHom incF)).hom := by
    intro x
    exact ⟨(H1Functor.map (TopCat.ofHom retF)).hom x,
      h1_right_homotopy_apply incF retF hRightF x⟩
  obtain ⟨x0,hpath⟩ := hPaths
  have hUsurj : Surjective (H1Functor.map (TopCat.ofHom uIncl)).hom := by
    simpa only [subtypeInclusion,uIncl] using
      actual_h1_open_cover_inclusion_surjective (TopCat.of P.Sigma) U V
        hU hV hCover x0 hpath hVzero
  have hcomp : H1Functor.map (TopCat.ofHom jFcont) =
      H1Functor.map (TopCat.ofHom incF) ≫ H1Functor.map (TopCat.ofHom uIncl) := by
    rw [← H1Functor.map_comp]
    rfl
  rw [hcomp,ModuleCat.hom_comp]
  exact hUsurj.comp hIncFsurj

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeOpenCapRetractions
