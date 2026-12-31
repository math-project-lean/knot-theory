import KnotHolonomy.ProofExecution20261021.Task0304BallSafeH1Dimension
import KnotHolonomy.Geometry.SurfaceClassificationHomology
import Batteries.Tactic.OpenPrivate

/-! The literal overlap clock of ONE supplied original packet induces an
injective map on actual rational H1.  The inverse parameters come from the
actual embedding P.F.  Only the left inverse homotopy on the actual overlap
is needed; no Mayer--Vietoris, H2, filling, or cap-trace provider is assumed. -/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeOverlapClockH1
open Set Function CategoryTheory _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceRelativeMorse SurfaceOuterCollar SurfaceBoundaryAtlas SurfaceGenusUniverse
open SurfaceClassificationHomology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.SphereChart
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology

open private annulusSlide annulusSlide_zero from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeOpenCapRetractions
open private actual_clock_cut_coordinates from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafePacketInteriorCover
open private actual_supplied_profile_annulus_F_cap_intersection
  actual_supplied_profile_annulus_S_cap_intersection from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket

/-- Extract only the actual embeddings and the two literal endpoint laws. -/
private theorem packet_overlap_geometry
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    _root_.Topology.IsEmbedding P.F ∧
    _root_.Topology.IsEmbedding P.iSigma ∧
    _root_.Topology.IsEmbedding P.jA ∧
    (∀ a : P.A,
      P.iSigma (P.jA (ULift.up a)) ∉ P.iS '' P.RS ↔ -1 < a.2.val) ∧
    (∀ a : P.A,
      P.iSigma (P.jA (ULift.up a)) ∉ P.iF '' P.RF ↔ a.2.val < 1) := by
  classical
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
  refine ⟨hFembed,hiSigma,hjA,?_,?_⟩
  · intro a
    change (P.F a ∉ P.iS '' P.RS) ↔ -1 < a.2.val
    rw [hAnnS]
    constructor
    · intro hn
      by_contra hh
      exact hn (le_antisymm (le_of_not_gt hh) a.2.property.1)
    · intro ht he
      rw [he] at ht
      exact (lt_irrefl _ ht)
  · intro a
    change (P.F a ∉ P.iF '' P.RF) ↔ a.2.val < 1
    rw [hAnnF]
    constructor
    · intro hn
      by_contra hh
      exact hn (le_antisymm a.2.property.2 (le_of_not_gt hh))
    · intro ht he
      rw [he] at ht
      exact (lt_irrefl _ ht)

/-- Every point of the literal overlap belongs to the actual annulus image. -/
private theorem packet_overlap_range
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (x : ↥({x : P.Sigma | P.iSigma x ∉ P.iS '' P.RS} ∩
      {x : P.Sigma | P.iSigma x ∉ P.iF '' P.RF})) :
    P.iSigma x.val ∈ range P.F := by
  rcases x.val.down.property with (hf | ha) | hs
  · exact False.elim (x.property.2 hf)
  · exact ha
  · exact False.elim (x.property.1 hs)

/-- The actual overlap clock, followed by the existing actual universe and
Circle coordinates, is injective.  The original broad witness and packet are
unchanged; the two frame parameters are retained from the original contract. -/
theorem ball_safe_packet_overlap_clock_h1 :
  ∀ (e : (Plane × Plane) ≃L[ℝ] E4) (c : Plane ≃L[ℝ] ℂ)
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w),
    let U : Set P.Sigma := {x | P.iSigma x ∉ P.iS '' P.RS}
    let V : Set P.Sigma := {x | P.iSigma x ∉ P.iF '' P.RF}
    let XI := ↥(U ∩ V)
    let hFEmb := (packet_overlap_geometry m hm h2 w P).1
    let intoRange : C(XI,↥(range P.F)) :=
      ⟨fun x => ⟨P.iSigma x.val,packet_overlap_range m hm h2 w P x⟩,
        (((packet_overlap_geometry m hm h2 w P).2.1.continuous).comp
          continuous_subtype_val).subtype_mk (packet_overlap_range m hm h2 w P)⟩
    let invA : C(↥(range P.F),P.A) :=
      ⟨hFEmb.toHomeomorph.symm,hFEmb.toHomeomorph.symm.continuous⟩
    let par : C(XI,P.A) := invA.comp intoRange
    let clock : C(XI,ULift.{u} Circle) :=
      ⟨fun x => ULift.up (par x).1,
        continuous_uliftUp.comp (continuous_fst.comp par.continuous)⟩
    Function.Injective
      (circleH1Coordinates.toLinearMap.comp
        ((h1ULiftLinearEquiv.{u} Circle).toLinearMap.comp
          (H1Functor.map (TopCat.ofHom clock)).hom)) := by
  classical
  intro e c m hm h2 w P U V XI hFEmb intoRange invA par clock
  have hSigmaEmb : _root_.Topology.IsEmbedding P.iSigma :=
    (packet_overlap_geometry m hm h2 w P).2.1
  have hJAEmb : _root_.Topology.IsEmbedding P.jA :=
    (packet_overlap_geometry m hm h2 w P).2.2.1
  have hAU (a : P.A) : P.jA (ULift.up a) ∈ U ↔ -1 < a.2.val :=
    (packet_overlap_geometry m hm h2 w P).2.2.2.1 a
  have hAV (a : P.A) : P.jA (ULift.up a) ∈ V ↔ a.2.val < 1 :=
    (packet_overlap_geometry m hm h2 w P).2.2.2.2 a
  have hpar (x : XI) : P.F (par x) = P.iSigma x.val :=
    congrArg Subtype.val (hFEmb.toHomeomorph.apply_symm_apply (intoRange x))
  have hpar_mem (x : XI) :
      -1 < (par x).2.val ∧ (par x).2.val < 1 := by
    have he : P.jA (ULift.up (par x)) = x.val := hSigmaEmb.injective (hpar x)
    constructor
    · exact (hAU (par x)).mp (he.symm ▸ x.property.1)
    · exact (hAV (par x)).mp (he.symm ▸ x.property.2)
  let mid : ↥(Icc (-1 : ℝ) 1) := ⟨0,by norm_num⟩
  let center : C(ULift.{u} Circle,P.A) :=
    ⟨fun z => (z.down,mid),continuous_uliftDown.prodMk continuous_const⟩
  have hcenter (z : ULift.{u} Circle) : P.jA (ULift.up (center z)) ∈ U ∩ V :=
    ⟨(hAU (center z)).mpr (by change (-1 : ℝ) < 0; norm_num),
      (hAV (center z)).mpr (by change (0 : ℝ) < 1; norm_num)⟩
  let spine : C(ULift.{u} Circle,XI) :=
    ⟨fun z => ⟨P.jA (ULift.up (center z)),hcenter z⟩,
      (hJAEmb.continuous.comp (continuous_uliftUp.comp center.continuous)).subtype_mk
        hcenter⟩
  let param : C(unitInterval × XI,P.A) := (annulusSlide mid).comp
    ⟨fun p => (p.1,par p.2),continuous_fst.prodMk (par.continuous.comp continuous_snd)⟩
  have hparam (p : unitInterval × XI) :
      -1 < (param p).2.val ∧ (param p).2.val < 1 := by
    have ht := p.1.property
    have hr := hpar_mem p.2
    have hlow : 0 < (1 - (p.1 : ℝ)) * ((par p.2).2.val + 1) + (p.1 : ℝ) := by
      by_cases he : (p.1 : ℝ) = 1
      · rw [he]
        norm_num
      · have hpos : 0 < 1 - (p.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne ht.2 he)
        exact add_pos_of_pos_of_nonneg (mul_pos hpos (by linarith [hr.1])) ht.1
    have hhigh : 0 < (1 - (p.1 : ℝ)) * (1 - (par p.2).2.val) + (p.1 : ℝ) := by
      by_cases he : (p.1 : ℝ) = 1
      · rw [he]
        norm_num
      · have hpos : 0 < 1 - (p.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne ht.2 he)
        exact add_pos_of_pos_of_nonneg (mul_pos hpos (by linarith [hr.2])) ht.1
    change -1 < (1 - (p.1 : ℝ)) * (par p.2).2.val + (p.1 : ℝ) * 0 ∧
      (1 - (p.1 : ℝ)) * (par p.2).2.val + (p.1 : ℝ) * 0 < 1
    constructor <;> nlinarith only [hlow,hhigh]
  let slide : C(unitInterval × XI,XI) :=
    ⟨fun p => ⟨P.jA (ULift.up (param p)),
        (hAU (param p)).mpr (hparam p).1,(hAV (param p)).mpr (hparam p).2⟩,
      (hJAEmb.continuous.comp (continuous_uliftUp.comp param.continuous)).subtype_mk
        (fun p => ⟨(hAU (param p)).mpr (hparam p).1,
          (hAV (param p)).mpr (hparam p).2⟩)⟩
  have hzero (x : XI) : slide (0,x) = x := by
    apply Subtype.ext
    apply hSigmaEmb.injective
    change P.F (annulusSlide mid (0,par x)) = P.iSigma x.val
    rw [annulusSlide_zero]
    exact hpar x
  have hone (x : XI) : slide (1,x) = spine (clock x) := by
    apply Subtype.ext
    have hp : param (1,x) = center (clock x) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp [param,annulusSlide,center,mid]
    change P.jA (ULift.up (param (1,x))) = P.jA (ULift.up (center (clock x)))
    rw [hp]
  let H : (ContinuousMap.id XI).Homotopy (spine.comp clock) :=
    { toContinuousMap := slide, map_zero_left := hzero, map_one_left := hone }
  have hleft (z : H1Q XI) :
      (H1Functor.map (TopCat.ofHom spine)).hom
        ((H1Functor.map (TopCat.ofHom clock)).hom z) = z := by
    have hz := congrArg (fun f => f.hom z) (H1_map_eq_of_homotopy H)
    rw [actualH1Map_id,actualH1Map_comp] at hz
    exact hz.symm
  have hclock : Function.Injective (H1Functor.map (TopCat.ofHom clock)).hom := by
    intro a b hab
    calc
      a = (H1Functor.map (TopCat.ofHom spine)).hom
          ((H1Functor.map (TopCat.ofHom clock)).hom a) := (hleft a).symm
      _ = (H1Functor.map (TopCat.ofHom spine)).hom
          ((H1Functor.map (TopCat.ofHom clock)).hom b) := congrArg _ hab
      _ = b := hleft b
  exact circleH1Coordinates.injective.comp
    ((h1ULiftLinearEquiv.{u} Circle).injective.comp hclock)

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeOverlapClockH1
