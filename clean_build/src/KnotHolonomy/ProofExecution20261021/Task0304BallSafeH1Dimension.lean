import KnotHolonomy.ProofExecution20261021.Task0304ActualOpenCoverH1LeftInverse
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeOpenCapRetractions
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeRetainedBoundaryFill
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeCapNullhomotopy
import KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
import KnotHolonomy.Family.DoubleTwistSeifertPositiveSurfaceSpine
import Batteries.Tactic.OpenPrivate

/-! Actual H1 of the ONE supplied rounded surface.  The actual overlap inclusion
is homotopic, inside the actual open F cap, to the literal retained boundary
clock.  Its H1 zero and based van Kampen give injectivity; the existing same-P
surjection then gives the actual H1 equivalence and dimension two. -/
noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeH1Dimension
open Set Function CategoryTheory _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceRelativeMorse SurfaceOuterCollar SurfaceBoundaryAtlas SurfaceGenusUniverse
open KnotHolonomy.Topology SingularLoopClass SingularLoopNaturality
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket Task0304BallSafePacketTopology
open Task0304BallSafeOpenCapRetractions Task0304BallSafeCapNullhomotopy
open Task0304ActualRetainedBoundaryCycle Task0304ActualBasedLoopPositiveMultiple
open Task0304ActualOpenCoverH1LeftInverse Task0304RetainedIntegralH1

open private rationalULift_loop from
  KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
open private annulusSlide annulusSlide_zero from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeOpenCapRetractions
open private packet_actual_endpoints from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeRetainedBoundaryFill
open private actual_supplied_profile_annulus_S_cap_intersection from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeOriginalSurfacePacket
open private h1_right_homotopy_apply from
  KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaH1CapSurjection

private theorem h1_comp {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) :
    (H1Functor.map (TopCat.ofHom (g.comp f))).hom =
      (H1Functor.map (TopCat.ofHom g)).hom.comp
        (H1Functor.map (TopCat.ofHom f)).hom := by
  change (H1Functor.map ((TopCat.ofHom f) ≫ (TopCat.ofHom g))).hom = _
  rw [H1Functor.map_comp]
  rfl

private theorem pathConnected_of_right_homotopy
    {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [PathConnectedSpace A] (inc : C(A,X)) (ret : C(X,A))
    (h : (inc.comp ret).Homotopic (ContinuousMap.id X)) : PathConnectedSpace X := by
  classical
  obtain ⟨H⟩ := h
  refine ⟨⟨inc (Classical.choice inferInstance)⟩,?_⟩
  intro x y
  exact ⟨(H.evalAt x).symm.trans
    (((PathConnectedSpace.somePath (ret x) (ret y)).map inc.continuous).trans
      (H.evalAt y))⟩

private theorem pathConnected_cover
    {X : Type u} [TopologicalSpace X] (U V : Set X)
    [PathConnectedSpace ↥U] [PathConnectedSpace ↥V]
    (hcover : U ∪ V = univ) (x0 : ↥(U ∩ V)) : PathConnectedSpace X := by
  classical
  have hp : ∀ x : X, Nonempty (Path x0.val x) := by
    intro x
    have hx : x ∈ U ∪ V := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact ⟨(PathConnectedSpace.somePath
        (⟨x0.val,x0.property.1⟩ : ↥U) ⟨x,hx⟩).map continuous_subtype_val⟩
    · exact ⟨(PathConnectedSpace.somePath
        (⟨x0.val,x0.property.2⟩ : ↥V) ⟨x,hx⟩).map continuous_subtype_val⟩
  exact ⟨⟨x0.val⟩,fun x y => ⟨(hp x).some.symm.trans (hp y).some⟩⟩

private def actualULiftMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) : C(ULift.{u} X,ULift.{u} Y) :=
  ⟨fun z => ULift.up (f z.down),
    continuous_uliftUp.comp (f.continuous.comp continuous_uliftDown)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem actualULiftMap_h1_zero
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (x : X) (f : C(X,Y))
    (hf : (H1Functor.{0}.map (TopCat.ofHom f)).hom = 0) :
    (H1Functor.{u}.map (TopCat.ofHom (actualULiftMap.{u} f))).hom = 0 := by
  classical
  letI : PathConnectedSpace (ULift.{u} X) :=
    (show Surjective (ULift.up : X → ULift.{u} X) from
      fun z => ⟨z.down,rfl⟩).pathConnectedSpace continuous_uliftUp
  apply LinearMap.ext
  intro z
  change (H1Functor.map (TopCat.ofHom (actualULiftMap.{u} f))).hom z = 0
  obtain ⟨n,hn,gamma,hgamma⟩ :=
    actual_h1q_positive_multiple_based_loop (ULift.up x : ULift.{u} X) z
  have hloopzero : loopClass (gamma.map (actualULiftMap.{u} f).continuous) = 0 := by
    apply (h1ULiftLinearEquiv Y).injective
    rw [map_zero, rationalULift_loop Y (f x)
      (gamma.map (actualULiftMap.{u} f).continuous)]
    have hpath :
        (gamma.map (actualULiftMap.{u} f).continuous).map continuous_uliftDown =
          (gamma.map continuous_uliftDown).map f.continuous := by
      ext t
      rfl
    rw [hpath, ← loopClass_map f (gamma.map continuous_uliftDown),hf]
    rfl
  have hnQ : (n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hn)
  have hz : (n : ℚ) •
      ((H1Functor.map (TopCat.ofHom (actualULiftMap.{u} f))).hom z) = 0 := by
    rw [← map_smul, ← hgamma, loopClass_map]
    exact hloopzero
  exact (smul_eq_zero.mp hz).resolve_left hnQ


private theorem actual_overlap_h1_zero
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (haF : 0 < P.aF) (haFeps : P.aF < P.epsF)
    (haS : 0 < P.aS) (haSeps : P.aS < P.epsS)
    (incF : C(ULift.{u} ↥P.RF,
      ↥{x : P.Sigma | P.iSigma x ∉ P.iS '' P.RS}))
    (hincF : ∀ p, (incF p).val = P.jF p) :
    let U : Set P.Sigma := {x | P.iSigma x ∉ P.iS '' P.RS}
    let V : Set P.Sigma := {x | P.iSigma x ∉ P.iF '' P.RF}
    (H1Functor.map (TopCat.ofHom (BasedVanKampen.leftMap U V))).hom = 0 := by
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
  have hJAEmb : _root_.Topology.IsEmbedding P.jA := hjA
  have hSigmaEmb : _root_.Topology.IsEmbedding P.iSigma := hiSigma
  have hVgU : P.Vg ⊆ P.U := fun p hp => hTU (hAT (hVA (hVgV hp)))
  have hgraph : ∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)),
      (z,(0,(P.cF r.val,P.cS r.val))) ∈ P.Vg := by
    intro z r
    exact (hGraph z r.val 0 (by rw [abs_zero]; exact hTau.le)).1
  have hcapS := actual_supplied_profile_annulus_S_cap_intersection
    w.surface P.e P.iS P.qS (fun _ => rfl) P.epsF P.zeroF rfl
    P.delta hDelta hDeltaS P.cF P.cS P.J P.F P.U P.Vg
    hJinj hTU hVgU hgraph hCaptureS hJS
    (fun r => by rw [hcFval]; exact hcFirstIff r) (fun _ _ => rfl)
  let betaF : C(Circle,↥P.RF) := retainedCutClock P.SF P.aF haF haFeps
  let econt : C(Circle,Circle) := ⟨P.e,P.e.contMDiff.continuous⟩
  let betaS : C(Circle,↥P.RS) :=
    (retainedCutClock w.surface P.aS haS haSeps).comp econt
  have hFval (z : Circle) : (betaF z).val =
      curve P.fF P.bcF (P.qF z,P.aF) :=
    retainedCutClock_apply_val P.SF P.aF haF haFeps z
  have hSval (z : Circle) : (betaS z).val =
      curve P.fS P.bcS (P.qS z,P.aS) :=
    retainedCutClock_apply_val w.surface P.aS haS haSeps (P.e z)
  obtain ⟨hFend,hSend⟩ := packet_actual_endpoints m hm h2 w P
  have hAnnS (a : P.A) : P.F a ∈ P.iS '' P.RS ↔ a.2.val = -1 := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ((hcapS a.1 a.2 x).mp he.symm).1
    · intro ha
      have he : a = (a.1,⟨-1,le_rfl,by norm_num⟩) :=
        Prod.ext rfl (Subtype.ext ha)
      refine ⟨(betaS a.1).val,(betaS a.1).property,?_⟩
      rw [he,hSval]
      exact (hSend a.1).symm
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
  let XI := ↥(U ∩ V)
  have hRange (x : XI) : P.iSigma x.val ∈ range P.F := by
    rcases x.val.down.property with (hf | ha) | hs
    · exact False.elim (x.property.2 hf)
    · exact ha
    · exact False.elim (x.property.1 hs)
  let intoRange : C(XI,↥(range P.F)) :=
    ⟨fun x => ⟨P.iSigma x.val,hRange x⟩,
      (hSigmaEmb.continuous.comp continuous_subtype_val).subtype_mk hRange⟩
  let invA : C(↥(range P.F),P.A) :=
    ⟨hFEmb.toHomeomorph.symm,hFEmb.toHomeomorph.symm.continuous⟩
  let par : C(XI,P.A) := invA.comp intoRange
  have hpar (x : XI) : P.F (par x) = P.iSigma x.val :=
    congrArg Subtype.val (hFEmb.toHomeomorph.apply_symm_apply (intoRange x))
  have hpar_gt (x : XI) : -1 < (par x).2.val := by
    apply (hAU (par x)).mp
    have he : P.jA (ULift.up (par x)) = x.val := hSigmaEmb.injective (hpar x)
    rw [he]
    exact x.property.1
  let plus : ↥(Icc (-1 : ℝ) 1) := ⟨1,by norm_num,le_rfl⟩
  let param : C(unitInterval × XI,P.A) := (annulusSlide plus).comp
    ⟨fun p => (p.1,par p.2),continuous_fst.prodMk (par.continuous.comp continuous_snd)⟩
  have hparam (p : unitInterval × XI) : -1 < (param p).2.val := by
    have hm := mul_nonneg p.1.property.1 (sub_nonneg.mpr (par p.2).2.property.2)
    have hb := hpar_gt p.2
    change -1 < (1 - (p.1 : ℝ)) * (par p.2).2.val + (p.1 : ℝ) * 1
    nlinarith
  let slide : C(unitInterval × XI,↥U) :=
    ⟨fun p => ⟨P.jA (ULift.up (param p)),(hAU (param p)).mpr (hparam p)⟩,
      (hJAEmb.continuous.comp (continuous_uliftUp.comp param.continuous)).subtype_mk
        (fun p => (hAU (param p)).mpr (hparam p))⟩
  let circle : C(XI,ULift.{u} Circle) :=
    ⟨fun x => ULift.up (par x).1,
      continuous_uliftUp.comp (continuous_fst.comp par.continuous)⟩
  let finish : C(XI,↥U) := incF.comp ((actualULiftMap.{u} betaF).comp circle)
  have hzero (x : XI) : slide (0,x) = BasedVanKampen.leftMap U V x := by
    apply Subtype.ext
    apply hSigmaEmb.injective
    change P.F (annulusSlide plus (0,par x)) = P.iSigma x.val
    rw [annulusSlide_zero]
    exact hpar x
  have hone (x : XI) : slide (1,x) = finish x := by
    apply Subtype.ext
    apply hSigmaEmb.injective
    change P.F (param (1,x)) =
      P.iSigma (incF (ULift.up (betaF (par x).1))).val
    rw [hincF]
    change P.F (param (1,x)) = P.iF (betaF (par x).1).val
    have hp : param (1,x) = ((par x).1,plus) := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp [param,annulusSlide,plus]
    rw [hp,hFval]
    exact hFend (par x).1
  let H : (BasedVanKampen.leftMap U V).Homotopy finish :=
    { toContinuousMap := slide, map_zero_left := hzero, map_one_left := hone }
  have hFzero : (H1Functor.{0}.map (TopCat.ofHom betaF)).hom = 0 :=
    physical_retained_cutclock_h1_zero m hm P.aF haF haFeps
  have hLiftzero :
      (H1Functor.map (TopCat.ofHom (actualULiftMap.{u} betaF))).hom = 0 :=
    actualULiftMap_h1_zero (1 : Circle) betaF hFzero
  have hfinish : (H1Functor.map (TopCat.ofHom finish)).hom = 0 := by
    change (H1Functor.map (TopCat.ofHom
      (incF.comp ((actualULiftMap.{u} betaF).comp circle)))).hom = 0
    rw [h1_comp,h1_comp,hLiftzero]
    simp
  exact (congrArg (fun f => f.hom) (H1_map_eq_of_homotopic ⟨H⟩)).trans hfinish

/-- In the original genus-zero branch, the actual retained inclusion is an H1
isomorphism onto the SAME supplied rounded carrier, whose actual H1 has dimension two. -/
theorem ball_safe_packet_h1_dimension_two
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0) :
    PathConnectedSpace P.Sigma ∧
    ∃ jFcont : C(ULift.{u} ↥P.RF,P.Sigma),
      (∀ p, jFcont p = P.jF p) ∧
      Function.Bijective (H1Functor.map (TopCat.ofHom jFcont)).hom ∧
      FiniteDimensional ℚ (H1Q P.Sigma) ∧
      Module.finrank ℚ (H1Q P.Sigma) = 2 := by
  classical
  let U : Set P.Sigma := {x | P.iSigma x ∉ P.iS '' P.RS}
  let V : Set P.Sigma := {x | P.iSigma x ∉ P.iF '' P.RF}
  obtain ⟨hU,hV,hcover,incF,retF,hincF,hleftF,hrightF,
    incS,retS,hincS,hleftS,hrightS,hPaths,jFcont,hjF,hjFsurj⟩ :=
    ball_safe_open_caps_retractions_and_h1_surjection m hm h2 w P
  obtain ⟨haF,haFeps,haS,haSeps,jF0,hjF0,EF,hEF,hTF,hRSzero⟩ :=
    ball_safe_packet_actual_retained_h1 m hm h2 w P
  obtain ⟨hSF,hRetained⟩ := original_retained_integral_h1_bundle.{u} P.SF
  letI : PathConnectedSpace P.SF.core.carrier := hSF
  obtain ⟨hRF,hLifted⟩ := hRetained P.aF haF haFeps
  letI : PathConnectedSpace ↥P.RF := hRF
  obtain ⟨hURF,hIntegral⟩ := hLifted
  letI : PathConnectedSpace (ULift.{u} ↥P.RF) := hURF
  letI : ContractibleSpace ↥P.RS :=
    (ball_safe_slice_cap_loops_nullhomotopic m hm h2 w P gr0).1
  letI : PathConnectedSpace ↥P.RS := inferInstance
  letI : PathConnectedSpace ↥U := pathConnected_of_right_homotopy incF retF hrightF
  letI : PathConnectedSpace ↥V := pathConnected_of_right_homotopy incS retS hrightS
  obtain ⟨x0,hPaths⟩ := hPaths
  letI : PathConnectedSpace ↥(U ∩ V) :=
    ⟨⟨x0⟩,fun x y => ⟨(hPaths x).some.symm.trans (hPaths y).some⟩⟩
  letI : PathConnectedSpace P.Sigma := pathConnected_cover U V hcover x0
  have hz : (H1Functor.map (TopCat.ofHom (BasedVanKampen.leftMap U V))).hom = 0 :=
    actual_overlap_h1_zero m hm h2 w P haF haFeps haS haSeps incF hincF
  obtain ⟨R,hR⟩ := actual_open_cover_h1_left_inverse P.Sigma U V hU hV hcover
    x0.val x0.property hz
  have hUinj : Injective
      (H1Functor.map (TopCat.ofHom (BasedVanKampen.ambientMap U))).hom := by
    intro x y hxy
    have hh := congrArg R hxy
    have hx := LinearMap.congr_fun hR x
    have hy := LinearMap.congr_fun hR y
    exact hx.symm.trans (hh.trans hy)
  have hLeftHom : (retF.comp incF).Homotopic (ContinuousMap.id (ULift.{u} ↥P.RF)) := by
    rw [hleftF]
  have hIncInj : Injective (H1Functor.map (TopCat.ofHom incF)).hom := by
    intro x y hxy
    have hh := congrArg (H1Functor.map (TopCat.ofHom retF)).hom hxy
    have hx := h1_right_homotopy_apply retF incF hLeftHom x
    have hy := h1_right_homotopy_apply retF incF hLeftHom y
    exact hx.symm.trans (hh.trans hy)
  have hjcomp : jFcont = (BasedVanKampen.ambientMap U).comp incF := by
    apply ContinuousMap.ext
    intro p
    exact (hjF p).trans (hincF p).symm
  have hJinj : Injective (H1Functor.map (TopCat.ofHom jFcont)).hom := by
    rw [hjcomp,h1_comp]
    exact hUinj.comp hIncInj
  have hJbij : Bijective (H1Functor.map (TopCat.ofHom jFcont)).hom :=
    ⟨hJinj,hjFsurj gr0⟩
  let E : H1Q P.SF.core.carrier ≃ₗ[ℚ] H1Q P.Sigma :=
    EF.symm.trans (LinearEquiv.ofBijective _ hJbij)
  let bF : Module.Basis (Fin 2) ℚ (H1Q P.SF.core.carrier) :=
    KnotHolonomy.Family.DoubleTwistSeifertPositiveSurfaceSpine.surfaceHomologyBasis m hm
  have hFinite : FiniteDimensional ℚ (H1Q P.Sigma) :=
    (bF.map E).finiteDimensional_of_finite
  have hDimF : Module.finrank ℚ (H1Q P.SF.core.carrier) = 2 :=
    KnotHolonomy.Family.DoubleTwistSeifertPositiveSurfaceSpine.surfaceH1_finrank m hm
  have hDim : Module.finrank ℚ (H1Q P.Sigma) = 2 :=
    E.finrank_eq.symm.trans hDimF
  exact ⟨inferInstance,jFcont,hjF,hJbij,hFinite,hDim⟩

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeH1Dimension
