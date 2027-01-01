import P030ExactSelectedHodgeLaws

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false

open Set Function Filter MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction
universe u v w

/-- A statement about the exact two whole functions, not about just their values at one point. -/
structure OpenTransportJets {E : Type v} {W : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U : Set E) (f g : E → W) : Prop where
  eqOn : Set.EqOn f g U
  germ : ∀ z ∈ U, f =ᶠ[𝓝 z] g
  within : ∀ z ∈ U, ∀ m : ℕ,
    iteratedFDerivWithin ℝ m f U z = iteratedFDerivWithin ℝ m g U z
  full : ∀ z ∈ U, ∀ m : ℕ, iteratedFDeriv ℝ m f z = iteratedFDeriv ℝ m g z

private theorem openTransportJets_of_eqOn {E : Type v} {W : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set E} {f g : E → W} (hU : IsOpen U) (hEq : Set.EqOn f g U) :
    OpenTransportJets U f g := by
  refine ⟨hEq, ?_, ?_, ?_⟩
  · intro z hz
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hEq hy
  · intro z hz m
    exact iteratedFDerivWithin_congr hEq hz m
  · intro z hz m
    calc
      iteratedFDeriv ℝ m f z = iteratedFDerivWithin ℝ m f U z :=
        (iteratedFDerivWithin_of_isOpen (f := f) m hU hz).symm
      _ = iteratedFDerivWithin ℝ m g U z := iteratedFDerivWithin_congr hEq hz m
      _ = iteratedFDeriv ℝ m g z := iteratedFDerivWithin_of_isOpen (f := g) m hU hz

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7

local notation "A" => Q.D7.native
local notation "C28" => (P).D28.native
local notation "T29" => (P).D29.tensor.alternating 2
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "HL" => originalSelectedHodgeLaws x d n S hS hAb pos anchor hn Q hReduction

/-- Genuine overlap H after actual original exterior transport, in the target fibre. -/
def originalHArrowAfter (a : (A).Arrow)
    (t : (A).Model → NativeAlternating (A).dimension 2 (F ((A).sourceChart a))) :
    (A).Model → NativeAlternating (A).dimension 2 (F ((A).targetChart a)) :=
  fun z => (H).star ((A).targetChart a) ((A).arrow a z) ((T29).toNativeLinearTransport.overlap a z (t z))

/-- The same overlap transport after the real source H, still in the target fibre. -/
def originalHArrowBefore (a : (A).Arrow)
    (t : (A).Model → NativeAlternating (A).dimension 2 (F ((A).sourceChart a))) :
    (A).Model → NativeAlternating (A).dimension 2 (F ((A).targetChart a)) :=
  fun z => (T29).toNativeLinearTransport.overlap a z ((H).star ((A).sourceChart a) z (t z))

theorem originalHArrowSeamJets (a : (A).Arrow)
    (t : (A).Model → NativeAlternating (A).dimension 2 (F ((A).sourceChart a))) :
    OpenTransportJets ((A).arrowDomain a)
      (originalHArrowAfter x d n S hS hAb pos anchor hn Q hReduction a t)
      (originalHArrowBefore x d n S hS hAb pos anchor hn Q hReduction a t) :=
  openTransportJets_of_eqOn ((A).arrowDomain_open a) (fun z hz => (HL).overlap a z hz (t z))

def originalHDeckAfter (i : (A).Chart) (g : ZMod ((A).order i))
    (t : (A).Model → NativeAlternating (A).dimension 2 (F i)) :
    (A).Model → NativeAlternating (A).dimension 2 (F i) :=
  fun z => (H).star i ((A).deck i g z) ((T29).toNativeLinearTransport.deck i g z (t z))

def originalHDeckBefore (i : (A).Chart) (g : ZMod ((A).order i))
    (t : (A).Model → NativeAlternating (A).dimension 2 (F i)) :
    (A).Model → NativeAlternating (A).dimension 2 (F i) :=
  fun z => (T29).toNativeLinearTransport.deck i g z ((H).star i z (t z))

theorem originalHDeckSeamJets (i : (A).Chart) (g : ZMod ((A).order i))
    (t : (A).Model → NativeAlternating (A).dimension 2 (F i)) :
    OpenTransportJets ((A).domain i)
      (originalHDeckAfter x d n S hS hAb pos anchor hn Q hReduction i g t)
      (originalHDeckBefore x d n S hS hAb pos anchor hn Q hReduction i g t) :=
  openTransportJets_of_eqOn ((A).domain_open i) (fun z hz => (HL).deck i g z hz (t z))

/-- Evaluating in a fixed SOURCE pair is evaluation on both moving TARGET tangent slots.
The derivative and colour transport are part of the whole compared functions. -/
theorem originalHArrowSeamSlotJets (a : (A).Arrow)
    (t : (A).Model → NativeAlternating (A).dimension 2 (F ((A).sourceChart a)))
    (w : Fin 2 → (A).Model) :
    OpenTransportJets ((A).arrowDomain a)
      (fun z => originalHArrowAfter x d n S hS hAb pos anchor hn Q hReduction a t z
        (fun j => (A).derivative a z (w j)))
      (fun z => (C28).transition a z ((H).star ((A).sourceChart a) z (t z) w)) := by
  apply openTransportJets_of_eqOn ((A).arrowDomain_open a)
  intro z hz
  let df := (A).derivative a z
  let T := (H).star ((A).sourceChart a) z (t z)
  have hcomm := (HL).overlap a z hz (t z)
  calc
    originalHArrowAfter x d n S hS hAb pos anchor hn Q hReduction a t z
          (fun j => df (w j)) =
      (T29).toNativeLinearTransport.overlap a z T (fun j => df (w j)) :=
        congrArg (fun U : NativeAlternating (A).dimension 2 (F ((A).targetChart a)) =>
          U (fun j => df (w j))) hcomm
    _ = (C28).transition a z (T (fun j => df.symm (df (w j)))) :=
      (T29).overlap_apply a z hz T (fun j => df (w j))
    _ = (C28).transition a z (T w) := by
      simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem originalHDeckSeamSlotJets (i : (A).Chart) (g : ZMod ((A).order i))
    (t : (A).Model → NativeAlternating (A).dimension 2 (F i))
    (w : Fin 2 → (A).Model) :
    OpenTransportJets ((A).domain i)
      (fun z => originalHDeckAfter x d n S hS hAb pos anchor hn Q hReduction i g t z
        (fun j => (A).deckDerivative i g z (w j)))
      (fun z => (C28).deck i g ((H).star i z (t z) w)) := by
  apply openTransportJets_of_eqOn ((A).domain_open i)
  intro z hz
  let df := (A).deckDerivative i g z
  let T := (H).star i z (t z)
  have hcomm := (HL).deck i g z hz (t z)
  calc
    originalHDeckAfter x d n S hS hAb pos anchor hn Q hReduction i g t z
          (fun j => df (w j)) =
      (T29).toNativeLinearTransport.deck i g z T (fun j => df (w j)) :=
        congrArg (fun U : NativeAlternating (A).dimension 2 (F i) =>
          U (fun j => df (w j))) hcomm
    _ = (C28).deck i g (T (fun j => df.symm (df (w j)))) :=
      (T29).deck_apply i g z hz T (fun j => df (w j))
    _ = (C28).deck i g (T w) := by simp only [ContinuousLinearEquiv.symm_apply_apply]

/-- For an actual smooth tensor test, both paired overlap sides are genuinely smooth.
The source-frame evaluation is the actual bounded linear evaluation. -/
theorem originalHArrowSeamSlotSmooth (a : (A).Arrow)
    (t : (A).Model → NativeAlternating (A).dimension 2 (F ((A).sourceChart a)))
    (ht : ContDiffOn ℝ ∞ t ((A).domain ((A).sourceChart a))) (w : Fin 2 → (A).Model) :
    ContDiffOn ℝ ∞ (fun z => originalHArrowAfter x d n S hS hAb pos anchor hn Q hReduction a t z
        (fun j => (A).derivative a z (w j))) ((A).arrowDomain a) ∧
      ContDiffOn ℝ ∞ (fun z => (C28).transition a z ((H).star ((A).sourceChart a) z (t z) w))
        ((A).arrowDomain a) := by
  let ev := Geometry.GG37.alternatingEvaluation A F ((A).sourceChart a) w
  have hStar : ContDiffOn ℝ ∞ (fun z => (H).star ((A).sourceChart a) z (t z)) ((A).arrowDomain a) :=
    (((H).smooth ((A).sourceChart a)).clm_apply ht).mono ((A).arrowDomain_subset a)
  have he : ContDiffOn ℝ ∞ (fun z => (H).star ((A).sourceChart a) z (t z) w) ((A).arrowDomain a) :=
    ev.contDiff.comp_contDiffOn hStar
  have hR : ContDiffOn ℝ ∞ (fun z => (C28).transition a z ((H).star ((A).sourceChart a) z (t z) w))
        ((A).arrowDomain a) :=
    ((C28).transition_smooth a).clm_apply he
  refine ⟨hR.congr ?_, hR⟩
  exact (originalHArrowSeamSlotJets x d n S hS hAb pos anchor hn Q hReduction a t w).eqOn

theorem originalHDeckSeamSlotSmooth (i : (A).Chart) (g : ZMod ((A).order i))
    (t : (A).Model → NativeAlternating (A).dimension 2 (F i))
    (ht : ContDiffOn ℝ ∞ t ((A).domain i)) (w : Fin 2 → (A).Model) :
    ContDiffOn ℝ ∞ (fun z => originalHDeckAfter x d n S hS hAb pos anchor hn Q hReduction i g t z
        (fun j => (A).deckDerivative i g z (w j))) ((A).domain i) ∧
      ContDiffOn ℝ ∞ (fun z => (C28).deck i g ((H).star i z (t z) w)) ((A).domain i) := by
  let ev := Geometry.GG37.alternatingEvaluation A F i w
  have hStar : ContDiffOn ℝ ∞ (fun z => (H).star i z (t z)) ((A).domain i) :=
    ((H).smooth i).clm_apply ht
  have he : ContDiffOn ℝ ∞ (fun z => (H).star i z (t z) w) ((A).domain i) :=
    ev.contDiff.comp_contDiffOn hStar
  have hR : ContDiffOn ℝ ∞ (fun z => (C28).deck i g ((H).star i z (t z) w)) ((A).domain i) :=
    ((C28).deck i g).toContinuousLinearMap.contDiff.comp_contDiffOn he
  refine ⟨hR.congr ?_, hR⟩
  exact (originalHDeckSeamSlotJets x d n S hS hAb pos anchor hn Q hReduction i g t w).eqOn

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
