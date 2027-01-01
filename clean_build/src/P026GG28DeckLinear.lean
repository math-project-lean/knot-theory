import Retained1103ActualNativeStabilizerCP1196
import P026GG28Locality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)


namespace P026GG28DeckLinear

/-- Faithfulness of the literal original finite normal rotation at any regular
normal vector; no chart or singular extension premise is introduced. -/
theorem retained_deck_fixed (n : ℕ) (hn : 0 < n) (z : E4)
    (hz : normalProjection z ≠ 0) (k : ZMod n)
    (rot : retained949Deck n k z = z) : k = 0 := by
  let : NeZero n := ⟨hn.ne'⟩
  change deckCoordinates n (k.val : ℤ) z = z at rot
  have normalFix : normalRotation (deckCircle n (k.val : ℤ)) (normalProjection z) =
      normalProjection z := by
    rw [retained1103_cp1196_current_deck_coordinates] at rot
    ext j
    fin_cases j
    · simpa [normalProjection_coordinates] using congrArg (fun w : E4 => w 2) rot
    · simpa [normalProjection_coordinates] using congrArg (fun w : E4 => w 3) rot
  let w := normalProjection z
  have complex_ne : normalComplexCLM w ≠ 0 := by
    intro h
    apply hz
    have repr (u : E2) : Complex.orthonormalBasisOneI.repr (normalComplexCLM u) = u := by
      change Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm u) = u
      exact Complex.orthonormalBasisOneI.repr.apply_symm_apply u
    exact (repr w).symm.trans (by rw [h, map_zero])
  have linear : (deckCircle n (k.val : ℤ) : ℂ) * normalComplexCLM w = normalComplexCLM w := by
    rw [← retained1103_cp1196_current_normal_rotation] at normalFix
    simpa [nativeNormalRotation, normalComplexCLM, w] using congrArg normalComplexCLM normalFix
  have phaseOne : (deckCircle n (k.val : ℤ) : ℂ) = 1 :=
    mul_right_cancel₀ complex_ne (linear.trans (one_mul _).symm)
  have phase (j : ℕ) : (deckCircle n (j : ℤ) : ℂ) = deckRoot n ^ j := by
    rw [← retained1103_cp1196_current_positive_phase n]
    unfold deckCircle
    change Complex.exp _ = Complex.exp _ ^ j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow : deckRoot n ^ k.val = 1 := (phase k.val).symm.trans phaseOne
  have hdvd : n ∣ k.val := ((deckRoot_isPrimitiveRoot hn).pow_eq_one_iff_dvd k.val).mp hpow
  have hval : k.val = 0 := by
    by_contra h
    exact (Nat.not_le_of_gt k.val_lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd)
  rw [← ZMod.natCast_zmod_val k, hval, Nat.cast_zero]

theorem retained_deck_regular_injective (n : ℕ) (hn : 0 < n) (z : E4)
    (hz : normalProjection z ≠ 0) :
    Function.Injective (fun a : ZMod n => retained949Deck n a z) := by
  intro a b hab
  change retained949Deck n a z = retained949Deck n b z at hab
  have fixed : retained949Deck n (-b + a) z = z := by
    rw [retained949_deck_add n hn, hab, ← retained949_deck_add n hn,
      neg_add_cancel, retained949_deck_zero]
  have eq := retained_deck_fixed n hn z hz (-b + a) fixed
  exact (neg_add_eq_zero.mp eq).symm

/-- The normal point used solely to certify faithfulness of the concrete linear
representation; it does not choose a frame or chart. -/
def normalTest : E4 := WithLp.toLp 2 ![0, 0, 1, 0]

theorem normalTest_regular : normalProjection normalTest ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : E2 => v 0) h
  norm_num [normalProjection_coordinates, normalTest] at h0

theorem retained_deck_linear_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (fun a : ZMod n => (retained949Deck n a).toContinuousLinearMap) := by
  intro a b hab
  exact retained_deck_regular_injective n hn normalTest normalTest_regular
    (congrArg (fun f : E4 →L[ℝ] E4 => f normalTest) hab)


/-- The original normal deck family after any actual linear coordinate gauge. -/
def conjugatedDeck (n : ℕ) (e : E4 ≃L[ℝ] E4) (k : ZMod n) : E4 ≃L[ℝ] E4 :=
  (e.trans (retained949Deck n k)).trans e.symm

theorem conjugated_deck_regular_injective (n : ℕ) (hn : 0 < n)
    (e : E4 ≃L[ℝ] E4) (z : E4) (hz : normalProjection (e z) ≠ 0) :
    Function.Injective (fun k : ZMod n => conjugatedDeck n e k z) := by
  intro a b hab
  apply retained_deck_regular_injective n hn (e z) hz
  exact e.symm.injective hab

theorem conjugated_deck_linear_injective (n : ℕ) (hn : 0 < n)
    (e : E4 ≃L[ℝ] E4) :
    Function.Injective (fun k : ZMod n => (conjugatedDeck n e k).toContinuousLinearMap) := by
  intro a b hab
  apply retained_deck_regular_injective n hn normalTest normalTest_regular
  have eq := congrArg (fun f : E4 →L[ℝ] E4 => f (e.symm normalTest)) hab
  change e.symm (retained949Deck n a (e (e.symm normalTest))) =
    e.symm (retained949Deck n b (e (e.symm normalTest))) at eq
  simpa only [e.apply_symm_apply] using e.symm.injective eq


/-- Every smooth local lift whose values lie in the exact original deck orbit
is locally one fixed deck, including at the normal axis. -/
theorem original_rotation_branch_locality (n : ℕ) (hn : 0 < n)
    (e : E4 ≃L[ℝ] E4) (U : Set E4) (oU : IsOpen U)
    (f : E4 → E4) (hf : ContDiffOn ℝ ∞ f U)
    (orbit : ∀ z ∈ U, ∃ k : ZMod n, f z = conjugatedDeck n e k z)
    (z : E4) (hz : z ∈ U) :
    ∃ k : ZMod n, f =ᶠ[𝓝 z] conjugatedDeck n e k := by
  let : NeZero n := ⟨hn.ne'⟩
  let R : Set E4 := {z | normalProjection (e z) ≠ 0}
  have denseR : Dense R :=
    Geometry.GG02.Reentry981.retained950_normal_complement_dense.preimage
      e.toHomeomorph.isOpenMap
  apply P026GG28Locality.smooth_finite_branch_locality U oU f
    (fun k => conjugatedDeck n e k) hf
    (fun k => (conjugatedDeck n e k).contDiff.contDiffOn) orbit
    ((Subtype.val : U → E4) ⁻¹' R)
    (denseR.preimage oU.isOpenEmbedding_subtypeVal.isOpenMap)
    (fun w hw => conjugated_deck_regular_injective n hn e w.val hw) z hz
  intro a b hab
  apply conjugated_deck_linear_injective n hn e
  have he := congrArg Prod.snd hab
  simpa only [ContinuousLinearEquiv.fderiv] using he


/-- Retained chart specialization. The chart is the exact normalized original
809 chart, and every smooth projection-preserving local lift is locally one of
its own registered deck maps, including at axis points. -/
theorem retained_normalized_self_lift_locally_deck
    (hn : 0 < n) (β : ℝ) (p : Completion.Surface d.disk)
    (bp : retained949Domain x d n S p)
    (U : Set E4) (oU : IsOpen U) (f : E4 → E4)
    (hf : ContDiffOn ℝ ∞ f U)
    (source : U ⊆ (retained809NormalizedChart x d n S hn β p bp).domain)
    (target : MapsTo f U (retained809NormalizedChart x d n S hn β p bp).domain)
    (projection : ∀ z ∈ U,
      (retained809NormalizedChart x d n S hn β p bp).projection (f z) =
      (retained809NormalizedChart x d n S hn β p bp).projection z)
    (z : E4) (hz : z ∈ U) :
    ∃ k : ZMod n, f =ᶠ[𝓝 z]
      (retained809NormalizedChart x d n S hn β p bp).deck k := by
  let C := retained809NormalizedChart x d n S hn β p bp
  let e := (retained950NativeGauge (retained984Weight x d n S p bp.val)).symm
  have orbit : ∀ w ∈ U, ∃ k : ZMod n, f w = conjugatedDeck n e k w := by
    intro w hw
    obtain ⟨k, hk⟩ := (C.projection_fibres w (f w) (source hw) (target hw)).mp
      (projection w hw).symm
    exact ⟨k, hk.symm⟩
  exact original_rotation_branch_locality n hn e U oU f hf orbit z hz

#print axioms retained_normalized_self_lift_locally_deck
#print axioms retained_deck_linear_injective
#print axioms original_rotation_branch_locality
end P026GG28DeckLinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306
