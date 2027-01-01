import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeDeck001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingOriginalIsotropy001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeCapGauge001
import KnotHolonomy.ContractRevision20261109.SourceNormalDeckAction

/-!
The literal fixed-four-ball deck action is intertwined with the ORIGINAL
atlas character for every integer deck power. The actual positive-generator
path calculation and the retained positive real period are both used.
This is a statement about the same fixed incoming planar cap, its radial
projection, its actual quotient lift, and the original SU2 isotropy.
No full-axis regularity is inferred from the character calculation.
DRAFT_UNCOMPILED: exact parent qualifications and owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Bundle
open scoped Topology

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeDeckIsotropy001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDNormalConventions
open ASDCharacteristicNumbers EndpointIndexContracts
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261109.SourceNormalDeckAlgebra
open SourceActualTwoCapComplement SourceActualIncomingUnknotCollar001
open SourceActualIncomingBallNative001 SourceActualIncomingRadialProjection001
open SourceActualIncomingBoundaryGauge001 SourceActualIncomingBoundaryDeck001
open SourceActualIncomingNativeBoundaryLift001 SourceActualIncomingNativeDeck001
open SourceActualIncomingOriginalIsotropy001 SourceActualIncomingNativeCapGauge001
open SourceActualTwoCapAdjointParallelGauge

theorem actualIncomingNormalRotation_one (v : E4) : incomingNormalRotation 1 v = v := by
  rw [incomingNormalRotation,Circle.coe_one,one_mul,incomingPlane_normal_split]

theorem actualIncomingNormalRotation_mul (c d : Circle) (v : E4) :
    incomingNormalRotation (c*d) v = incomingNormalRotation c (incomingNormalRotation d v) := by
  change incomingPlaneProjection v + incomingNormalEmbedding (((c*d : Circle) : ℂ) * incomingNormalCoordinate v) =
    incomingPlaneProjection (incomingNormalRotation d v) +
      incomingNormalEmbedding ((c : ℂ) * incomingNormalCoordinate (incomingNormalRotation d v))
  rw [incomingNormalRotation_plane,incomingNormalRotation_normal,
    Circle.coe_mul,mul_assoc]

theorem actualIncomingBoundaryRotation_one (q : Complement unknotRepresentative) :
    actualIncomingBoundaryRotation 1 q = q := by
  apply Subtype.ext
  apply Subtype.ext
  exact actualIncomingNormalRotation_one (q.val : E4)

theorem actualIncomingBoundaryRotation_mul (c d : Circle) (q : Complement unknotRepresentative) :
    actualIncomingBoundaryRotation (c*d) q =
      actualIncomingBoundaryRotation c (actualIncomingBoundaryRotation d q) := by
  apply Subtype.ext
  apply Subtype.ext
  exact actualIncomingNormalRotation_mul c d (q.val : E4)

/-- The generator endpoint computation determines the actual lift on
every integer deck power; the negative powers use the inverse action. -/
theorem actualIncomingNativeBoundaryLift_deck (n : ℕ) (hn : 0<n) (k : ℤ)
    (q : Complement unknotRepresentative) :
    actualIncomingNativeBoundaryLift n (actualIncomingBoundaryRotation (deckCircle n k) q) =
      (actualIncomingInverseMeridianDeckClass n)^k • actualIncomingNativeBoundaryLift n q := by
  have hall (j : ℤ) : ∀ p : Complement unknotRepresentative,
      actualIncomingNativeBoundaryLift n (actualIncomingBoundaryRotation (deckCircle n j) p) =
        (actualIncomingInverseMeridianDeckClass n)^j • actualIncomingNativeBoundaryLift n p := by
    induction j using Int.induction_on with
    | zero =>
        intro p
        rw [deckCircle_zero,actualIncomingBoundaryRotation_one,zpow_zero,one_smul]
    | succ j ih =>
        intro p
        rw [deckCircle_add,actualIncomingBoundaryRotation_mul,ih,
          actualIncomingNativeBoundaryLift_positiveDeck n hn p,zpow_add,zpow_one,mul_smul]
    | pred j ih =>
        intro p
        have h := actualIncomingNativeBoundaryLift_positiveDeck n hn
          (actualIncomingBoundaryRotation (deckCircle n (-(j:ℤ)-1)) p)
        rw [←actualIncomingBoundaryRotation_mul,←deckCircle_add] at h
        have he : (1:ℤ)+(-(j:ℤ)-1)=-(j:ℤ) := by ring
        rw [he,ih] at h
        have h' := congrArg (fun a => (actualIncomingInverseMeridianDeckClass n)⁻¹ • a) h
        rw [inv_smul_smul] at h'
        rw [←mul_smul] at h'
        have hp : (actualIncomingInverseMeridianDeckClass n)⁻¹ *
            (actualIncomingInverseMeridianDeckClass n)^(-(j:ℤ)) =
              (actualIncomingInverseMeridianDeckClass n)^(-(j:ℤ)-1) := by
          rw [←zpow_neg_one,←zpow_add]
          congr 1
          ring
        rw [hp] at h'
        exact h'.symm
  exact hall k q

/-- The actual rotation restricted to the fixed ball minus its plane. -/
def actualIncomingNativeCapRotation (c : Circle) : C(incomingComplementOpen,incomingComplementOpen) where
  toFun q := ⟨⟨incomingNormalRotation c q.val.val,by
    change dist (incomingNormalRotation c q.val.val) 0 < 1
    rw [dist_zero_right,actualIncomingNormalRotation_norm]
    have hq : dist q.val.val 0 < 1 := q.val.property
    rwa [dist_zero_right] at hq⟩,by
      intro h
      exact actualIncomingNormalRotation_normal_ne_zero c q.val.val
        (actualIncomingCapNormal_ne_zero q) ((incomingNormalCoordinate_zero_iff _).mpr h)⟩
  continuous_toFun := (((actualIncomingNormalRotation_continuous c).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

theorem actualIncomingNativeCapRotation_value (c : Circle) (q : incomingComplementOpen) :
    (actualIncomingNativeCapRotation c q).val.val = incomingNormalRotation c q.val.val := rfl

theorem actualIncomingNativeCapRotation_projection (n : ℕ) (hn : 0<n) (k : ℤ)
    (q : incomingComplementOpen) :
    actualIncomingNativeCapProjection n (actualIncomingNativeCapRotation (deckCircle n k) q) =
      actualIncomingNativeCapProjection n q := by
  apply Subtype.ext
  apply Subtype.ext
  exact incomingNativeCover_original_deck n hn k q.val.val

theorem actualIncomingNativeCapRotation_radial (c : Circle) (q : incomingComplementOpen) :
    incomingRadialProjection (actualIncomingNativeCapRotation c q) =
      actualIncomingBoundaryRotation c (incomingRadialProjection q) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [incomingRadialProjection_value,actualIncomingNativeCapRotation_value,
    actualIncomingNormalRotation_norm,actualIncomingBoundaryRotation_value,
    incomingRadialProjection_value,actualIncomingNormalRotation_smul]

theorem actualIncomingNativeCapBoundaryLift_deck (n : ℕ) (hn : 0<n) (k : ℤ)
    (q : incomingComplementOpen) :
    actualIncomingNativeCapBoundaryLift n (actualIncomingNativeCapRotation (deckCircle n k) q) =
      (actualIncomingInverseMeridianDeckClass n)^k • actualIncomingNativeCapBoundaryLift n q := by
  change actualIncomingNativeBoundaryLift n
    (incomingRadialProjection (actualIncomingNativeCapRotation (deckCircle n k) q)) = _
  rw [actualIncomingNativeCapRotation_radial,actualIncomingNativeBoundaryLift_deck n hn k]
  rfl

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (anchor : Circle)
  (hAb : AbelianBoundary S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (hPositive : PositiveNormalConvention S)

include hPositive in
theorem actualIncomingNativeCapGauge_original_isotropy
    (s : Completion.Surface disk) (k : ℤ) (q : incomingComplementOpen) (A : AdjointModel) :
    actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb
      (actualIncomingNativeCapRotation (deckCircle nu k) q)) ((S.atlas.charts s).isotropy k A) =
      actualModelGaugeOperator (actualIncomingNativeCapGauge S hS anchor hR hAb q) A := by
  unfold actualIncomingNativeCapGauge
  rw [actualIncomingNativeCapBoundaryLift_deck nu (S.atlas.charts s).positive_order k]
  exact actualIncomingBoundaryGauge_original_isotropy S hS anchor hAb hR hPositive s k _ A

include hPositive in
theorem actualIncomingNativeCapGauge_original_fullSU2
    (s : Completion.Surface disk) (k : ℤ) (q : incomingComplementOpen) :
    actualIncomingNativeCapGauge S hS anchor hR hAb
        (actualIncomingNativeCapRotation (deckCircle nu k) q) *
      deckGauge (S.atlas.charts s).ell (deckCircle nu k) =
        actualIncomingNativeCapGauge S hS anchor hR hAb q := by
  unfold actualIncomingNativeCapGauge
  rw [actualIncomingNativeCapBoundaryLift_deck nu (S.atlas.charts s).positive_order k,
    actualIncomingInverseMeridianDeck_zpow]
  rw [←actualIncomingDeckSU2_original S hS anchor hAb hR hPositive s k]
  exact actualIncomingBoundaryGauge_deck_fullSU2 S hS anchor hAb hR _ _

#print axioms actualIncomingNativeBoundaryLift_deck
#print axioms actualIncomingNativeCapBoundaryLift_deck
#print axioms actualIncomingNativeCapGauge_original_isotropy
#print axioms actualIncomingNativeCapGauge_original_fullSU2
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeDeckIsotropy001
