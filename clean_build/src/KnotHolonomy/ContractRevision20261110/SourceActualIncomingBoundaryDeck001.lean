import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryGauge001
import KnotHolonomy.ContractRevision20261110.SourceActualCapAssociatedAdjointCore
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapAdjointParallelGauge
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
The deck group of the SAME original incoming boundary cover, its literal
action, and the representation forced by the SAME original real scalar
period. The subgroup is normal because the retained frozen unknot meridian
generates the original fundamental group. Its representation kernel follows
from original compatibility, not an extra flat-cap premise.

The associated ordinary boundary bundle uses inverse holonomy: the cover
action is inverse-prepending and the actual parallel gauge is on the left.
The full matrix identity below proves descent before passing to adjoint
operators. Geometric positive-deck/original-isotropy identification and the
filled radial cap remain separate consumers of this exact representation.
DRAFT_UNCOMPILED: parent performs the same-source kernel and owned audit.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Set Function Bundle Filter Topology
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryDeck001
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 ASDAdjoint EndpointIndexContracts
open ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109.SourceUnknotMeridianGenerator
open SourceActualBoundaryScalarPeriod SourceActualTwoCapUniversalGauge
open SourceActualIncomingBoundaryPeriod001 SourceActualIncomingBoundaryGauge001
open SourceActualTwoCapAdjointParallelGauge SourceActualCapAssociatedAdjointCore
open TauCeti TauCeti.UniversalCover

theorem actualIncomingFundamentalGroup_commute
    (g h : FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase) :
    g*h=h*g := by
  obtain ⟨a,rfl⟩ := incoming_frozen_meridian_generates g
  obtain ⟨b,rfl⟩ := incoming_frozen_meridian_generates h
  rw [←zpow_add,←zpow_add,add_comm]

instance incomingMeridianSubgroup_normal (n : ℕ) : (incomingMeridianSubgroup n).Normal where
  conj_mem h hh g := by
    rw [actualIncomingFundamentalGroup_commute g h,mul_assoc,mul_inv_cancel,mul_one]
    exact hh

abbrev ActualIncomingDeckGroup (n : ℕ) :=
  FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase ⧸
    incomingMeridianSubgroup n

theorem actualIncomingDeck_projection (n : ℕ) (g : ActualIncomingDeckGroup n)
    (a : ActualIncomingBoundaryCover n) :
    actualIncomingBoundaryProjection n (g • a) = actualIncomingBoundaryProjection n a := by
  induction g using QuotientGroup.induction_on with
  | H g =>
      induction a using Quotient.inductionOn' with
      | h e => rfl

theorem actualIncomingDeck_continuous (n : ℕ) (g : ActualIncomingDeckGroup n) :
    Continuous (fun a : ActualIncomingBoundaryCover n => g • a) := by
  induction g using QuotientGroup.induction_on with
  | H g =>
      rw [isQuotientMap_quotient_mk'.continuous_iff]
      change Continuous (fun e : UniversalCover incomingBoundaryBase =>
        (Quotient.mk'' (g • e) : MulAction.orbitRel.Quotient
          (incomingMeridianSubgroup n) (UniversalCover incomingBoundaryBase)))
      exact continuous_quotient_mk'.comp (continuous_const_smul g)

theorem actualIncomingDeck_free (n : ℕ) (g : ActualIncomingDeckGroup n)
    (a : ActualIncomingBoundaryCover n) (h : g • a = a) : g=1 := by
  induction g using QuotientGroup.induction_on with
  | H g =>
      induction a using Quotient.inductionOn' with
      | h e =>
          have hg : g ∈ incomingMeridianSubgroup n :=
            (TauCeti.MulAction.orbitRelQuotient_smul_eq_base_iff
              (incomingMeridianSubgroup n) g e).mp h
          exact (QuotientGroup.eq_one_iff g).mpr hg

theorem actualIncomingDeck_orbit_iff (n : ℕ) (a b : ActualIncomingBoundaryCover n) :
    actualIncomingBoundaryProjection n a = actualIncomingBoundaryProjection n b ↔
      a ∈ MulAction.orbit (ActualIncomingDeckGroup n) b := by
  constructor
  · induction a using Quotient.inductionOn' with
    | h a =>
        induction b using Quotient.inductionOn' with
        | h b =>
            intro hab
            obtain ⟨g,hg⟩ := proj_eq_iff_mem_orbit.mp hab
            refine ⟨(g : ActualIncomingDeckGroup n),?_⟩
            exact congrArg (subgroupQuotientMap incomingBoundaryBase (incomingMeridianSubgroup n)) hg
  · rintro ⟨g,rfl⟩
    exact actualIncomingDeck_projection n g b

theorem actualIncomingBoundaryProjection_surjective (n : ℕ) :
    Surjective (actualIncomingBoundaryProjection n) := by
  letI := KnotHolonomy.ContractRevision20261031.ActualKnotComplementPaths.actualComplement_pathConnected
    unknotRepresentative
  exact subgroupQuotientProj_surjective incomingBoundaryBase (incomingMeridianSubgroup n)

/-- The SAME subgroup cover is a quotient covering for its actual deck group. -/
theorem actualIncomingDeck_isQuotientCovering (n : ℕ) :
    IsQuotientCoveringMap (actualIncomingBoundaryProjection n) (ActualIncomingDeckGroup n) where
  toIsQuotientMap := (actualIncomingBoundaryProjection_isCovering n).isQuotientMap
    (actualIncomingBoundaryProjection_surjective n)
  continuous_const_smul := actualIncomingDeck_continuous n
  apply_eq_iff_mem_orbit := actualIncomingDeck_orbit_iff n _ _
  disjoint e := by
    let h := (actualIncomingBoundaryProjection_isCovering n).isLocalHomeomorph
    let s := h.localInverseAt e
    refine ⟨s.target,s.open_target.mem_nhds h.self_mem_localInverseAt_target,?_⟩
    rintro g ⟨_,⟨v,hv,rfl⟩,hgv⟩
    exact actualIncomingDeck_free n g v
      (h.injOn_localInverseAt_target hgv hv (actualIncomingDeck_projection n g v))

/-- This names the literal inverse-meridian action; its geometric positive
identification is a separate original-frame theorem, not a definition. -/
def actualIncomingInverseMeridianDeckClass (n : ℕ) : ActualIncomingDeckGroup n :=
  ((complementMeridian unknotRepresentative)⁻¹ :
    FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase)

theorem actualIncomingDeck_meridian_order (n : ℕ) :
    ((QuotientGroup.mk' (incomingMeridianSubgroup n))
      (complementMeridian unknotRepresentative))^n = 1 := by
  rw [←map_pow (QuotientGroup.mk' (incomingMeridianSubgroup n))]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨1,
    (zpow_one (complementMeridian unknotRepresentative ^ n))⟩

/-- The actual trace-Hilbert conjugation operator, with its actual inverse. -/
def actualIncomingModelGaugeUnit (g : SU2) : (AdjointModel →L[ℝ] AdjointModel)ˣ where
  val := actualModelGaugeOperator g
  inv := actualModelGaugeOperator g⁻¹
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    exact actualModelGaugeOperator_right_inverse g v
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    exact actualModelGaugeOperator_left_inverse g v

def actualIncomingModelGaugeUnitHom : SU2 →* (AdjointModel →L[ℝ] AdjointModel)ˣ where
  toFun := actualIncomingModelGaugeUnit
  map_one' := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    exact actualModelGaugeOperator_one v
  map_mul' g h := by
    apply Units.ext
    apply ContinuousLinearMap.ext
    intro v
    exact actualModelGaugeOperator_mul g h v

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (anchor : Circle)
  (hAb : AbelianBoundary S)

/-- Full SU2 inverse holonomy of the retained original scalar period. -/
def actualIncomingPeriodInverseSU2 :
    FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase →* SU2 where
  toFun g := SU2Characters.meridian (-Multiplicative.toAdd
    (actualBoundaryScalarPeriodHom S hS anchor false hAb incomingBoundaryBase g))
  map_one' := by
    rw [map_one]
    change SU2Characters.meridian (-(0 : ℝ))=1
    rw [neg_zero,meridian_zero]
  map_mul' g h := by
    rw [map_mul]
    change SU2Characters.meridian
      (-(Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor false hAb incomingBoundaryBase g)+
        Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor false hAb incomingBoundaryBase h))) = _
    rw [neg_add,meridian_add]

def actualIncomingPeriodRepresentation :
    FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase →*
      (AdjointModel →L[ℝ] AdjointModel)ˣ :=
  actualIncomingModelGaugeUnitHom.comp (actualIncomingPeriodInverseSU2 S hS anchor hAb)

variable (hR : ReductionEndCondition S.bundle S.normalReduction)

include hR in
theorem actualIncomingMeridianSubgroup_le_periodKernel :
    incomingMeridianSubgroup nu ≤ (actualIncomingPeriodInverseSU2 S hS anchor hAb).ker := by
  intro g hg
  obtain ⟨k,hk⟩ := hg
  change ((complementMeridian unknotRepresentative)^nu)^k = g at hk
  have hpow : ((complementMeridian unknotRepresentative)^nu)^k =
      (complementMeridian unknotRepresentative)^((nu : ℤ)*k) := by
    rw [←zpow_natCast,←zpow_mul]
  change SU2Characters.meridian (-Multiplicative.toAdd
    (actualBoundaryScalarPeriodHom S hS anchor false hAb incomingBoundaryBase g))=1
  rw [←hk,hpow]
  exact actualIncomingFrozenMeridian_nMultiple_fullSU2_trivial S hS anchor hR hAb k

def actualIncomingDeckSU2 : ActualIncomingDeckGroup nu →* SU2 :=
  QuotientGroup.lift (incomingMeridianSubgroup nu) (actualIncomingPeriodInverseSU2 S hS anchor hAb)
    (actualIncomingMeridianSubgroup_le_periodKernel S hS anchor hAb hR)

def actualIncomingDeckRepresentation :
    ActualIncomingDeckGroup nu →* (AdjointModel →L[ℝ] AdjointModel)ˣ :=
  actualIncomingModelGaugeUnitHom.comp (actualIncomingDeckSU2 S hS anchor hAb hR)

theorem actualIncomingDeckRepresentation_mk
    (g : FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase)
    (A : AdjointModel) :
    (actualIncomingDeckRepresentation S hS anchor hAb hR (g : ActualIncomingDeckGroup nu) :
      AdjointModel →L[ℝ] AdjointModel) A =
      actualModelGaugeOperator (SU2Characters.meridian (-Multiplicative.toAdd
        (actualBoundaryScalarPeriodHom S hS anchor false hAb incomingBoundaryBase g))) A := rfl

theorem actualIncomingDeckRepresentation_norm (g : ActualIncomingDeckGroup nu) (A : AdjointModel) :
    ‖(actualIncomingDeckRepresentation S hS anchor hAb hR g :
      AdjointModel →L[ℝ] AdjointModel) A‖ = ‖A‖ :=
  actualModelGaugeOperator_norm _ A

/-- Literal full-SU2 descent, including its central phase. -/
theorem actualIncomingBoundaryGauge_deck_fullSU2
    (g : ActualIncomingDeckGroup nu) (a : ActualIncomingBoundaryCover nu) :
    actualIncomingBoundaryGauge S hS anchor hR hAb (g • a) *
      actualIncomingDeckSU2 S hS anchor hAb hR g =
      actualIncomingBoundaryGauge S hS anchor hR hAb a := by
  induction g using QuotientGroup.induction_on with
  | H g =>
      induction a using Quotient.inductionOn' with
      | h e =>
          change actualBoundaryUniversalGauge S hS anchor false hAb incomingBoundaryBase (g • e) *
            SU2Characters.meridian (-Multiplicative.toAdd
              (actualBoundaryScalarPeriodHom S hS anchor false hAb incomingBoundaryBase g)) =
            actualBoundaryUniversalGauge S hS anchor false hAb incomingBoundaryBase e
          rw [actualBoundaryUniversalGauge_smul]
          unfold actualBoundaryUniversalGauge
          rw [←meridian_add,←meridian_add]
          congr 1
          ring

/-- The actual adjoint deck law follows from the full matrix identity. -/
theorem actualIncomingBoundaryGauge_deck_model
    (g : ActualIncomingDeckGroup nu) (a : ActualIncomingBoundaryCover nu) (A : AdjointModel) :
    actualModelGaugeOperator (actualIncomingBoundaryGauge S hS anchor hR hAb (g • a))
      ((actualIncomingDeckRepresentation S hS anchor hAb hR g : AdjointModel →L[ℝ] AdjointModel) A) =
      actualModelGaugeOperator (actualIncomingBoundaryGauge S hS anchor hR hAb a) A := by
  change actualModelGaugeOperator (actualIncomingBoundaryGauge S hS anchor hR hAb (g • a))
    (actualModelGaugeOperator (actualIncomingDeckSU2 S hS anchor hAb hR g) A) = _
  rw [←actualModelGaugeOperator_mul,actualIncomingBoundaryGauge_deck_fullSU2]

/-- The ordinary incoming boundary flat bundle, supplied by the retained
cover and original period. No filled-axis or compact-operator conclusion. -/
def actualIncomingBoundaryAdjointCore :
    VectorBundleCore ℝ (Complement unknotRepresentative) AdjointModel
      (ActualIncomingBoundaryCover nu) :=
  associatedCore (actualIncomingDeck_isQuotientCovering nu)
    (actualIncomingDeckRepresentation S hS anchor hAb hR)

abbrev ActualIncomingBoundaryAdjointFiber : Complement unknotRepresentative → Type :=
  (actualIncomingBoundaryAdjointCore S hS anchor hAb hR).Fiber

instance actualIncomingBoundaryAdjointFiber_normedAddCommGroup (y : Complement unknotRepresentative) :
    NormedAddCommGroup (ActualIncomingBoundaryAdjointFiber S hS anchor hAb hR y) :=
  inferInstanceAs (NormedAddCommGroup AdjointModel)

instance actualIncomingBoundaryAdjointFiber_normedSpace (y : Complement unknotRepresentative) :
    NormedSpace ℝ (ActualIncomingBoundaryAdjointFiber S hS anchor hAb hR y) :=
  inferInstanceAs (NormedSpace ℝ AdjointModel)

instance actualIncomingBoundaryAdjointFiber_innerProductSpace (y : Complement unknotRepresentative) :
    InnerProductSpace ℝ (ActualIncomingBoundaryAdjointFiber S hS anchor hAb hR y) :=
  inferInstanceAs (InnerProductSpace ℝ AdjointModel)

instance actualIncomingBoundaryAdjointFiber_completeSpace (y : Complement unknotRepresentative) :
    CompleteSpace (ActualIncomingBoundaryAdjointFiber S hS anchor hAb hR y) :=
  inferInstanceAs (CompleteSpace AdjointModel)

theorem actualIncomingBoundaryAdjointCore_coordChange_norm
    (a b : ActualIncomingBoundaryCover nu) (y : Complement unknotRepresentative) (A : AdjointModel) :
    ‖(actualIncomingBoundaryAdjointCore S hS anchor hAb hR).coordChange a b y A‖=‖A‖ :=
  actualIncomingDeckRepresentation_norm S hS anchor hAb hR _ A

#print axioms incomingMeridianSubgroup_normal
#print axioms actualIncomingDeck_isQuotientCovering
#print axioms actualIncomingMeridianSubgroup_le_periodKernel
#print axioms actualIncomingBoundaryGauge_deck_fullSU2
#print axioms actualIncomingBoundaryGauge_deck_model
#print axioms actualIncomingBoundaryAdjointCore
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryDeck001
