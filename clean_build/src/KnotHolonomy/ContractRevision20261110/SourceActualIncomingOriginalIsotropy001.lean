import KnotHolonomy.ContractRevision20261110.SourceActualIncomingPositivePeriod001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryDeck001
import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapPhysicalSeam

/-!
The inverse of the SAME positive incoming meridian acts in the actual
quotient bundle by precisely the ORIGINAL atlas isotropy. The real period
is fixed by the original positive normal convention, and full-SU2 equality
is proved before taking the real adjoint representation. Thus central and
nonprimitive characters are retained.

The generic trace-Hilbert/actual-matrix comparison from the reviewed seam
code is reused. No outgoing cap or outgoing base point is substituted.
Identification of the literal geometric fixed-ball deck with this inverse
meridian class remains a separate actual covering calculation.
DRAFT_UNCOMPILED: positive-period parents and same-source audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open Set Function Bundle
open scoped Topology

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingOriginalIsotropy001
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDNormalConventions
open ASDCharacteristicNumbers EndpointIndexContracts
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.ContractRevision20261029.ActualAxisDiagonalReduction
open KnotHolonomy.ContractRevision20261109.SourceActualDeckCharacter
open SourceActualBoundaryScalarPeriod SourceActualIncomingBoundaryPeriod001
open SourceActualIncomingPositivePeriod001 SourceActualIncomingBoundaryGauge001
open SourceActualIncomingBoundaryDeck001 SourceActualTwoCapAdjointParallelGauge
open SourceActualTwoCapPhysicalSeam

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (anchor : Circle)
  (hAb : AbelianBoundary S) (hR : ReductionEndCondition S.bundle S.normalReduction)

/-- Every original chart has its actual full SU2 deck angle fixed by the
same retained integrality, with no division by an adjoint character. -/
theorem actualIncomingOriginalDeckGauge_character (s : Completion.Surface disk) (k : ℤ) :
    deckGauge (S.atlas.charts s).ell (deckCircle nu k) =
      KnotHolonomy.Family.SU2Characters.meridian (-((2 * Real.pi) * omega) * (k : ℝ)) := by
  rw [original_deckGauge_angle]
  apply congrArg KnotHolonomy.Family.SU2Characters.meridian
  have hn : (nu : ℝ) ≠ 0 := by exact_mod_cast (S.atlas.charts s).positive_order.ne'
  rw [←(S.atlas.charts s).original_cover_integrality]
  unfold angle
  field_simp [hn] <;> ring

theorem actualIncomingInverseMeridianDeck_zpow (k : ℤ) :
    (actualIncomingInverseMeridianDeckClass nu)^k =
      (QuotientGroup.mk' (incomingMeridianSubgroup nu) ((complementMeridian unknotRepresentative)^(-k))) := by
  change (QuotientGroup.mk' (incomingMeridianSubgroup nu)
    (complementMeridian unknotRepresentative)⁻¹)^k =
      QuotientGroup.mk' (incomingMeridianSubgroup nu)
        ((complementMeridian unknotRepresentative)^(-k))
  simp only [map_inv,map_zpow,inv_zpow,zpow_neg]

theorem actualIncomingDeckSU2_original (hPositive : PositiveNormalConvention S)
    (s : Completion.Surface disk) (k : ℤ) :
    actualIncomingDeckSU2 S hS anchor hAb hR
      (QuotientGroup.mk' (incomingMeridianSubgroup nu) ((complementMeridian unknotRepresentative)^(-k))) =
      deckGauge (S.atlas.charts s).ell (deckCircle nu k) := by
  change KnotHolonomy.Family.SU2Characters.meridian (-Multiplicative.toAdd
    (actualBoundaryScalarPeriodHom S hS anchor false hAb (boundaryComplementMap unknotRepresentative 1)
      ((complementMeridian unknotRepresentative)^(-k)))) = _
  rw [actualIncomingFrozenMeridian_period_zpow,
    actualIncomingFrozenScalarPeriod_positive S hS anchor hR hPositive hAb,
    actualIncomingOriginalDeckGauge_character]
  apply congrArg KnotHolonomy.Family.SU2Characters.meridian
  push_cast
  ring

/-- Exact action on the original real adjoint fibre, not just its trace. -/
theorem actualIncomingDeckRepresentation_original (hPositive : PositiveNormalConvention S)
    (s : Completion.Surface disk) (k : ℤ) (A : AdjointModel) :
    (actualIncomingDeckRepresentation S hS anchor hAb hR
      (QuotientGroup.mk' (incomingMeridianSubgroup nu) ((complementMeridian unknotRepresentative)^(-k))) :
        AdjointModel →L[ℝ] AdjointModel) A = (S.atlas.charts s).isotropy k A := by
  change actualModelGaugeOperator (actualIncomingDeckSU2 S hS anchor hAb hR
    (QuotientGroup.mk' (incomingMeridianSubgroup nu) ((complementMeridian unknotRepresentative)^(-k)))) A = _
  rw [actualIncomingDeckSU2_original S hS anchor hAb hR hPositive s k]
  apply nativeToActual_injective
  rw [actualModelGaugeOperator_toActual]
  exact (original_isotropy_nativeToActual S.bundle (S.atlas.charts s) k A).symm

theorem actualIncomingBoundaryGauge_original_isotropy (hPositive : PositiveNormalConvention S)
    (s : Completion.Surface disk) (k : ℤ) (a : ActualIncomingBoundaryCover nu) (A : AdjointModel) :
    actualModelGaugeOperator (actualIncomingBoundaryGauge S hS anchor hR hAb
      ((actualIncomingInverseMeridianDeckClass nu)^k • a))
        ((S.atlas.charts s).isotropy k A) =
      actualModelGaugeOperator (actualIncomingBoundaryGauge S hS anchor hR hAb a) A := by
  rw [actualIncomingInverseMeridianDeck_zpow]
  have h := actualIncomingBoundaryGauge_deck_model S hS anchor hAb hR
    (QuotientGroup.mk' (incomingMeridianSubgroup nu) ((complementMeridian unknotRepresentative)^(-k))) a A
  rw [actualIncomingDeckRepresentation_original S hS anchor hAb hR hPositive s k A] at h
  exact h

#print axioms actualIncomingDeckSU2_original
#print axioms actualIncomingDeckRepresentation_original
#print axioms actualIncomingBoundaryGauge_original_isotropy
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingOriginalIsotropy001
