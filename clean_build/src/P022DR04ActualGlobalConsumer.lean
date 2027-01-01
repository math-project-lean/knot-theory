import P022DR04GlobalCore
import P022DR04IntegrationConsumer
import P022OriginalCechReadback
import P022OriginalScalarReadback
import P022OriginalComplexHomology
import P023DR04ActualLocalConsumer

universe uRaw36

/-! First actual global DR04 consumption of whole original P022.
This entry module instantiates the full ordinary→admissible contravariant
comparison on closed global representatives over both requested coefficient
fields. It also retains the original named DR04 signed restriction consumer.
It does not assert completion of the separate whole DR04/SC24/SC25 packages. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022DR04
open SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

theorem actual_rational_global_inverse_call (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ rationalCoeff)
    (ha : (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫ a = 0)
    (r : (AD06.relativeAdmissible x d n hn).X q ⟶ rationalCoeff)
    (hr : (AD06.relativeAdmissible x d n hn).d (q+1) q ≫ r = 0) :
    ((AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ absoluteOrdinaryRepresentative x d n hn raw rationalCoeff q a = 0) ∧
    ((AD06.relativeOrdinary x d n hn).d (q+1) q ≫ relativeOrdinaryRepresentative x d n hn raw rationalCoeff q r = 0) ∧
    ((AD06.absoluteCohomologyIso x d n hn raw rationalCoeff q).inv.hom (cochainClass (dualComplex (AD06.absoluteAdmissible x d n hn) rationalCoeff) q a ha) =
      cochainClass (dualComplex (AD06.absoluteOrdinary x d n hn) rationalCoeff) q (absoluteOrdinaryRepresentative x d n hn raw rationalCoeff q a) (absoluteOrdinaryRepresentative_closed x d n hn raw rationalCoeff q a ha)) ∧
    ((AD06.relativeCohomologyIso x d n hn raw rationalCoeff q).inv.hom (cochainClass (dualComplex (AD06.relativeAdmissible x d n hn) rationalCoeff) q r hr) =
      cochainClass (dualComplex (AD06.relativeOrdinary x d n hn) rationalCoeff) q (relativeOrdinaryRepresentative x d n hn raw rationalCoeff q r) (relativeOrdinaryRepresentative_closed x d n hn raw rationalCoeff q r hr)) :=
  ⟨absoluteOrdinaryRepresentative_closed x d n hn raw rationalCoeff q a ha, relativeOrdinaryRepresentative_closed x d n hn raw rationalCoeff q r hr,
    absolute_inverse_class x d n hn raw rationalCoeff q a ha,
    relative_inverse_class x d n hn raw rationalCoeff q r hr⟩

theorem actual_rational_global_direct_call (q : ℕ)
    (b : (AD06.absoluteOrdinary x d n hn).X q ⟶ rationalCoeff)
    (hb : (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ b = 0)
    (c : (AD06.relativeOrdinary x d n hn).X q ⟶ rationalCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ c = 0) :
    ((AD06.absoluteCohomologyIso x d n hn raw rationalCoeff q).hom.hom (cochainClass (dualComplex (AD06.absoluteOrdinary x d n hn) rationalCoeff) q b hb) =
      cochainClass (dualComplex (AD06.absoluteAdmissible x d n hn) rationalCoeff) q ((AD06.absoluteMap x d n hn).f q ≫ b)
        (absolute_pullback_closed x d n hn rationalCoeff q b hb)) ∧
    ((AD06.relativeCohomologyIso x d n hn raw rationalCoeff q).hom.hom (cochainClass (dualComplex (AD06.relativeOrdinary x d n hn) rationalCoeff) q c hc) =
      cochainClass (dualComplex (AD06.relativeAdmissible x d n hn) rationalCoeff) q ((AD06.relativeMap x d n hn).f q ≫ c)
        (relative_pullback_closed x d n hn rationalCoeff q c hc)) := by
  exact ⟨absolute_direct_class x d n hn raw rationalCoeff q b hb,
    relative_direct_class x d n hn raw rationalCoeff q c hc⟩

theorem actual_complex_global_inverse_call (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff)
    (ha : (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫ a = 0)
    (r : (AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff)
    (hr : (AD06.relativeAdmissible x d n hn).d (q+1) q ≫ r = 0) :
    ((AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ absoluteOrdinaryRepresentative x d n hn raw complexCoeff q a = 0) ∧
    ((AD06.relativeOrdinary x d n hn).d (q+1) q ≫ relativeOrdinaryRepresentative x d n hn raw complexCoeff q r = 0) ∧
    ((AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom (cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn)) q a ha) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)) q (absoluteOrdinaryRepresentative x d n hn raw complexCoeff q a) (absoluteOrdinaryRepresentative_closed x d n hn raw complexCoeff q a ha)) ∧
    ((AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom (cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)) q r hr) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)) q (relativeOrdinaryRepresentative x d n hn raw complexCoeff q r) (relativeOrdinaryRepresentative_closed x d n hn raw complexCoeff q r hr)) :=
  ⟨absoluteOrdinaryRepresentative_closed x d n hn raw complexCoeff q a ha, relativeOrdinaryRepresentative_closed x d n hn raw complexCoeff q r hr,
    absolute_complex_inverse_class x d n hn raw q a ha,
    relative_complex_inverse_class x d n hn raw q r hr⟩

theorem actual_complex_global_direct_call (q : ℕ)
    (b : (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (hb : (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫ b = 0)
    (c : (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (hc : (AD06.relativeOrdinary x d n hn).d (q+1) q ≫ c = 0) :
    ((AD06.absoluteComplexCohomologyIso x d n hn raw q).hom.hom (cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)) q b hb) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn)) q ((AD06.absoluteMap x d n hn).f q ≫ b)
        (absolute_pullback_closed x d n hn complexCoeff q b hb)) ∧
    ((AD06.relativeComplexCohomologyIso x d n hn raw q).hom.hom (cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)) q c hc) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)) q ((AD06.relativeMap x d n hn).f q ≫ c)
        (relative_pullback_closed x d n hn complexCoeff q c hc)) := by
  exact ⟨cochainClass_natural (coefficientDualMap ℂ complexCoeff (AD06.absoluteMap x d n hn)) q b hb,
    cochainClass_natural (coefficientDualMap ℂ complexCoeff (AD06.relativeMap x d n hn)) q c hc⟩

/-- The pre-existing actual DR04 receiver is retained as a real body dependency,
with its original ordered raw labels, W(t)→W(s), and quotient comparison. -/
def original_DR04_signed_restriction
    (s t : Finset (P023DR04Labels.Label x d n hn raw)) (hst : s ⊆ t) :=
  P023DR04.actual_restriction_comparison x d n hn raw s t hst

/-- Canonical DR02 is consumed in the same actual Raw context. The integrated
closed-representative calls are in P022DR04IntegrationConsumer. -/
def original_DR02_data := actualDR02Data x d n hn raw

/-- The same canonical bounded AD06 constructor is consumed by both inverse representatives. -/
def original_AD06_data := actualAD06Data x d n hn raw

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022DR04
