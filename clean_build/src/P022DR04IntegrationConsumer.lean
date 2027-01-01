import P022DR04GlobalCore
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DR02

universe uRaw36

/-! The actual global DR04 call: integrate the original SC22 global form,
apply the whole AD06 inverse on Filled/B, and read the resulting class and
the explicit cone coboundary. The original DR02 signed augmentation and
singleton W cells are consumed by the same construction. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P022DR04Integration
open SC20Actual P022Homological P022DR04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02ActualAugmentationReceiver
attribute [local irreducible] rawSelected

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)

theorem absolute_integral_closed (q : ℕ) (a : SC01.OmegaF x d n hn q)
    (ha : SC01.dFilled x d n hn q a = 0) :
    (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫
      SC22.absoluteIntegration x d n hn q a = 0 := by
  change cochainD (SC22.actualSmoothSingular x d n hn) q
    (SC22.absoluteIntegration x d n hn q a) = 0
  rw [SC22.absoluteIntegration_stokes, ha, SC22.absoluteIntegration_zero]

theorem relative_integral_closed (q : ℕ) (a : SC01.Erel x d n hn q)
    (ha : SC01.dRel x d n hn q a = 0) :
    (AD06.relativeAdmissible x d n hn).d (q+1) q ≫
      SC22.relativeIntegration x d n hn q a = 0 := by
  change relativeCochainD (filledSmoothBoundaryPair x d n hn) q
    (SC22.relativeIntegration x d n hn q a) = 0
  rw [SC22.relativeIntegration_stokes, ha, SC22.relativeIntegration_zero]

/-- This representative uses the actual SC22 integration, then the inverse
of the newly proved original full admissible-to-ordinary comparison. -/
def absoluteIntegralOrdinary (q : ℕ) (a : SC01.OmegaF x d n hn q) :
    (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff :=
  absoluteOrdinaryRepresentative x d n hn raw complexCoeff q
    (SC22.absoluteIntegration x d n hn q a)

def relativeIntegralOrdinary (q : ℕ) (a : SC01.Erel x d n hn q) :
    (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff :=
  relativeOrdinaryRepresentative x d n hn raw complexCoeff q
    (SC22.relativeIntegration x d n hn q a)

theorem absoluteIntegralOrdinary_closed (q : ℕ) (a : SC01.OmegaF x d n hn q)
    (ha : SC01.dFilled x d n hn q a = 0) :
    (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫
      absoluteIntegralOrdinary x d n hn raw q a = 0 :=
  absoluteOrdinaryRepresentative_closed x d n hn raw complexCoeff q _
    (absolute_integral_closed x d n hn q a ha)

theorem relativeIntegralOrdinary_closed (q : ℕ) (a : SC01.Erel x d n hn q)
    (ha : SC01.dRel x d n hn q a = 0) :
    (AD06.relativeOrdinary x d n hn).d (q+1) q ≫
      relativeIntegralOrdinary x d n hn raw q a = 0 :=
  relativeOrdinaryRepresentative_closed x d n hn raw complexCoeff q _
    (relative_integral_closed x d n hn q a ha)

/-- The ordinary representative represents the actual inverse complex
cohomology class of SC22's closed integral, in every degree. -/
theorem absolute_integral_inverse_class (q : ℕ) (a : SC01.OmegaF x d n hn q)
    (ha : SC01.dFilled x d n hn q a = 0) :
    (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom
      (cochainClass (coefficientDualComplex ℂ complexCoeff
        (AD06.absoluteAdmissible x d n hn)) q (SC22.absoluteIntegration x d n hn q a)
        (absolute_integral_closed x d n hn q a ha)) =
    cochainClass (coefficientDualComplex ℂ complexCoeff
      (AD06.absoluteOrdinary x d n hn)) q (absoluteIntegralOrdinary x d n hn raw q a)
      (absoluteIntegralOrdinary_closed x d n hn raw q a ha) :=
  absolute_complex_inverse_class x d n hn raw q _
    (absolute_integral_closed x d n hn q a ha)

theorem relative_integral_inverse_class (q : ℕ) (a : SC01.Erel x d n hn q)
    (ha : SC01.dRel x d n hn q a = 0) :
    (AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom
      (cochainClass (coefficientDualComplex ℂ complexCoeff
        (AD06.relativeAdmissible x d n hn)) q (SC22.relativeIntegration x d n hn q a)
        (relative_integral_closed x d n hn q a ha)) =
    cochainClass (coefficientDualComplex ℂ complexCoeff
      (AD06.relativeOrdinary x d n hn)) q (relativeIntegralOrdinary x d n hn raw q a)
      (relativeIntegralOrdinary_closed x d n hn raw q a ha) :=
  relative_complex_inverse_class x d n hn raw q _
    (relative_integral_closed x d n hn q a ha)

theorem absolute_integral_coboundary (q : ℕ) (a : SC01.OmegaF x d n hn (q+1))
    (ha : SC01.dFilled x d n hn (q+1) a = 0) :
    let integral : (AD06.absoluteAdmissible x d n hn).X (q+1) ⟶ complexCoeff :=
      SC22.absoluteIntegration x d n hn (q+1) a
    integral -
      (AD06.absoluteMap x d n hn).f (q+1) ≫ absoluteIntegralOrdinary x d n hn raw (q+1) a =
    (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫
      ((AD06.absoluteChainEquivalence x d n hn raw).homotopyHomInvId.symm.hom q (q+1) ≫
        integral) :=
  absolute_inverse_coboundary x d n hn raw complexCoeff q _
    (absolute_integral_closed x d n hn (q+1) a ha)

theorem relative_integral_coboundary (q : ℕ) (a : SC01.Erel x d n hn (q+1))
    (ha : SC01.dRel x d n hn (q+1) a = 0) :
    SC22.relativeIntegration x d n hn (q+1) a -
      (AD06.relativeMap x d n hn).f (q+1) ≫ relativeIntegralOrdinary x d n hn raw (q+1) a =
    (AD06.relativeAdmissible x d n hn).d (q+1) q ≫
      ((AD06.relativeChainEquivalence x d n hn raw).homotopyHomInvId.symm.hom q (q+1) ≫
        SC22.relativeIntegration x d n hn (q+1) a) :=
  relative_inverse_coboundary x d n hn raw complexCoeff q _
    (relative_integral_closed x d n hn (q+1) a ha)

theorem absolute_integral_zero (a : SC01.OmegaF x d n hn 0)
    (ha : SC01.dFilled x d n hn 0 a = 0) :
    SC22.absoluteIntegration x d n hn 0 a =
      (AD06.absoluteMap x d n hn).f 0 ≫ absoluteIntegralOrdinary x d n hn raw 0 a :=
  absolute_inverse_zero x d n hn raw complexCoeff _
    (absolute_integral_closed x d n hn 0 a ha)

theorem relative_integral_zero (a : SC01.Erel x d n hn 0)
    (ha : SC01.dRel x d n hn 0 a = 0) :
    SC22.relativeIntegration x d n hn 0 a =
      (AD06.relativeMap x d n hn).f 0 ≫ relativeIntegralOrdinary x d n hn raw 0 a :=
  relative_inverse_zero x d n hn raw complexCoeff _
    (relative_integral_closed x d n hn 0 a ha)

/-- The actual DR02 retraction is consumed after SC22 integration and
the full AD06 inverse, so it preserves the same ordinary representative. -/
theorem actualDR02_inverse_retraction (a : Global x d n hn) (q : ℕ) :
    relativeIntegralOrdinary x d n hn raw q
      ((DR02ActualAugmentationReceiver.P x d n hn raw
        (DR02ActualAugmentationReceiver.i x d n hn raw a)) q) =
      relativeIntegralOrdinary x d n hn raw q (a q) :=
  congrArg (fun b : Global x d n hn => relativeIntegralOrdinary x d n hn raw q (b q))
    ((actualDR02Data x d n hn raw).signedAugmentation.retraction a)

/-- The actual signed singleton component has exactly the original global
SC22 integral restricted to the original W({l}) simplicial pair. -/
theorem actualDR02_singleton_integral (a : Global x d n hn) (q : ℕ)
    (l : P023DR04Labels.Label x d n hn raw) :
    (SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn
      (W x d n hn raw {l})) rationalCoeff).f q ≫
        SC22.relativeIntegration x d n hn q (a q) =
    P023OriginalLocalIntegration.relative x d n hn (W x d n hn raw {l}) q
      ((DR02ActualAugmentationReceiver.i x d n hn raw a).val q {l}) := by
  rw [(actualDR02Data x d n hn raw).signedAugmentation.singleton a q l]
  exact P023OriginalLocalIntegration.relative_global x d n hn (W x d n hn raw {l}) q (a q)

/-- A chain restriction transports the displayed correction itself. -/
theorem restrict_coboundary {C D : ChainComplex (ModuleCat ℚ) ℕ} (j : C ⟶ D)
    (q : ℕ) (a b : D.X (q+1) ⟶ complexCoeff) (e : D.X q ⟶ complexCoeff)
    (h : a - b = D.d (q+1) q ≫ e) :
    j.f (q+1) ≫ a - j.f (q+1) ≫ b =
      C.d (q+1) q ≫ (j.f q ≫ e) := by
  rw [← Preadditive.comp_sub, h, ← Category.assoc, j.comm, Category.assoc]

/-- The actual DR02 singleton integral and the ordinary representative of
its global SC22 integral differ by the restriction of the very same AD06
cone correction. This joins the signed augmentation, global comparison,
and original W({l}) local quotient in one cochain equality. -/
theorem actualDR02_singleton_inverse_coboundary (a : Global x d n hn) (q : ℕ)
    (ha : SC01.dRel x d n hn (q+1) (a (q+1)) = 0)
    (l : P023DR04Labels.Label x d n hn raw) :
    P023OriginalLocalIntegration.relative x d n hn (W x d n hn raw {l}) (q+1)
        ((DR02ActualAugmentationReceiver.i x d n hn raw a).val (q+1) {l}) -
      (SSetPair.chainComplexMap (P023LocalIntegration.originalAdmissibleInclusion x d n hn
        (W x d n hn raw {l})) rationalCoeff).f (q+1) ≫
          ((SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCapOrdinary x d n hn
            (W x d n hn raw {l})) rationalCoeff).f (q+1) ≫
              relativeIntegralOrdinary x d n hn raw (q+1) (a (q+1))) =
    ((P023LocalIntegration.originalPair x d n hn (W x d n hn raw {l})).chainComplex
      rationalCoeff).d (q+1) q ≫
        ((SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn
          (W x d n hn raw {l})) rationalCoeff).f q ≫
            ((AD06.relativeChainEquivalence x d n hn raw).homotopyHomInvId.symm.hom q (q+1) ≫
              SC22.relativeIntegration x d n hn (q+1) (a (q+1)))) := by
  rw [← actualDR02_singleton_integral x d n hn raw a (q+1) l]
  unfold relativeIntegralOrdinary
  rw [← actual_relative_inverse_on_W x d n hn raw {l} complexCoeff (q+1)
    (SC22.relativeIntegration x d n hn (q+1) (a (q+1)))]
  exact restrict_coboundary
    (SSetPair.chainComplexMap (P023LocalIntegration.originalIntoCap x d n hn
      (W x d n hn raw {l})) rationalCoeff) q _ _ _
      (relative_integral_coboundary x d n hn raw q (a (q+1)) ha)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P022DR04Integration
