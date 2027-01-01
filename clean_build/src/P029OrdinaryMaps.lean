import P029GlobalMaps
import P029CategoricalBridge

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
open SC01 SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k) := filledMods x d n hn
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

/-- SC01's quotient is identified with the actual coefficient dual homology. -/
def absoluteAdmissibleEquiv (q : ℕ) :
    P029Global.AbsoluteCohomology x d n hn q ≃ₗ[ℂ]
      (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn)).homology q :=
  P029Categorical.cohomologyEquiv
    (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn)) q

/-- The ordinary cohomology map is the actual SC22 integral followed by the
inverse of the fixed AD06 contravariant comparison. -/
def absoluteH (q : ℕ) : HF x d n hn q →ₗ[ℂ]
    (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)).homology q :=
  (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom.comp
    ((absoluteAdmissibleEquiv x d n hn q).toLinearMap.comp
      (P029Global.absoluteIntegrationH x d n hn q))

def absoluteRepresentative (q : ℕ) (a : OmegaF x d n hn q) :
    (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff :=
  P022DR04.absoluteOrdinaryRepresentative x d n hn raw complexCoeff q
    (P029Global.absoluteIntegralLinear x d n hn q a)

theorem absoluteIntegral_closed (q : ℕ) (a : OmegaF x d n hn q)
    (ha : dFilled x d n hn q a = 0) :
    (AD06.absoluteAdmissible x d n hn).d (q+1) q ≫
      P029Global.absoluteIntegralLinear x d n hn q a = 0 := by
  have h := LinearMap.congr_fun (P029Global.absolute_chain x d n hn q) a
  change P029Global.absoluteDifferential x d n hn q
    (P029Global.absoluteIntegralLinear x d n hn q a) =
      P029Global.absoluteIntegralLinear x d n hn (q+1) (dFilled x d n hn q a) at h
  rw [ha,map_zero] at h
  exact h

theorem absoluteRepresentative_closed (q : ℕ) (a : OmegaF x d n hn q)
    (ha : dFilled x d n hn q a = 0) :
    (AD06.absoluteOrdinary x d n hn).d (q+1) q ≫
      absoluteRepresentative x d n hn raw q a = 0 :=
  P022DR04.absoluteOrdinaryRepresentative_closed x d n hn raw complexCoeff q
    (P029Global.absoluteIntegralLinear x d n hn q a)
    (absoluteIntegral_closed x d n hn q a ha)

/-- Exact representative readback on the unchanged ordinary complex. -/
theorem absoluteH_mk (q : ℕ) (a : Cycles (dFilled x d n hn) q) :
    absoluteH x d n hn raw q ((Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) q).mkQ a) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)) q
        (absoluteRepresentative x d n hn raw q a.val)
        (absoluteRepresentative_closed x d n hn raw q a.val a.property) := by
  change (AD06.absoluteComplexCohomologyIso x d n hn raw q).inv.hom
    (P029Categorical.cohomologyEquiv
      (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn)) q
      (Submodule.Quotient.mk
        (⟨P029Global.absoluteIntegralLinear x d n hn q a.val,
          absoluteIntegral_closed x d n hn q a.val a.property⟩ :
          Cycles (P029Categorical.differential
            (coefficientDualComplex ℂ complexCoeff (AD06.absoluteAdmissible x d n hn))) q))) = _
  rw [P029Categorical.cohomologyEquiv_mk]
  exact P022DR04.absolute_complex_inverse_class x d n hn raw q
    (P029Global.absoluteIntegralLinear x d n hn q a.val)
    (absoluteIntegral_closed x d n hn q a.val a.property)

/-- SC01's quotient is identified with the actual coefficient dual homology. -/
def relativeAdmissibleEquiv (q : ℕ) :
    P029Global.RelativeCohomology x d n hn q ≃ₗ[ℂ]
      (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)).homology q :=
  P029Categorical.cohomologyEquiv
    (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)) q

/-- The ordinary cohomology map is the actual SC22 integral followed by the
inverse of the fixed AD06 contravariant comparison. -/
def relativeH (q : ℕ) : HRel x d n hn q →ₗ[ℂ]
    (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)).homology q :=
  (AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom.comp
    ((relativeAdmissibleEquiv x d n hn q).toLinearMap.comp
      (P029Global.relativeIntegrationH x d n hn q))

def relativeRepresentative (q : ℕ) (a : Erel x d n hn q) :
    (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff :=
  P022DR04.relativeOrdinaryRepresentative x d n hn raw complexCoeff q
    (P029Global.relativeIntegralLinear x d n hn q a)

theorem relativeIntegral_closed (q : ℕ) (a : Erel x d n hn q)
    (ha : dRel x d n hn q a = 0) :
    (AD06.relativeAdmissible x d n hn).d (q+1) q ≫
      P029Global.relativeIntegralLinear x d n hn q a = 0 := by
  have h := LinearMap.congr_fun (P029Global.relative_chain x d n hn q) a
  change P029Global.relativeDifferential x d n hn q
    (P029Global.relativeIntegralLinear x d n hn q a) =
      P029Global.relativeIntegralLinear x d n hn (q+1) (dRel x d n hn q a) at h
  rw [ha,map_zero] at h
  exact h

theorem relativeRepresentative_closed (q : ℕ) (a : Erel x d n hn q)
    (ha : dRel x d n hn q a = 0) :
    (AD06.relativeOrdinary x d n hn).d (q+1) q ≫
      relativeRepresentative x d n hn raw q a = 0 :=
  P022DR04.relativeOrdinaryRepresentative_closed x d n hn raw complexCoeff q
    (P029Global.relativeIntegralLinear x d n hn q a)
    (relativeIntegral_closed x d n hn q a ha)

/-- Exact representative readback on the unchanged ordinary complex. -/
theorem relativeH_mk (q : ℕ) (a : Cycles (dRel x d n hn) q) :
    relativeH x d n hn raw q ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) q).mkQ a) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)) q
        (relativeRepresentative x d n hn raw q a.val)
        (relativeRepresentative_closed x d n hn raw q a.val a.property) := by
  change (AD06.relativeComplexCohomologyIso x d n hn raw q).inv.hom
    (P029Categorical.cohomologyEquiv
      (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)) q
      (Submodule.Quotient.mk
        (⟨P029Global.relativeIntegralLinear x d n hn q a.val,
          relativeIntegral_closed x d n hn q a.val a.property⟩ :
          Cycles (P029Categorical.differential
            (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn))) q))) = _
  rw [P029Categorical.cohomologyEquiv_mk]
  exact P022DR04.relative_complex_inverse_class x d n hn raw q
    (P029Global.relativeIntegralLinear x d n hn q a.val)
    (relativeIntegral_closed x d n hn q a.val a.property)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
