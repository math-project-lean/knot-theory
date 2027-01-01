import P029OrdinaryMaps
import P029AugmentationComparison

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
open SC01 SC20Actual P022Homological P029FiniteFiltration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (OmegaF x d n hn k) := filledGroups x d n hn
local instance : ∀ k, Module ℂ (OmegaF x d n hn k) := filledMods x d n hn
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

/-- The fixed AD06 inverse, before any global de Rham isomorphism is used. -/
def absoluteInverseCochain (q : ℕ) :
    ((AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff) →ₗ[ℂ]
      ((AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff) :=
  P029Augmentation.pullback ((actualAD06Data x d n hn raw).absoluteChainEquivalence.inv) q

def absoluteRepresentativeLinear (q : ℕ) :
    OmegaF x d n hn q →ₗ[ℂ] ((AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff) :=
  (absoluteInverseCochain x d n hn raw q).comp (P029Global.absoluteIntegralLinear x d n hn q)

@[simp] theorem absoluteRepresentativeLinear_apply (q : ℕ) (a : OmegaF x d n hn q) :
    absoluteRepresentativeLinear x d n hn raw q a = absoluteRepresentative x d n hn raw q a := rfl

theorem absoluteInverseCochain_chain (q : ℕ)
    (a : (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff) :
    P029Augmentation.differential (AD06.absoluteOrdinary x d n hn) q
      (absoluteInverseCochain x d n hn raw q a) =
    absoluteInverseCochain x d n hn raw (q+1)
      (P029Global.absoluteDifferential x d n hn q a) :=
  P029Augmentation.pullback_chain ((actualAD06Data x d n hn raw).absoluteChainEquivalence.inv) q a

theorem absoluteRepresentativeLinear_chain (q : ℕ) (a : OmegaF x d n hn q) :
    P029Augmentation.differential (AD06.absoluteOrdinary x d n hn) q
      (absoluteRepresentativeLinear x d n hn raw q a) =
    absoluteRepresentativeLinear x d n hn raw (q+1) (dFilled x d n hn q a) := by
  change P029Augmentation.differential (AD06.absoluteOrdinary x d n hn) q
    (absoluteInverseCochain x d n hn raw q (P029Global.absoluteIntegralLinear x d n hn q a)) = _
  rw [absoluteInverseCochain_chain]
  exact congrArg (absoluteInverseCochain x d n hn raw (q+1))
    (LinearMap.congr_fun (P029Global.absolute_chain x d n hn q) a)

/-- All four representative conditions for the original AD06 inverse follow
from its actual homotopy equivalence, not from an assumed DR inverse. -/
theorem absoluteInverseCochain_comparison : ComparisonWitness
    (fun q => (AD06.absoluteAdmissible x d n hn).X q ⟶ complexCoeff)
    (fun q => (AD06.absoluteOrdinary x d n hn).X q ⟶ complexCoeff)
    (fun q => (P029Global.absoluteDifferential x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (AD06.absoluteOrdinary x d n hn) q).toAddMonoidHom)
    (fun q => (absoluteInverseCochain x d n hn raw q).toAddMonoidHom) :=
  P029Augmentation.comparison ((actualAD06Data x d n hn raw).absoluteChainEquivalence.inv)

/-- The fixed AD06 inverse, before any global de Rham isomorphism is used. -/
def relativeInverseCochain (q : ℕ) :
    ((AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff) →ₗ[ℂ]
      ((AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff) :=
  P029Augmentation.pullback ((actualAD06Data x d n hn raw).relativeChainEquivalence.inv) q

def relativeRepresentativeLinear (q : ℕ) :
    Erel x d n hn q →ₗ[ℂ] ((AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff) :=
  (relativeInverseCochain x d n hn raw q).comp (P029Global.relativeIntegralLinear x d n hn q)

@[simp] theorem relativeRepresentativeLinear_apply (q : ℕ) (a : Erel x d n hn q) :
    relativeRepresentativeLinear x d n hn raw q a = relativeRepresentative x d n hn raw q a := rfl

theorem relativeInverseCochain_chain (q : ℕ)
    (a : (AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff) :
    P029Augmentation.differential (AD06.relativeOrdinary x d n hn) q
      (relativeInverseCochain x d n hn raw q a) =
    relativeInverseCochain x d n hn raw (q+1)
      (P029Global.relativeDifferential x d n hn q a) :=
  P029Augmentation.pullback_chain ((actualAD06Data x d n hn raw).relativeChainEquivalence.inv) q a

theorem relativeRepresentativeLinear_chain (q : ℕ) (a : Erel x d n hn q) :
    P029Augmentation.differential (AD06.relativeOrdinary x d n hn) q
      (relativeRepresentativeLinear x d n hn raw q a) =
    relativeRepresentativeLinear x d n hn raw (q+1) (dRel x d n hn q a) := by
  change P029Augmentation.differential (AD06.relativeOrdinary x d n hn) q
    (relativeInverseCochain x d n hn raw q (P029Global.relativeIntegralLinear x d n hn q a)) = _
  rw [relativeInverseCochain_chain]
  exact congrArg (relativeInverseCochain x d n hn raw (q+1))
    (LinearMap.congr_fun (P029Global.relative_chain x d n hn q) a)

/-- All four representative conditions for the original AD06 inverse follow
from its actual homotopy equivalence, not from an assumed DR inverse. -/
theorem relativeInverseCochain_comparison : ComparisonWitness
    (fun q => (AD06.relativeAdmissible x d n hn).X q ⟶ complexCoeff)
    (fun q => (AD06.relativeOrdinary x d n hn).X q ⟶ complexCoeff)
    (fun q => (P029Global.relativeDifferential x d n hn q).toAddMonoidHom)
    (fun q => (P029Augmentation.differential (AD06.relativeOrdinary x d n hn) q).toAddMonoidHom)
    (fun q => (relativeInverseCochain x d n hn raw q).toAddMonoidHom) :=
  P029Augmentation.comparison ((actualAD06Data x d n hn raw).relativeChainEquivalence.inv)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Ordinary
