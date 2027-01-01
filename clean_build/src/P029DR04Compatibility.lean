import P029DeRhamEquiv
import P029OrdinaryForget
import P029OrdinaryDeck
import P029OrdinaryConnecting

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029DeRham
open SC01 SC20Actual P022Homological
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀q,AddCommGroup (OmegaF x d n hn q) := filledGroups x d n hn
local instance : ∀q,Module ℂ (OmegaF x d n hn q) := filledMods x d n hn
local instance : ∀q,AddCommGroup (OmegaB x d n hn q) := boundaryGroups x d n hn
local instance : ∀q,Module ℂ (OmegaB x d n hn q) := boundaryMods x d n hn
local instance : ∀q,AddCommGroup (Erel x d n hn q) := relativeGroups x d n hn
local instance : ∀q,Module ℂ (Erel x d n hn q) := relativeMods x d n hn

/-- The global equivalence uses the fixed ordinary representative of the
original SC22 integral, on every closed absolute form. -/
theorem absolute_mk (q : ℕ) (a : Cycles (dFilled x d n hn) q) :
    absolute x d n hn raw q ((Boundaries (dFilled x d n hn) (dFilled_sq x d n hn) q).mkQ a) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)) q
        (P029Ordinary.absoluteRepresentative x d n hn raw q a.val)
        (P029Ordinary.absoluteRepresentative_closed x d n hn raw q a.val a.property) :=
  P029Ordinary.absoluteH_mk x d n hn raw q a

theorem relative_mk (q : ℕ) (a : Cycles (dRel x d n hn) q) :
    relative x d n hn raw q ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) q).mkQ a) =
      cochainClass (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)) q
        (P029Ordinary.relativeRepresentative x d n hn raw q a.val)
        (P029Ordinary.relativeRepresentative_closed x d n hn raw q a.val a.property) :=
  P029Ordinary.relativeH_mk x d n hn raw q a

/-- Forget is the original SC01 inclusion and the original singular quotient. -/
theorem forget (q : ℕ) (a : HRel x d n hn q) :
    absolute x d n hn raw q (SC01.forgetRelative x d n hn q a) =
      P029Ordinary.ordinaryForgetH x d n hn q (relative x d n hn raw q a) :=
  P029Ordinary.relativeH_forget x d n hn raw q a

/-- The boundary square uses literal tangential trace and the same original
ordinary boundary inclusion as the absolute and relative AD06 comparison. -/
theorem boundary (q : ℕ) (a : HF x d n hn q) :
    P029Boundary.ordinaryH x d n hn raw q (traceCohomology x d n hn q a) =
      P029Boundary.ordinaryRestrictionH x d n hn q (absolute x d n hn raw q a) :=
  P029Boundary.ordinaryH_trace x d n hn raw q a

/-- The connecting class is determined by the actual ordinary pair's
connecting and the proved relative inverse. Its original smooth extension
formula is proved below, without any extension-surjectivity hypothesis. -/
def connecting (q : ℕ) : HB x d n hn q →ₗ[ℂ] HRel x d n hn (q+1) :=
  (relative x d n hn raw (q+1)).symm.toLinearMap.comp
    ((P029Boundary.ordinaryConnecting x d n hn q).comp
      (P029Boundary.ordinaryH x d n hn raw q))

theorem connecting_square (q : ℕ) (b : HB x d n hn q) :
    relative x d n hn raw (q+1) (connecting x d n hn raw q b) =
      P029Boundary.ordinaryConnecting x d n hn q (P029Boundary.ordinaryH x d n hn raw q b) :=
  (relative x d n hn raw (q+1)).apply_symm_apply _

/-- Every actual filled extension of a closed boundary form computes the
same connecting by the unchanged trace-kernel class of dFilled(extension). -/
theorem connecting_extension (q : ℕ) (b : Cycles (dBoundary x d n hn) q)
    (a : OmegaF x d n hn q) (ha : tangentialTrace x d n hn q a=b.val) :
    connecting x d n hn raw q
      ((Boundaries (dBoundary x d n hn) (dBoundary_sq x d n hn) q).mkQ b) =
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) (q+1)).mkQ
        (P029Boundary.extensionDerivative x d n hn q b a ha)) := by
  apply (relative x d n hn raw (q+1)).injective
  rw [connecting_square]
  exact P029Boundary.ordinaryConnecting_integrated_extension x d n hn raw q b a ha

/-- Positive geometric deck on the original absolute complex. -/
theorem absolute_deck (q : ℕ) (a : HF x d n hn q) :
    absolute x d n hn raw q (P029Compatibility.absolutePositiveFormH x d n hn q a) =
      P029Ordinary.absoluteOrdinaryPositiveH x d n hn q (absolute x d n hn raw q a) :=
  P029Ordinary.absoluteH_positive x d n hn raw q a

/-- Positive geometric deck on the original relative complex. -/
theorem relative_deck (q : ℕ) (a : HRel x d n hn q) :
    relative x d n hn raw q (P029Compatibility.relativePositiveFormH x d n hn q a) =
      P029SC28.ordinaryPositiveCohomology x d n hn q (relative x d n hn raw q a) :=
  P029Ordinary.relativeH_positive x d n hn raw q a

theorem absolute_inverse_deck (q : ℕ)
    (a : (coefficientDualComplex ℂ complexCoeff (AD06.absoluteOrdinary x d n hn)).homology q) :
    (absolute x d n hn raw q).symm (P029Ordinary.absoluteOrdinaryPositiveH x d n hn q a) =
      P029Compatibility.absolutePositiveFormH x d n hn q ((absolute x d n hn raw q).symm a) := by
  apply (absolute x d n hn raw q).injective
  rw [LinearEquiv.apply_symm_apply,absolute_deck,LinearEquiv.apply_symm_apply]

theorem relative_inverse_deck (q : ℕ)
    (a : (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)).homology q) :
    (relative x d n hn raw q).symm (P029SC28.ordinaryPositiveCohomology x d n hn q a) =
      P029Compatibility.relativePositiveFormH x d n hn q ((relative x d n hn raw q).symm a) := by
  apply (relative x d n hn raw q).injective
  rw [LinearEquiv.apply_symm_apply,relative_deck,LinearEquiv.apply_symm_apply]

theorem inverse_forget (q : ℕ)
    (a : (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)).homology q) :
    (absolute x d n hn raw q).symm (P029Ordinary.ordinaryForgetH x d n hn q a) =
      SC01.forgetRelative x d n hn q ((relative x d n hn raw q).symm a) := by
  apply (absolute x d n hn raw q).injective
  rw [LinearEquiv.apply_symm_apply,forget,LinearEquiv.apply_symm_apply]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029DeRham
