import P029PairConnectingNaturality
import P029BoundaryConnecting
import P029BoundaryOrdinary

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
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

/-- Connecting of the actual ordinary singular pair, constructed directly
from its own boundary inclusion and relative chain cokernel. -/
def ordinaryConnecting (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (ordinaryBoundaryChains x d n hn)).homology q →ₗ[ℂ]
      (coefficientDualComplex ℂ complexCoeff (AD06.relativeOrdinary x d n hn)).homology (q+1) :=
  P029PairConnecting.categorical (TopPair.toSSetPair.obj (filledBoundaryPair x d n hn)) q

def admissibleCategoricalConnecting (q : ℕ) :
    (coefficientDualComplex ℂ complexCoeff (boundaryChains x d n hn)).homology q →ₗ[ℂ]
      (coefficientDualComplex ℂ complexCoeff (AD06.relativeAdmissible x d n hn)).homology (q+1) :=
  P029PairConnecting.categorical (filledSmoothBoundaryPair x d n hn) q

/-- The connecting naturality is the literal map of original pairs used by
AD06; no de Rham theorem enters this cochain-side equation. -/
theorem ordinaryConnecting_comparison (q : ℕ)
    (b : (coefficientDualComplex ℂ complexCoeff (ordinaryBoundaryChains x d n hn)).homology q) :
    (AD06.relativeComplexCohomologyIso x d n hn raw (q+1)).hom.hom
      (ordinaryConnecting x d n hn q b)=
    admissibleCategoricalConnecting x d n hn q ((ordinaryIso x d n hn raw q).hom.hom b) :=
  (P029PairConnecting.categorical_natural (filledSmoothBoundaryInclusion x d n hn) q b).symm

theorem admissibleCategoricalConnecting_apply (q : ℕ) (b : BoundaryCohomology x d n hn q) :
    admissibleCategoricalConnecting x d n hn q (admissibleEquiv x d n hn q b)=
      P029Ordinary.relativeAdmissibleEquiv x d n hn (q+1) (connecting x d n hn q b) :=
  P029PairConnecting.categorical_mk (filledSmoothBoundaryPair x d n hn) q b

/-- Boundary integration and the actual ordinary connecting map agree with
native smooth relative cohomology through the fixed AD06 inverse. -/
theorem ordinaryConnecting_boundaryH (q : ℕ) (b : HB x d n hn q) :
    ordinaryConnecting x d n hn q (ordinaryH x d n hn raw q b)=
      (AD06.relativeComplexCohomologyIso x d n hn raw (q+1)).inv.hom
        (P029Ordinary.relativeAdmissibleEquiv x d n hn (q+1)
          (connecting x d n hn q (integrationH x d n hn q b))) := by
  apply (AD06.relativeComplexCohomologyIso x d n hn raw (q+1)).toLinearEquiv.injective
  change (AD06.relativeComplexCohomologyIso x d n hn raw (q+1)).hom.hom
    (ordinaryConnecting x d n hn q (ordinaryH x d n hn raw q b))=_
  rw [ordinaryConnecting_comparison]
  have hb : (ordinaryIso x d n hn raw q).hom.hom (ordinaryH x d n hn raw q b)=
      admissibleEquiv x d n hn q (integrationH x d n hn q b) :=
    ConcreteCategory.congr_hom (ordinaryIso x d n hn raw q).inv_hom_id _
  rw [hb,admissibleCategoricalConnecting_apply]
  symm
  exact ConcreteCategory.congr_hom (AD06.relativeComplexCohomologyIso x d n hn raw (q+1)).inv_hom_id _

/-- Full concrete original connecting readback: a closed boundary form and
any actual filled extension give exactly the new global relative de Rham map
of the original class of d(extension). -/
theorem ordinaryConnecting_integrated_extension (q : ℕ) (b : Cycles (dBoundary x d n hn) q)
    (a : OmegaF x d n hn q) (ha : tangentialTrace x d n hn q a=b.val) :
    ordinaryConnecting x d n hn q (ordinaryH x d n hn raw q
      ((Boundaries (dBoundary x d n hn) (dBoundary_sq x d n hn) q).mkQ b)) =
    P029Ordinary.relativeH x d n hn raw (q+1)
      ((Boundaries (dRel x d n hn) (dRel_sq x d n hn) (q+1)).mkQ
        (extensionDerivative x d n hn q b a ha)) := by
  rw [ordinaryConnecting_boundaryH,connecting_integrated_extension]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P029Boundary
