import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualRelative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01FilledRestrictionQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01DegreesInt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

structure SC01Data where
  ordinaryExact : ∀ k, (dOrdinary x d n hn (k+1)).comp (dOrdinary x d n hn k) = 0
  filledExact : ∀ k, (dFilled x d n hn (k+1)).comp (dFilled x d n hn k) = 0
  boundaryExact : ∀ k, (dBoundary x d n hn (k+1)).comp (dBoundary x d n hn k) = 0
  relativeExact : ∀ k, (dRel x d n hn (k+1)).comp (dRel x d n hn k) = 0
  ordinaryDegreeRange : ∀ j : ℤ, j < 0 ∨ 4 < j → Subsingleton (OrdinaryIntegerCarrier x d n hn j)
  nativeOrdinaryCarrier : ∀ k, ordinaryNativeSubmodule x d n hn k = OmegaO x d n hn k
  traceIsTangential : ∀ k (a : OmegaF x d n hn k),
    (tangentialTrace x d n hn k a).val = rawTangentialTrace x d n hn k a.val
  traceChain : ∀ k, (dBoundary x d n hn k).comp (tangentialTrace x d n hn k) =
    (tangentialTrace x d n hn (k+1)).comp (dFilled x d n hn k)
  relativeUnderlying : ∀ k (a : Erel x d n hn k),
    (dRel x d n hn k a).val = dFilled x d n hn k a.val
  restrictInteriorChain : ∀ k, (dOrdinary x d n hn k).comp (filledInteriorRestriction x d n hn k) =
    (filledInteriorRestriction x d n hn (k+1)).comp (dFilled x d n hn k)

def actualSC01Data : SC01Data x d n hn where
  ordinaryExact := ordinary_D_squared x d n hn
  filledExact := dFilled_sq x d n hn
  boundaryExact := dBoundary_sq x d n hn
  relativeExact := dRel_sq x d n hn
  ordinaryDegreeRange := ordinaryInteger_outside x d n hn
  nativeOrdinaryCarrier := ordinaryNativeSubmodule_eq x d n hn
  traceIsTangential := trace_val x d n hn
  traceChain := trace_chain x d n hn
  relativeUnderlying := dRel_underlying x d n hn
  restrictInteriorChain := filledInteriorRestriction_chain x d n hn

-- The quotient carriers and maps are canonical (they do not depend on a
-- selected proof of the recorded equations). Keeping their already elaborated
-- types here also avoids re-synthesizing the nested relative-cycle module.
def SC01Data.relativeToFilled (_ : SC01Data x d n hn) (k : ℕ) :=
  forgetRelative x d n hn k

def SC01Data.filledToBoundary (_ : SC01Data x d n hn) (k : ℕ) :=
  traceCohomology x d n hn k

def SC01Data.filledToOrdinary (_ : SC01Data x d n hn) (k : ℕ) :=
  filledRestrictionH x d n hn k

#print axioms SC01Data.relativeToFilled
#print axioms SC01Data.filledToBoundary
#print axioms SC01Data.filledToOrdinary
#print axioms actualSC01Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
