import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ZeroExtensionSurjectivity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SupportedD
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC07
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def supportedRestrictionEquiv (k : ℕ) :
    filledCompact x d n hn k ≃ₗ[ℂ] OmegaC x d n hn k :=
  LinearEquiv.ofBijective (restrictSupported x d n hn k)
    ⟨restrictSupported_injective x d n hn k,restrictSupported_surjective x d n hn k⟩

def zeroExtendSupported (k : ℕ) : OmegaC x d n hn k →ₗ[ℂ] filledCompact x d n hn k :=
  (supportedRestrictionEquiv x d n hn k).symm.toLinearMap

def zeroExtendRelative (k : ℕ) : OmegaC x d n hn k →ₗ[ℂ] Erel x d n hn k :=
  (supportedToRelative x d n hn k).comp (zeroExtendSupported x d n hn k)

theorem restrict_zeroExtendSupported (k : ℕ) (a : OmegaC x d n hn k) :
    restrictSupported x d n hn k (zeroExtendSupported x d n hn k a) = a :=
  (supportedRestrictionEquiv x d n hn k).apply_symm_apply a

theorem zeroExtend_restrictSupported (k : ℕ) (a : filledCompact x d n hn k) :
    zeroExtendSupported x d n hn k (restrictSupported x d n hn k a) = a :=
  (supportedRestrictionEquiv x d n hn k).symm_apply_apply a

theorem zeroExtend_restrict_ordinary (k : ℕ) (a : OmegaC x d n hn k) :
    filledInteriorRestriction x d n hn k (zeroExtendRelative x d n hn k a).val = a.val :=
  congrArg Subtype.val (restrict_zeroExtendSupported x d n hn k a)

theorem zeroExtendSupported_chain (k : ℕ) :
    (dFilledCompact x d n hn k).comp (zeroExtendSupported x d n hn k) =
      (zeroExtendSupported x d n hn (k+1)).comp (dCompact x d n hn k) := by
  apply LinearMap.ext
  intro a
  apply restrictSupported_injective x d n hn (k+1)
  change restrictSupported x d n hn (k+1) (dFilledCompact x d n hn k (zeroExtendSupported x d n hn k a)) =
    restrictSupported x d n hn (k+1) (zeroExtendSupported x d n hn (k+1) (dCompact x d n hn k a))
  rw [restrict_zeroExtendSupported]
  exact (LinearMap.congr_fun (restrictSupported_chain x d n hn k).symm
    (zeroExtendSupported x d n hn k a)).trans
    (congrArg (dCompact x d n hn k) (restrict_zeroExtendSupported x d n hn k a))

theorem zeroExtendRelative_chain (k : ℕ) :
    (dRel x d n hn k).comp (zeroExtendRelative x d n hn k) =
      (zeroExtendRelative x d n hn (k+1)).comp (dCompact x d n hn k) := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact congrArg (fun z : filledCompact x d n hn (k+1) => z.val)
    (LinearMap.congr_fun (zeroExtendSupported_chain x d n hn k) a)

theorem zeroExtend_hasCompactInteriorBound (k : ℕ) (a : OmegaC x d n hn k) :
    supportedInside x d n hn k (zeroExtendRelative x d n hn k a).val :=
  (zeroExtendSupported x d n hn k a).property

#print axioms zeroExtendRelative_chain
#print axioms zeroExtend_restrict_ordinary
#print axioms zeroExtend_hasCompactInteriorBound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
