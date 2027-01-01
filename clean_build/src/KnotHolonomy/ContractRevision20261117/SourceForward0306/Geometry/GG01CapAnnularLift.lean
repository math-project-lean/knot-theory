import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapFaceTopology
import KnotHolonomy.ContractRevision20261109.SourceCapLocalPositiveDeck
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceActualCapLocalNativeTube SourceActualCapLocalBaseRetraction
open SourceCapBranchedCarrier SourceCapBranchedTopology SourceActualCapCyclicCover
open SourceCapLocalCoverCharacter SourceCapLocalNativeLift SourceCapLocalNativeEquivalence
open SourceCapLocalPositiveDeck SourceActualCapPositiveDeck
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The entire actual punctured cap-cover neighborhood, not merely one
local inverse germ, read in the literal retained full cap/native carrier. -/
def actualCapAnnularFace (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : capLocalGlobalTubePreimage x d n p) : ActualCapNativeFace x d n p :=
  actualCapNativeFaceEquiv x d n p (capLocalNativePunctureInclude x d p
    ((capLocalNativeCoverHomeomorph x d n hn p).symm e))

theorem actualCapAnnularFace_cap (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : capLocalGlobalTubePreimage x d n p) :
    (actualCapAnnularFace x d n hn p e).val.1=capCoverInclusion x d n e.val := by
  unfold actualCapAnnularFace
  rw [actualCapNativeFace_puncture_readback]
  apply congrArg (capCoverInclusion x d n)
  exact congrArg Subtype.val ((capLocalNativeCoverHomeomorph x d n hn p).apply_symm_apply e)

theorem actualCapAnnularFace_projection (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : capLocalGlobalTubePreimage x d n p) :
    capBranchedProjection x d n (actualCapAnnularFace x d n hn p e).val.1=
      (capCyclicCoverProjection x d n e.val).val := by
  rw [actualCapAnnularFace_cap]
  rfl

def actualCapAnnularPositiveDeck (n : ℕ) (p : CapSurface x)
    (e : capLocalGlobalTubePreimage x d n p) : capLocalGlobalTubePreimage x d n p :=
  ⟨capPositiveDeck x d n e.val,by
    change capCyclicCoverProjection x d n (capPositiveDeck x d n e.val)∈capLocalNativePuncturedImage x d p
    rw [capPositiveDeck_projection]
    exact e.property⟩

/-- The actual inverse lift intertwines the SAME positive cap deck with
literal positive native rotation on the whole punctured local chart. -/
theorem actualCapAnnular_inverse_positiveDeck (n : ℕ) (hn : 0<n) (p : CapSurface x)
    (e : capLocalGlobalTubePreimage x d n p) :
    (capLocalNativeCoverHomeomorph x d n hn p).symm (actualCapAnnularPositiveDeck x d n p e)=
      capLocalPositiveDeckMap x d n p ((capLocalNativeCoverHomeomorph x d n hn p).symm e) := by
  apply (capLocalNativeCoverHomeomorph x d n hn p).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [capLocalNativeCoverHomeomorph_positiveDeck]
  exact congrArg (fun z : capLocalGlobalTubePreimage x d n p=>capPositiveDeck x d n z.val)
    ((capLocalNativeCoverHomeomorph x d n hn p).apply_symm_apply e).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapAnnularFace_cap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapAnnularFace_projection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualCapAnnular_inverse_positiveDeck
