import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootLift

/-! Shrinking an actual full native chart to an open neighborhood invariant
under every normal rotation. Compactness of the original Circle preserves
openness and every original axis point. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRotationDomain
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SingularAnalysis.CompatibleCover ReferenceConnection
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open BoundaryNativeEndFullChart BoundaryLocalRootLift

def rotateNative (k : Circle) (p : fullEndSource) : fullEndSource :=
  ((p.1.1,normalRotation k p.1.2),p.2)

theorem rotateNative_joint_continuous :
    Continuous (fun p : fullEndSource × Circle => rotateNative p.2 p.1) := by
  have hz : Continuous (fun p : fullEndSource × Circle => p.1.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hr := normalRotation_contMDiff.continuous.comp (continuous_snd.prodMk hz)
  exact ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk hr).prodMk
    (continuous_snd.comp continuous_fst)

@[simp] theorem rotateNative_one (p : fullEndSource) : rotateNative 1 p = p := by
  simp only [rotateNative,normalRotation_one,Prod.eta]

theorem rotateNative_mul (k l : Circle) (p : fullEndSource) :
    rotateNative (k*l) p = rotateNative k (rotateNative l p) := by
  simp only [rotateNative,normalRotation_mul]

@[simp] theorem rotateNative_axis (k c : Circle) (t : Completion.PositiveTime) :
    rotateNative k ((c,(0:E2)),t) = ((c,(0:E2)),t) := by
  simp [rotateNative]

def rotationalDomain (U : Set fullEndSource) : Set fullEndSource :=
  {p | ∀ k : Circle, rotateNative k p ∈ U}

theorem rotationalDomain_isOpen {U : Set fullEndSource} (hU : IsOpen U) :
    IsOpen (rotationalDomain U) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h : ∀ᶠ q in 𝓝 p, ∀ k ∈ (univ : Set Circle), rotateNative k q ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro k _
    exact (rotateNative_joint_continuous.tendsto (p,k)).eventually (hU.mem_nhds (hp k))
  change ∀ᶠ q in 𝓝 p, ∀ k : Circle, rotateNative k q ∈ U
  simpa only [mem_univ,forall_const] using h

theorem axis_mem_rotationalDomain {U : Set fullEndSource} (c : Circle)
    (t : Completion.PositiveTime) (h : ((c,(0:E2)),t) ∈ U) :
    ((c,(0:E2)),t) ∈ rotationalDomain U := by
  intro k
  simpa only [rotateNative_axis] using h

theorem rotationalDomain_subset (U : Set fullEndSource) : rotationalDomain U ⊆ U := by
  intro p hp
  simpa only [rotateNative_one] using hp 1

theorem rotationalDomain_invariant (U : Set fullEndSource) (k : Circle)
    {p : fullEndSource} (hp : p ∈ rotationalDomain U) :
    rotateNative k p ∈ rotationalDomain U := by
  intro l
  rw [← rotateNative_mul]
  exact hp (l*k)

#print axioms rotationalDomain_isOpen
#print axioms rotationalDomain_invariant

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRotationDomain
