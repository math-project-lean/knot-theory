import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRotationDomain
import KnotHolonomy.ContractRevision20261125.P003.BoundaryBaseRotationDiffeomorph

/-! The original native cover with the original end-time coordinate, and
an open axis-containing domain invariant under every original normal rotation,
whose image under the original cover remains in the actual given chart. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryFullNativeCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SingularAnalysis.CompatibleCover SingularAnalysis.NormalCone SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open BoundaryNativeEndFullChart BoundaryNativeRotationDomain
open BoundaryActualNormalIsometry BoundaryBaseRotationDiffeomorph

def fullNativeCover (n : ℕ) (p : fullEndSource) : fullEndSource :=
  (tubeSourceCover n p.1,p.2)

theorem fullNativeCover_continuous (n : ℕ) : Continuous (fullNativeCover n) :=
  ((continuous_fst.comp continuous_fst).prodMk
    ((ASDGeometry.normalCoverMap_continuous n).comp
      (continuous_snd.comp continuous_fst))).prodMk continuous_snd

@[simp] theorem fullNativeCover_base (n : ℕ) (p : fullEndSource) :
    basePoint (fullNativeCover n p) = basePoint p := rfl

@[simp] theorem fullNativeCover_axis (n : ℕ) (b : normalBase) :
    fullNativeCover n (axisBasePoint b) = axisBasePoint b := by
  simp [fullNativeCover,axisBasePoint,tubeSourceCover,coverMap]

theorem fullNativeCover_rotate (n : ℕ) (k : Circle) (p : fullEndSource) :
    fullNativeCover n (rotateNative k p) = rotateNative (k^n) (fullNativeCover n p) := by
  simp only [fullNativeCover,rotateNative,tubeSourceCover,coverMap_rotation]

def coverRotationalDomain (n : ℕ) (W : Set fullEndSource) : Set fullEndSource :=
  rotationalDomain W ∩ fullNativeCover n ⁻¹' rotationalDomain W

theorem coverRotationalDomain_isOpen (n : ℕ) {W : Set fullEndSource} (hW : IsOpen W) :
    IsOpen (coverRotationalDomain n W) :=
  (rotationalDomain_isOpen hW).inter
    ((rotationalDomain_isOpen hW).preimage (fullNativeCover_continuous n))

theorem axis_mem_coverRotationalDomain (n : ℕ) {W : Set fullEndSource} (b : normalBase)
    (hb : axisBasePoint b ∈ W) : axisBasePoint b ∈ coverRotationalDomain n W := by
  have h := axis_mem_rotationalDomain b.1 b.2 hb
  refine ⟨h,?_⟩
  change fullNativeCover n (axisBasePoint b) ∈ rotationalDomain W
  rw [fullNativeCover_axis]
  exact h

theorem coverRotationalDomain_subset (n : ℕ) (W : Set fullEndSource) :
    coverRotationalDomain n W ⊆ W := fun _ hp => rotationalDomain_subset W hp.1

theorem coverRotationalDomain_cover (n : ℕ) (W : Set fullEndSource)
    {p : fullEndSource} (hp : p ∈ coverRotationalDomain n W) : fullNativeCover n p ∈ W :=
  rotationalDomain_subset W hp.2

theorem coverRotationalDomain_invariant (n : ℕ) (W : Set fullEndSource)
    (k : Circle) {p : fullEndSource} (hp : p ∈ coverRotationalDomain n W) :
    rotateNative k p ∈ coverRotationalDomain n W := by
  refine ⟨rotationalDomain_invariant W k hp.1,?_⟩
  change fullNativeCover n (rotateNative k p) ∈ rotationalDomain W
  rw [fullNativeCover_rotate]
  exact rotationalDomain_invariant W (k^n) hp.2

#print axioms coverRotationalDomain_isOpen
#print axioms coverRotationalDomain_invariant

end KnotHolonomy.ContractRevision20261125.P003.BoundaryFullNativeCover
