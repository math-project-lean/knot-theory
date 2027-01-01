import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetReadback
import KnotHolonomy.ContractRevision20261125.P003.BoundaryJetFrameEnergy
import KnotHolonomy.ContractRevision20261125.P003.BoundaryPhysicalFrameMetric

/-! Exact original ordered-jet coefficient energies, in the original smooth
patched-cone orthonormal frame, equal the smooth full-chart intrinsic energies.
Every finite derivative order uses the same actual S/hS metric and connection.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetEnergy
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets BoundaryI01Atlas BoundaryActualAtlas BoundaryActualCore
open BoundaryActualMixedColour BoundaryActualPrimitiveReadback BoundaryPhysicalTangentInverse
open BoundaryLeviCivitaRegular BoundaryActualPhysicalTensors BoundaryActualJetReadback
open BoundaryActualJetFamilies BoundaryJetFrameEnergy BoundaryPhysicalFrameMetric
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def scalarEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) : ℝ :=
  frameJetEnergy (boundaryMetric S hS side) (originalConnection S side)
    (scalarTensor u) k q (patchedConeFrame _ (n : ℝ) circle0 q)

def covectorEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) : ℝ :=
  frameJetEnergy (boundaryMetric S hS side) (originalConnection S side)
    (covectorTensor u) k q (patchedConeFrame _ (n : ℝ) circle0 q)

theorem full_scalarEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (c : Circle) (k : ℕ)
    (x : E3) (hx : x ∈ regularDomain S hS side c) :
    scalarEnergy S hS side circle0 u k (physicalPoint S side c x) =
      scalarJetEnergy S hS side u k (.inl c) x := by
  let frame := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (n : ℝ) circle0
    (physicalPoint S side c x)
  calc
    _ = orderedCoefficientEnergy (fun j => rho S hS side c x (frame j))
        (scalarJet S hS side u k (.inl c) x) :=
      frameJetEnergy_eq_ordered _ _ _ k _ frame (rho S hS side c x)
        (colour S hS side c x) _ (full_scalarJet_readback S hS side u c k x hx)
    _ = _ := orderedEnergy_eq_intrinsic_of_inverseGram (BoundaryActualMetric.metric S hS side) (.inl c) x _
      (full_frame_inverseGram S hS side circle0 c x hx) _

theorem full_covectorEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side) (c : Circle) (k : ℕ)
    (x : E3) (hx : x ∈ regularDomain S hS side c) :
    covectorEnergy S hS side circle0 u k (physicalPoint S side c x) =
      covectorJetEnergy S hS side u k (.inl c) x := by
  let frame := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (n : ℝ) circle0
    (physicalPoint S side c x)
  calc
    _ = orderedCoefficientEnergy (fun j => rho S hS side c x (frame j))
        (covectorJet S hS side u k (.inl c) x) :=
      frameJetEnergy_eq_ordered _ _ _ k _ frame (rho S hS side c x)
        (colour S hS side c x) _ (full_covectorJet_readback S hS side u c k x hx)
    _ = _ := orderedEnergy_eq_intrinsic_of_inverseGram (BoundaryActualMetric.metric S hS side) (.inl c) x _
      (full_frame_inverseGram S hS side circle0 c x hx) _

theorem regular_scalarEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (k : ℕ)
    (x : E3) (hx : x ∈ (regularChart _ p).target) :
    scalarEnergy S hS side circle0 u k ((regularChart _ p).symm x) =
      scalarJetEnergy S hS side u k (.inr p) x := by
  let frame := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (n : ℝ) circle0
    ((regularChart _ p).symm x)
  calc
    _ = orderedCoefficientEnergy (fun j => regularRho _ p x (frame j))
        (scalarJet S hS side u k (.inr p) x) :=
      frameJetEnergy_eq_ordered _ _ _ k _ frame (regularRho _ p x)
        (LinearIsometryEquiv.refl ℝ HilbertSU2) _
        (regular_scalarJet_readback S hS side u p k x hx)
    _ = _ := orderedEnergy_eq_intrinsic_of_inverseGram (BoundaryActualMetric.metric S hS side) (.inr p) x _
      (regular_frame_inverseGram S hS side circle0 p x hx) _

theorem regular_covectorEnergy (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (circle0 : Circle) (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (k : ℕ)
    (x : E3) (hx : x ∈ (regularChart _ p).target) :
    covectorEnergy S hS side circle0 u k ((regularChart _ p).symm x) =
      covectorJetEnergy S hS side u k (.inr p) x := by
  let frame := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (n : ℝ) circle0
    ((regularChart _ p).symm x)
  calc
    _ = orderedCoefficientEnergy (fun j => regularRho _ p x (frame j))
        (covectorJet S hS side u k (.inr p) x) :=
      frameJetEnergy_eq_ordered _ _ _ k _ frame (regularRho _ p x)
        (LinearIsometryEquiv.refl ℝ HilbertSU2) _
        (regular_covectorJet_readback S hS side u p k x hx)
    _ = _ := orderedEnergy_eq_intrinsic_of_inverseGram (BoundaryActualMetric.metric S hS side) (.inr p) x _
      (regular_frame_inverseGram S hS side circle0 p x hx) _

#print axioms full_scalarEnergy
#print axioms full_covectorEnergy
#print axioms regular_scalarEnergy
#print axioms regular_covectorEnergy
end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetEnergy
