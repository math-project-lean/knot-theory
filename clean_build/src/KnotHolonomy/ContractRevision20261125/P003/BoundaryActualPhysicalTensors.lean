import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreSmoothness
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualCoreMatching
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPairOrderedCore
import KnotHolonomy.ContractRevision20261125.P003.BoundaryJetAtFamilyReadback

/-! The actual physical scalar and covector of the exact actual I01 pair
core, as the original CovariantSobolev degree-zero and degree-one tensors.
Initial contraction smoothness and full-chart matching use the already
proved physical reconstruction. No higher-jet premise is inserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPhysicalTensors
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open CovariantSobolev
open BoundaryI01Atlas BoundaryActualCore BoundaryActualCoreRecovery
open BoundaryActualCoreSmoothness BoundaryActualCoreMatching BoundaryActualMixedColour
open BoundaryActualPairOrderedCore BoundaryOrderedJetReadback

abbrev E3 := BoundaryI01Atlas.E3

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
variable {S : ASDSetup.Raw.{u} d n omega} {hS : S.GeometryConditions} {side : Bool}

def scalarTensor (u : Core S hS side) :
    Tensor (n := 3) (V := fun _ : Complement (ASDGeometry.endKnot (K := K) side) => HilbertSU2) 0 := by
  intro q
  exact ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 3) q)
    (physicalScalar u q)

def covectorTensor (u : Core S hS side) :
    Tensor (n := 3) (V := fun _ : Complement (ASDGeometry.endKnot (K := K) side) => HilbertSU2) 1 := by
  intro q
  exact ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) q) HilbertSU2 (0 : Fin 1)
    (physicalCovector u q)

@[simp] theorem scalarTensor_apply (u : Core S hS side)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (v : Fin 0 → TangentSpace (𝓡 3) q) :
    scalarTensor u q v = physicalScalar u q := rfl

@[simp] theorem covectorTensor_apply (u : Core S hS side)
    (q : Complement (ASDGeometry.endKnot (K := K) side)) (v : Fin 1 → TangentSpace (𝓡 3) q) :
    covectorTensor u q v = physicalCovector u q (v 0) := rfl

theorem scalarTensor_contraction_smooth (u : Core S hS side)
    (V : Set (Complement (ASDGeometry.endKnot (K := K) side)))
    (X : Fin 0 → VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side))) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (fun q => scalarTensor u q (fun j => X j q)) V :=
  (physicalScalar_smooth u).contMDiffOn

theorem covectorTensor_contraction_smooth (u : Core S hS side)
    (V : Set (Complement (ASDGeometry.endKnot (K := K) side)))
    (X : Fin 1 → VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (hX : ∀ j, SmoothVectorOn V (X j)) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (fun q => covectorTensor u q (fun j => X j q)) V :=
  (physicalCovector_evaluation_smooth u).comp_contMDiffOn (hX 0)

theorem full_scalarTensor_matching (u : Core S hS side) (c : Circle) (x : E3)
    (hx : x ∈ regularDomain S hS side c) (v : Fin 0 → E3) :
    (scalarCore S hS side u).val (.inl c) x v =
      colour S hS side c x (scalarTensor u (physicalPoint S side c x)
        (fun j => physicalTangent S side c x (v j))) :=
  full_scalar_matching u c x hx

theorem full_covectorTensor_matching (u : Core S hS side) (c : Circle) (x : E3)
    (hx : x ∈ regularDomain S hS side c) (v : Fin 1 → E3) :
    (covectorCore S hS side u).val (.inl c) x v =
      colour S hS side c x (covectorTensor u (physicalPoint S side c x)
        (fun j => physicalTangent S side c x (v j))) :=
  full_covector_matching u c x (v 0) hx

theorem regular_scalarTensor_matching (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x : E3)
    (hx : x ∈ (regularChart _ p).target) (v : Fin 0 → E3) :
    (scalarCore S hS side u).val (.inr p) x v =
      scalarTensor u ((regularChart _ p).symm x)
        (fun j => mfderiv 𝓘(ℝ,E3) (𝓡 3) (regularChart _ p).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v j))) :=
  (regular_scalar_matching u p x hx).symm

theorem regular_covectorTensor_matching (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (x : E3)
    (hx : x ∈ (regularChart _ p).target) (v : Fin 1 → E3) :
    (covectorCore S hS side u).val (.inr p) x v =
      covectorTensor u ((regularChart _ p).symm x)
        (fun j => mfderiv 𝓘(ℝ,E3) (𝓡 3) (regularChart _ p).symm x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (v j))) :=
  (regular_covector_matching u p x (v 0) hx).symm

#print axioms scalarTensor_contraction_smooth
#print axioms covectorTensor_contraction_smooth
#print axioms full_covectorTensor_matching

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPhysicalTensors
