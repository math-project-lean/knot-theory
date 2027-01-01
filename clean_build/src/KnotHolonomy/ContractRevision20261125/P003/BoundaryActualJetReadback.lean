import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPrimitiveReadback
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualPhysicalTensors
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetFamilies

/-!
All finite original scalar and tangential-covector jets of the same actual
I01 core. The exact original boundary connection, original metric and
CovariantSobolev.jetAt (with its own local tangent extensions) are read back
in every retained regular chart and every punctured full chart. The local
ordered tensors extend smoothly across the full axis by ActualJetFamilies.
All primitive interfaces are discharged by the same S/hS; there are no
additional geometric, jet, boundedness or integrability hypotheses.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetReadback
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets CovariantSobolev
open BoundaryI01Atlas BoundaryActualAtlas BoundaryActualCore BoundaryActualCoreRecovery
open BoundaryActualCoreMatching BoundaryActualMixedColour BoundaryActualConnection
open BoundaryLeviCivitaRegular BoundaryPhysicalTangentInverse
open BoundaryActualPhysicalTensors BoundaryActualPairOrderedCore BoundaryActualJetFamilies
open BoundaryActualPrimitiveReadback BoundaryOriginalJetRanks BoundaryJetAtFamilyReadback

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def scalarJetAt (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : Fin (tensorRank 0 k) → TangentSpace (𝓡 3) q) : HilbertSU2 :=
  jetAt HilbertSU2 (boundaryMetric S hS side) (originalConnection S side) (scalarTensor u) k q v

def covectorJetAt (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (k : ℕ)
    (q : Complement (ASDGeometry.endKnot (K := K) side))
    (v : Fin (tensorRank 1 k) → TangentSpace (𝓡 3) q) : HilbertSU2 :=
  jetAt HilbertSU2 (boundaryMetric S hS side) (originalConnection S side) (covectorTensor u) k q v

theorem full_scalarJet_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (c : Circle) (k : ℕ) (x : E3)
    (hx : x ∈ regularDomain S hS side c)
    (v : Fin (tensorRank 0 k) → TangentSpace (𝓡 3) (physicalPoint S side c x)) :
    colour S hS side c x (scalarJetAt S hS side u k (physicalPoint S side c x) v) =
      scalarJet S hS side u k (.inl c) x
        (fun j => rho S hS side c x (v (Fin.cast (tensorRank_eq_add 0 k).symm j))) := by
  apply original_jetAt_family_readback (boundaryMetric S hS side) (originalConnection S side)
    (scalarTensor u) (scalarCore S hS side u) (connection S hS side) (.inl c)
    (coefficient_smooth S hS side) (christoffel_smooth S hS side)
    (physicalPoint S side c) (rho S hS side c)
    (fun y => (colour S hS side c y).toContinuousLinearEquiv.toContinuousLinearMap)
    (regularDomain S hS side c) (full_primitive S hS side c)
  · intro V hV X hX
    exact scalarTensor_contraction_smooth u V X
  · intro y hy w
    exact (full_scalar_matching u c y hy).symm
  · exact hx

theorem full_covectorJet_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side) (c : Circle) (k : ℕ) (x : E3)
    (hx : x ∈ regularDomain S hS side c)
    (v : Fin (tensorRank 1 k) → TangentSpace (𝓡 3) (physicalPoint S side c x)) :
    colour S hS side c x (covectorJetAt S hS side u k (physicalPoint S side c x) v) =
      covectorJet S hS side u k (.inl c) x
        (fun j => rho S hS side c x (v (Fin.cast (tensorRank_eq_add 1 k).symm j))) := by
  apply original_jetAt_family_readback (boundaryMetric S hS side) (originalConnection S side)
    (covectorTensor u) (covectorCore S hS side u) (connection S hS side) (.inl c)
    (coefficient_smooth S hS side) (christoffel_smooth S hS side)
    (physicalPoint S side c) (rho S hS side c)
    (fun y => (colour S hS side c y).toContinuousLinearEquiv.toContinuousLinearMap)
    (regularDomain S hS side c) (full_primitive S hS side c)
  · intro V hV X hX
    exact covectorTensor_contraction_smooth u V X hX
  · intro y hy w
    change colour S hS side c y (physicalCovector u (physicalPoint S side c y) (w 0)) =
      (u.val (.inl c) y).2 (rho S hS side c y (w 0))
    rw [full_covector_matching u c y _ hy,physicalTangent_rho S hS side c y hy]
  · exact hx

theorem regular_scalarJet_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (k : ℕ) (x : E3)
    (hx : x ∈ (regularChart _ p).target)
    (v : Fin (tensorRank 0 k) → TangentSpace (𝓡 3) ((regularChart _ p).symm x)) :
    scalarJetAt S hS side u k ((regularChart _ p).symm x) v =
      scalarJet S hS side u k (.inr p) x
        (fun j => regularRho _ p x (v (Fin.cast (tensorRank_eq_add 0 k).symm j))) := by
  apply original_jetAt_family_readback (boundaryMetric S hS side) (originalConnection S side)
    (scalarTensor u) (scalarCore S hS side u) (connection S hS side) (.inr p)
    (coefficient_smooth S hS side) (christoffel_smooth S hS side)
    (regularChart _ p).symm (regularRho _ p) (fun _ => ContinuousLinearMap.id ℝ HilbertSU2)
    (regularChart _ p).target (regular_primitive S hS side p)
  · intro V hV X hX
    exact scalarTensor_contraction_smooth u V X
  · intro y hy w
    exact regular_scalar_matching u p y hy
  · exact hx

theorem regular_covectorJet_readback (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (u : Core S hS side)
    (p : Complement (ASDGeometry.endKnot (K := K) side)) (k : ℕ) (x : E3)
    (hx : x ∈ (regularChart _ p).target)
    (v : Fin (tensorRank 1 k) → TangentSpace (𝓡 3) ((regularChart _ p).symm x)) :
    covectorJetAt S hS side u k ((regularChart _ p).symm x) v =
      covectorJet S hS side u k (.inr p) x
        (fun j => regularRho _ p x (v (Fin.cast (tensorRank_eq_add 1 k).symm j))) := by
  apply original_jetAt_family_readback (boundaryMetric S hS side) (originalConnection S side)
    (covectorTensor u) (covectorCore S hS side u) (connection S hS side) (.inr p)
    (coefficient_smooth S hS side) (christoffel_smooth S hS side)
    (regularChart _ p).symm (regularRho _ p) (fun _ => ContinuousLinearMap.id ℝ HilbertSU2)
    (regularChart _ p).target (regular_primitive S hS side p)
  · intro V hV X hX
    exact covectorTensor_contraction_smooth u V X hX
  · intro y hy w
    have h := regular_covector_matching u p y (regularRho _ p y (w 0)) hy
    change physicalCovector u ((regularChart _ p).symm y)
      (BoundaryOriginalMetric.chartVelocity _ p y (regularRho _ p y (w 0))) = _ at h
    rw [chartVelocity_regularRho _ p y hy] at h
    exact h
  · exact hx

#print axioms full_scalarJet_readback
#print axioms full_covectorJet_readback
#print axioms regular_scalarJet_readback
#print axioms regular_covectorJet_readback

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualJetReadback
