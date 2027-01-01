import PhysicalIndexBalance

/-! All topology data allowed at the SOURCE endpoint have the same
three numbers. No selection of a convenient intersection form is needed. -/
noncomputable section
namespace Knot036.Numbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry EndpointIndexContracts
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalSourceEuler
open KnotHolonomy.ContractRevision20261027
open NativeActualArbitraryPairingConsequences NativeActualOriginalIntersectionInertia
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8192

variable {K : Representative} {d : ImmersedDisk K}

theorem topology_exists (d : ImmersedDisk K) :
    ∃ T : TopologyData d, T.Conditions := by
  have hex := NativeActualOriginalExceptionalPairingOutput.actualOriginalExceptionalPairingOutput
  obtain ⟨z,w,Q,s,hz,hw,hQ,_,hs,_⟩ := hex.2.2 K d
  exact ⟨⟨z,w,Q,s⟩,hz,hw,hQ,hs⟩

variable (T : TopologyData d) (ht : T.Conditions)
include ht

theorem euler_signature :
    (ExceptionalPairing.eulerCharacteristic d : ℝ) +
      (ExceptionalPairing.signature d T.pairing : ℝ) = 0 := by
  exact_mod_cast actualArbitraryRankEuler_add_signature d T.ambientCycle ht.1 T.pairing ht.2.2.1

theorem positive_rank : ExceptionalPairing.positiveIndex d T.pairing = 0 := by
  rw [actualArbitraryIntersectionForm_eq_original d T.ambientCycle ht.1 T.pairing ht.2.2.1]
  exact actualOriginalPositiveIndex d

theorem negative_definite (v : KnotHolonomy.Dots.Development.ImmersedCobordism.ActualDoublePoint d → ℝ)
    (hv : v ≠ 0) : ExceptionalPairing.realPairing d T.pairing v v < 0 := by
  rw [actualArbitraryIntersectionForm_eq_original d T.ambientCycle ht.1 T.pairing ht.2.2.1]
  exact actualOriginalRealPairing_neg_of_ne_zero d v hv

theorem self_intersection :
    ((T.pairing T.surface T.surface : ℤ) : ℝ) = -4 * (positiveDoublePointCount d : ℝ) := by
  have h := actualArbitrarySourceSelfIntersection d T.ambientCycle ht.1 T.sourceCycle ht.2.1
    T.pairing ht.2.2.1 T.surface ht.2.2.2
  rw [h]; push_cast; ring

def curvaturePart (w k c p : ℝ) : ℝ :=
  8 * k + 4 * (4*w - 1) * c - 16 * w * (1 - 2*w) * p

theorem closed_count (w k c b : ℝ) :
    IndexAccounting.closed w k c (T.pairing T.surface T.surface : ℝ)
      ((ExceptionalPairing.eulerCharacteristic d : ℝ) + 2)
      (ExceptionalPairing.signature d T.pairing : ℝ)
      ((TopologyData.surfaceEuler (d := d) : ℝ) + 1 + b) =
      curvaturePart w k c (positiveDoublePointCount d) + b - 2 := by
  unfold IndexAccounting.closed curvaturePart
  rw [self_intersection T ht, original_contract_surfaceEuler_zero, Int.cast_zero,
    add_right_comm (ExceptionalPairing.eulerCharacteristic d : ℝ) 2, euler_signature T ht]
  ring

theorem bulk_count {n : ℕ} {w : ℝ} (S : ASDSetup.Raw d n w) (k j : ℝ) :
    T.bulk S k (-j + 2 * w * (T.pairing T.surface T.surface : ℝ)) =
      curvaturePart w k (j/2) (positiveDoublePointCount d) := by
  unfold TopologyData.bulk curvaturePart
  rw [self_intersection T ht,original_contract_surfaceEuler_zero,Int.cast_zero,euler_signature T ht]
  ring

#print axioms topology_exists
#print axioms euler_signature
#print axioms positive_rank
#print axioms negative_definite
#print axioms self_intersection
#print axioms closed_count
#print axioms bulk_count
end Knot036.Numbers
end
