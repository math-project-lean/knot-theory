import ChartCartan036
import AxialTransport036
import EntryProved036
import OnlyCylinder036
import ExitProved036

/-!
# Section 3.6

The two geometric ends are instantiated here at the same spectral point,
disk, setup, orientation and abelian boundary as the original comparison.
The last theorem has exactly the source contract, at every universe level.
-/

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 500000

namespace Knot036

universe u

theorem cylinder_tests : Tail.CylinderTests.{u} := by
  intro _ x m _ _ d S hS hp hAb B
  exact ⟨Tail.entry_gate_proved x d (m+1) (Nat.succ_pos m) S hS 1 B hAb hp,
    Tail.exit_gate_proved x d m S hS 1 B hAb hp⟩

#print axioms cylinder_tests

end Knot036
