import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck
import KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereLiftSuppliesItsActualTwistedSpinGenerator
import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSameActualTwistedSpinGeneratorWholeType

noncomputable section

open Manifold Bundle KnotHolonomy.FullContracts20261013
open scoped Manifold TensorProduct InnerProductSpace ContDiff

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

open private selectedSphereMove from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator

def ExpectedWholeB2413 : Prop :=
    letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
      PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
    let S4 := RoundS4CyclicGeometry.S4
    let F := ASDSectors.SU2Model
    ∀ (N : ASDSectors.NativeSU2Bundle.{0} S4) (ν : ℕ), 0 < ν →
      let G := Multiplicative (ZMod ν)
      let move : G → S4 → S4 := selectedSphereMove ν
      ∀ (_move_one : ∀ p, move 1 p = p)
        (_move_mul : ∀ g h p, move (h * g) p = move h (move g p))
        (lift : ∀ (g : G) (p : S4), N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move g p)),
        let totalLift := fun (g : G) (q : Bundle.TotalSpace F N.Fiber) =>
          Bundle.TotalSpace.mk' F (move g q.proj) (lift g q.proj q.snd)
        (∀ q, totalLift 1 q = q) →
        (∀ g h q, totalLift (h * g) q = totalLift h (totalLift g q)) →
        (∀ g : G, ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (totalLift g)) →
        SameSelectedTwistedSpinGeneratorResults N ν move lift

open OriginalSelectedSphereLiftSuppliesItsActualTwistedSpinGenerator
  (the_original_selected_sphere_lift_supplies_its_actual_twisted_spin_generator)

/-- The original cyclic sphere lift, with its given multiplication and smoothness laws,
has the signed twisted endpoint of the original atlas. -/
theorem the_actual_selected_sphere_lift_supplies_its_same_twisted_endpoint : ExpectedWholeB2413 := by
  delta ExpectedWholeB2413
  intro S4 F N ν hν G move hMoveOne hMoveMul lift totalLift hTotalOne hTotalMul hTotalSmooth
  exact ⟨hMoveOne, hMoveMul,
    the_original_selected_sphere_lift_supplies_its_actual_twisted_spin_generator.{0}
      N ν hν hMoveOne hMoveMul lift hTotalOne hTotalMul hTotalSmooth⟩


end KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasSuppliesItsSameActualTwistedSpinGenerator
