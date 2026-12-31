import KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck
import KnotHolonomy.ProofExecution20261113.S4ActualFundamentalGeneratorSignedTensorLiftReassembled

noncomputable section

open Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped Manifold TensorProduct InnerProductSpace ContDiff
open private selectedSphereMove selectedGeneratorHasTheOriginalAngle from
  KnotHolonomy.ProofExecution20261113.OriginalObservedCountableAtlasTransportsItsSameSelectedSphereConnectionByTheDeck

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereLiftSuppliesItsActualTwistedSpinGenerator

universe u

def ExpectedWholeB2385 : Prop :=
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  let S4 := RoundS4CyclicGeometry.S4
  let F := ASDSectors.SU2Model
  ∀ (N : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ), 0 < ν →
    let G := Multiplicative (ZMod ν)
    let move : G → S4 → S4 := selectedSphereMove ν
    ∀ (move_one : ∀ p, move 1 p = p)
      (move_mul : ∀ g h p, move (h * g) p = move h (move g p))
      (lift : ∀ (g : G) (p : S4), N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move g p)),
      let totalLift := fun (g : G) (q : Bundle.TotalSpace F N.Fiber) =>
        Bundle.TotalSpace.mk' F (move g q.proj) (lift g q.proj q.snd)
      (∀ q, totalLift 1 q = q) →
      (∀ g h q, totalLift (h * g) q = totalLift h (totalLift g q)) →
      (∀ g : G, ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (totalLift g)) →
      letI action : MulAction G S4 :=
        { smul := move
          one_smul := move_one
          mul_smul := fun g h p => move_mul h g p }
      let A := fun (g : G) (p : S4) =>
        ((lift g p).toContinuousLinearEquiv.toContinuousLinearMap :
          N.Fiber p →L[ℂ] N.Fiber (g • p))
      let ATotal := fun (g : G) (q : Bundle.TotalSpace F N.Fiber) =>
        Bundle.TotalSpace.mk' F (g • q.proj) (A g q.proj q.snd)
      let γ : G := Multiplicative.ofAdd (1 : ZMod ν)
      let θ : ℝ := 2 * Real.pi / (ν : ℝ)
      let R := RoundS4CyclicGeometry.sphereRotate θ
      let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ)
      let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
        change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
        rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel,
          RoundS4CyclicGeometry.sphereRotate_zero]
      (∀ (g : G) (p : S4), g • p = move g p) ∧
      (∀ (g : G) (p : S4), A g p = (lift g p).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      (∀ g : G, ATotal g = totalLift g) ∧
      ATotal 1 = id ∧
      (∀ g h : G, ATotal (g * h) = ATotal g ∘ ATotal h) ∧
      (∀ (g : G) (p : S4) (x : N.Fiber p), ‖A g p x‖ = ‖x‖) ∧
      (∀ g : G, ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (ATotal g)) ∧
      ∃ (hBase : ∀ p : S4, γ • p = R p)
        (d : (p : S4) → N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (R p)),
        let D := fun q : Bundle.TotalSpace F N.Fiber =>
          Bundle.TotalSpace.mk' F (R q.proj) (d q.proj q.snd)
        let Dinv := fun q : Bundle.TotalSpace F N.Fiber =>
          Bundle.TotalSpace.mk' F (Rinv q.proj) ((d (Rinv q.proj)).symm ((hR q.proj).symm ▸ q.snd))
        (∀ (p : S4) (x : N.Fiber p), d p x = cast (congrArg N.Fiber (hBase p)) (A γ p x)) ∧
        D = ATotal γ ∧ Dinv = ATotal γ⁻¹ ∧ D^[ν] = id ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ D ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ Dinv ∧
        ∃ (P : (p : S4) →
             S4LocalTwistedCharts.TwistedPlus N p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedPlus N (R p))
          (M : (p : S4) →
             S4LocalTwistedCharts.TwistedMinus N p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedMinus N (R p)),
          (∀ (p : S4) (z : S4NativeSpinBundles.NativePlus p) (s : N.Fiber p),
            P p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p s) ∧
          (∀ (p : S4) (z : S4NativeSpinBundles.NativeMinus p) (s : N.Fiber p),
            M p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p s) ∧
          (let TP := fun z : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel
              (S4LocalTwistedCharts.TwistedPlus N) =>
              Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel (R z.proj) (P z.proj z.snd)
           (∀ z, TP^[ν] z = Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel z.proj (-z.snd)) ∧
           TP^[2 * ν] = id) ∧
          (let TM := fun z : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel
              (S4LocalTwistedCharts.TwistedMinus N) =>
              Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel (R z.proj) (M z.proj z.snd)
           (∀ z, TM^[ν] z = Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel z.proj (-z.snd)) ∧
           TM^[2 * ν] = id)

/-- The actual selected sphere lift supplies the literal cyclic input of the signed spin lift. -/
theorem the_original_selected_sphere_lift_supplies_its_actual_twisted_spin_generator :
    ExpectedWholeB2385.{u} := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  intro N ν hν G move move_one move_mul lift totalLift total_one total_mul total_smooth
    A ATotal γ θ R Rinv hR
  let S4 := RoundS4CyclicGeometry.S4
  let F := ASDSectors.SU2Model
  let _ : MulAction G S4 :=
    { smul := move
      one_smul := move_one
      mul_smul := fun g h p => move_mul h g p }
  have hAction (g : G) (p : S4) : g • p = move g p := rfl
  have hFiber (g : G) (p : S4) :
      A g p = (lift g p).toContinuousLinearEquiv.toContinuousLinearMap := rfl
  have hTotal (g : G) : ATotal g = totalLift g := rfl
  have hOne : ATotal 1 = id := funext total_one
  have hMul (g h : G) : ATotal (g * h) = ATotal g ∘ ATotal h :=
    funext (total_mul h g)
  have hNorm (g : G) (p : S4) (x : N.Fiber p) : ‖A g p x‖ = ‖x‖ :=
    (lift g p).norm_map x
  have hSmooth (g : G) :
      ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (ATotal g) :=
    total_smooth g
  have hBase (p : S4) : γ • p = R p :=
    congrFun (selectedGeneratorHasTheOriginalAngle ν hν) p
  refine ⟨hAction, hFiber, hTotal, hOne, hMul, hNorm, hSmooth, hBase, ?_⟩
  exact
    S4ActualFundamentalGeneratorSignedTensorLiftReassembled.actual_original_fundamental_cyclic_generator_supplies_signed_twisted_lift
      N ν hν A hOne hMul hNorm hSmooth hBase

end KnotHolonomy.ProofExecution20261113.OriginalSelectedSphereLiftSuppliesItsActualTwistedSpinGenerator
