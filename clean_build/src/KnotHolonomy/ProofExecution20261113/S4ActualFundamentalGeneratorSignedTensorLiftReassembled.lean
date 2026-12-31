import KnotHolonomy.ProofExecution20261113.S4SameFundamentalForwardSignedGenerator
import KnotHolonomy.ProofExecution20261113.S4SameFundamentalLiteralInverseGenerator
import Mathlib.Data.ZMod.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

open Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped Manifold TensorProduct InnerProductSpace ContDiff

namespace KnotHolonomy.ProofExecution20261113.S4ActualFundamentalGeneratorSignedTensorLiftReassembled

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  let message := s!"B596:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_acee3bd9fe07_B596_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B596" then
    IO.FS.withFile "B596_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  Lean.logInfo m!"{message}"

run_cmd recordBoundary "BEGIN"

set_option maxHeartbeats 100000 in
private theorem assemble_original_from_both_providers :
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
  let S4 := RoundS4CyclicGeometry.S4;
  let F := ASDSectors.SU2Model;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ), 0 < ν →
    let G := Multiplicative (ZMod ν);
    let γ : G := Multiplicative.ofAdd (1 : ZMod ν);
    let θ : ℝ := 2 * Real.pi / (ν : ℝ);
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
    let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
      change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
      rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero];
    ∀ [MulAction G S4]
      (A : (g : G) → (p : S4) → E.Fiber p →L[ℂ] E.Fiber (g • p)),
      let ATotal := fun (g : G) (z : Bundle.TotalSpace F E.Fiber) =>
        Bundle.TotalSpace.mk' F (g • z.proj) (A g z.proj z.snd);
      ATotal 1 = id →
      (∀ g h, ATotal (g * h) = ATotal g ∘ ATotal h) →
      (∀ (g : G) (p : S4) (x : E.Fiber p), ‖A g p x‖ = ‖x‖) →
      (∀ g : G,
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (ATotal g)) →
      ∀ (hBase : ∀ p : S4, γ • p = R p),
      (∃ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
        let D := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd);
        (∀ (p : S4) (x : E.Fiber p), d p x = cast (congrArg E.Fiber (hBase p)) (A γ p x)) ∧
        D = ATotal γ ∧ D^[ν] = id ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ D ∧
        (∃ (P : (p : S4) →
             S4LocalTwistedCharts.TwistedPlus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedPlus E (R p))
           (M : (p : S4) →
             S4LocalTwistedCharts.TwistedMinus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedMinus E (R p)),
           (∀ (p : S4) (z : S4NativeSpinBundles.NativePlus p) (s : E.Fiber p),
             P p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p s) ∧
           (∀ (p : S4) (z : S4NativeSpinBundles.NativeMinus p) (s : E.Fiber p),
             M p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p s) ∧
           (let TP := fun z : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) =>
             Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel (R z.proj) (P z.proj z.snd);
            (∀ z, TP^[ν] z = Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel z.proj (-z.snd)) ∧
            TP^[2 * ν] = id) ∧
           (let TM := fun z : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) =>
             Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel (R z.proj) (M z.proj z.snd);
            (∀ z, TM^[ν] z = Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel z.proj (-z.snd)) ∧
            TM^[2 * ν] = id))) →
      (∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
        let D := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd);
        let Dinv := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (Rinv z.proj) ((d (Rinv z.proj)).symm ((hR z.proj).symm ▸ z.snd));
        D = ATotal γ →
        Dinv = ATotal γ⁻¹ ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ Dinv) →
      ∃ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
        let D := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd);
        let Dinv := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (Rinv z.proj) ((d (Rinv z.proj)).symm ((hR z.proj).symm ▸ z.snd));
        (∀ (p : S4) (x : E.Fiber p), d p x = cast (congrArg E.Fiber (hBase p)) (A γ p x)) ∧
        D = ATotal γ ∧ Dinv = ATotal γ⁻¹ ∧ D^[ν] = id ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ D ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ Dinv ∧
        (∃ (P : (p : S4) →
             S4LocalTwistedCharts.TwistedPlus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedPlus E (R p))
           (M : (p : S4) →
             S4LocalTwistedCharts.TwistedMinus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedMinus E (R p)),
           (∀ (p : S4) (z : S4NativeSpinBundles.NativePlus p) (s : E.Fiber p),
             P p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p s) ∧
           (∀ (p : S4) (z : S4NativeSpinBundles.NativeMinus p) (s : E.Fiber p),
             M p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p s) ∧
           (let TP := fun z : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) =>
             Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel (R z.proj) (P z.proj z.snd);
            (∀ z, TP^[ν] z = Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel z.proj (-z.snd)) ∧
            TP^[2 * ν] = id) ∧
           (let TM := fun z : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) =>
             Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel (R z.proj) (M z.proj z.snd);
            (∀ z, TM^[ν] z = Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel z.proj (-z.snd)) ∧
            TM^[2 * ν] = id)) := by
  intro S4 F E ν hν G γ θ R Rinv _hR inst A ATotal hOne hMul hNorm hSmooth hBase
    hForward hReverse
  obtain ⟨d, hValue, hD, hPeriod, hDSmooth, hSigned⟩ := hForward
  obtain ⟨hInv, hISmooth⟩ := hReverse d hD
  exact ⟨d, hValue, hD, hInv, hPeriod, hDSmooth, hISmooth, hSigned⟩

run_cmd recordBoundary "ACTUAL_BOTH_PROVIDERS_ASSEMBLER"

run_cmd recordBoundary "EXACT_ORIGINAL_ASSEMBLY_BEGIN"

set_option linter.unusedTactic false in
set_option maxHeartbeats 260000 in
theorem actual_original_fundamental_cyclic_generator_supplies_signed_twisted_lift :
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
  let S4 := RoundS4CyclicGeometry.S4;
  let F := ASDSectors.SU2Model;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ), 0 < ν →
    let G := Multiplicative (ZMod ν);
    let γ : G := Multiplicative.ofAdd (1 : ZMod ν);
    let θ : ℝ := 2 * Real.pi / (ν : ℝ);
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
    let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
      change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
      rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero];
    ∀ [MulAction G S4]
      (A : (g : G) → (p : S4) → E.Fiber p →L[ℂ] E.Fiber (g • p)),
      let ATotal := fun (g : G) (z : Bundle.TotalSpace F E.Fiber) =>
        Bundle.TotalSpace.mk' F (g • z.proj) (A g z.proj z.snd);
      ATotal 1 = id →
      (∀ g h, ATotal (g * h) = ATotal g ∘ ATotal h) →
      (∀ (g : G) (p : S4) (x : E.Fiber p), ‖A g p x‖ = ‖x‖) →
      (∀ g : G,
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (ATotal g)) →
      ∀ (hBase : ∀ p : S4, γ • p = R p),
      ∃ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
        let D := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd);
        let Dinv := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (Rinv z.proj) ((d (Rinv z.proj)).symm ((hR z.proj).symm ▸ z.snd));
        (∀ (p : S4) (x : E.Fiber p), d p x = cast (congrArg E.Fiber (hBase p)) (A γ p x)) ∧
        D = ATotal γ ∧ Dinv = ATotal γ⁻¹ ∧ D^[ν] = id ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ D ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ Dinv ∧
        (∃ (P : (p : S4) →
             S4LocalTwistedCharts.TwistedPlus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedPlus E (R p))
           (M : (p : S4) →
             S4LocalTwistedCharts.TwistedMinus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedMinus E (R p)),
           (∀ (p : S4) (z : S4NativeSpinBundles.NativePlus p) (s : E.Fiber p),
             P p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p s) ∧
           (∀ (p : S4) (z : S4NativeSpinBundles.NativeMinus p) (s : E.Fiber p),
             M p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p s) ∧
           (let TP := fun z : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedPlus E) =>
             Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel (R z.proj) (P z.proj z.snd);
            (∀ z, TP^[ν] z = Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel z.proj (-z.snd)) ∧
            TP^[2 * ν] = id) ∧
           (let TM := fun z : Bundle.TotalSpace S4LocalTwistedCharts.TensorModel (S4LocalTwistedCharts.TwistedMinus E) =>
             Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel (R z.proj) (M z.proj z.snd);
            (∀ z, TM^[ν] z = Bundle.TotalSpace.mk' S4LocalTwistedCharts.TensorModel z.proj (-z.snd)) ∧
            TM^[2 * ν] = id)) := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  intro S4 F E ν hν G γ θ R Rinv _hR inst A ATotal hOne hMul hNorm hSmooth hBase
  have hForward :=
    S4SameFundamentalForwardSignedGenerator.same_original_fundamental_generator_gives_forward_and_signed_tensors
      E ν hν A hOne hMul hNorm hSmooth hBase
  run_tac Lean.logInfo m!"B596:ACTUAL_FORWARD_AND_SIGNED:NOT_PASS {← IO.monoMsNow}"
  refine assemble_original_from_both_providers E ν hν A hOne hMul hNorm hSmooth hBase hForward ?_
  intro d D Dinv hD
  exact S4SameFundamentalLiteralInverseGenerator.same_original_fundamental_fiber_isometry_has_literal_group_inverse_and_smoothness
    E ν hν A hOne hMul d hD (hSmooth γ⁻¹)

run_cmd recordBoundary "EXACT_ORIGINAL_ASSEMBLY_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualFundamentalGeneratorSignedTensorLiftReassembled
