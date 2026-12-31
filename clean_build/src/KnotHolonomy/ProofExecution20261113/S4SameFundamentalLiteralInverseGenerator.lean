import KnotHolonomy.ProofExecution20261113.S4OriginalSpinTwistedDeckPowers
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

namespace KnotHolonomy.ProofExecution20261113.S4SameFundamentalLiteralInverseGenerator

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  let message := s!"B593:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a93840924163_B593_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B593" then
    IO.FS.withFile "B593_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  Lean.logInfo m!"{message}"

run_cmd recordBoundary "BEGIN"

private abbrev F := ASDSectors.SU2Model

private theorem total_mul_inverse {G : Type} [Group G] {X : Type u}
    (T : G → X → X) (hOne : T 1 = id)
    (hMul : ∀ g h, T (g * h) = T g ∘ T h) (g : G) :
    Function.LeftInverse (T g⁻¹) (T g) ∧ Function.RightInverse (T g⁻¹) (T g) := by
  constructor
  · intro z
    change (T g⁻¹ ∘ T g) z = z
    rw [← hMul, inv_mul_cancel, hOne, id_eq]
  · intro z
    change (T g ∘ T g⁻¹) z = z
    rw [← hMul, mul_inv_cancel, hOne, id_eq]

run_cmd recordBoundary "ACTUAL_GROUP_INVERSE"

private theorem same_right_inverse {X : Type u} {D I J : X → X}
    (hD : Function.Injective D) (hI : Function.RightInverse I D)
    (hJ : Function.RightInverse J D) : I = J := by
  funext z
  exact hD ((hI z).trans (hJ z).symm)

run_cmd recordBoundary "INVERSE_VALUE"

private theorem inverse_equals_group_action {X : Type u} (n : ℕ)
    (T : Multiplicative (ZMod n) → X → X) (hOne : T 1 = id)
    (hMul : ∀ g h, T (g * h) = T g ∘ T h)
    (D U : X → X) (hU : Function.RightInverse U D) :
    let γ := Multiplicative.ofAdd (1 : ZMod n)
    D = T γ → U = T γ⁻¹ := by
  intro γ hD
  subst D
  have hLaws := total_mul_inverse T hOne hMul γ
  exact same_right_inverse hLaws.1.injective hU hLaws.2

run_cmd recordBoundary "ABSTRACT_UNIQUE_INVERSE_DONE"

private theorem native_cancel_fiber (E : ASDSectors.NativeSU2Bundle.{u} RoundS4CyclicGeometry.S4)
    {p q b : RoundS4CyclicGeometry.S4} (h : q = b)
    (d : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber q) (z : E.Fiber b) :
    Bundle.TotalSpace.mk' ASDSectors.SU2Model q (d (d.symm (h.symm ▸ z))) =
      Bundle.TotalSpace.mk' ASDSectors.SU2Model b z := by
  cases h
  exact congrArg (Bundle.TotalSpace.mk' ASDSectors.SU2Model q) (d.apply_symm_apply z)

run_cmd recordBoundary "NATIVE_POINT_CANCEL_DONE"

set_option maxHeartbeats 75000 in
private theorem literal_native_right_inverse :
  let S4 := RoundS4CyclicGeometry.S4;
  let F := ASDSectors.SU2Model;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ), 0 < ν →
    let θ : ℝ := 2 * Real.pi / (ν : ℝ);
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
    let hR : ∀ p : S4, R (Rinv p) = p := fun p => by
      change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
      rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero];
      ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
        let D := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd);
        let Dinv := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (Rinv z.proj) ((d (Rinv z.proj)).symm ((hR z.proj).symm ▸ z.snd));

        Function.RightInverse Dinv D := by
  intro S4 F E ν _hν θ R Rinv hR d D Dinv z
  exact native_cancel_fiber E (hR z.proj) (d (Rinv z.proj)) z.snd

run_cmd recordBoundary "LITERAL_POINTWISE_RIGHT_INVERSE_DONE"

private theorem inverse_equality_and_smooth
    (E : ASDSectors.NativeSU2Bundle.{u} RoundS4CyclicGeometry.S4)
    (f g : Bundle.TotalSpace F E.Fiber → Bundle.TotalSpace F E.Fiber)
    (h : f = g)
    (hg : ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ g) :
    f = g ∧ ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ f := by
  subst f
  exact ⟨rfl, hg⟩

run_cmd recordBoundary "EXACT_NATIVE_SMOOTHNESS_TRANSFER"

set_option maxHeartbeats 110000 in
private theorem native_inverse_and_smooth_from_right :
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
      ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
        let D := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd);
        let Dinv := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (Rinv z.proj) ((d (Rinv z.proj)).symm ((hR z.proj).symm ▸ z.snd));
        D = ATotal γ →
        Function.RightInverse Dinv D →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (ATotal γ⁻¹) →
        Dinv = ATotal γ⁻¹ ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ Dinv := by
  intro S4 F E ν _hν G γ θ R Rinv _hR inst A ATotal hOne hMul d D Dinv hD hRight hSmooth
  exact inverse_equality_and_smooth E Dinv (ATotal γ⁻¹)
    (inverse_equals_group_action ν ATotal hOne hMul D Dinv hRight hD) hSmooth

run_cmd recordBoundary "NATIVE_INVERSE_AND_SMOOTH_FROM_RIGHT"

run_cmd recordBoundary "EXACT_LITERAL_INVERSE_AND_SMOOTHNESS_BEGIN"

set_option maxHeartbeats 140000 in
theorem same_original_fundamental_fiber_isometry_has_literal_group_inverse_and_smoothness :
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
      ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
        let D := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd);
        let Dinv := fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (Rinv z.proj) ((d (Rinv z.proj)).symm ((hR z.proj).symm ▸ z.snd));
        D = ATotal γ →
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (ATotal γ⁻¹) →
        Dinv = ATotal γ⁻¹ ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ Dinv := by
  intro S4 F E ν hν G γ θ R Rinv _hR inst A ATotal hOne hMul d D Dinv hD hSmooth
  exact native_inverse_and_smooth_from_right E ν hν A hOne hMul d hD
    (literal_native_right_inverse E ν hν d) hSmooth

run_cmd recordBoundary "EXACT_LITERAL_INVERSE_AND_SMOOTHNESS_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameFundamentalLiteralInverseGenerator
