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

namespace KnotHolonomy.ProofExecution20261113.S4SameFundamentalForwardSignedGenerator

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  let message := s!"B592:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_be717a7deed8_B592_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B592" then
    IO.FS.withFile "B592_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  Lean.logInfo m!"{message}"

run_cmd recordBoundary "BEGIN"

private abbrev F := ASDSectors.SU2Model

private theorem generator_pow (n : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
  change n • (1 : ZMod n) = 0
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]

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

private theorem total_iterate_eq_pow {G : Type} [Monoid G] {X : Type u}
    (T : G → X → X) (hOne : T 1 = id)
    (hMul : ∀ g h, T (g * h) = T g ∘ T h) (g : G) (n : ℕ) :
    (T g)^[n] = T (g ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Function.iterate_zero] using hOne.symm
  | succ n ih => rw [Function.iterate_succ, ih, pow_succ, hMul]

run_cmd recordBoundary "GROUP_AND_ITERATES"

private theorem total_cast_mk {B : Type} {V : B → Type u}
    {p q : B} (h : p = q) (x : V p) :
    Bundle.TotalSpace.mk' F q (cast (congrArg V h) x) = Bundle.TotalSpace.mk' F p x := by
  cases h
  rfl

private def fiberCast {B : Type} (V : B → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    {p q : B} (h : p = q) : V p ≃ₗᵢ[ℂ] V q := by
  cases h
  exact LinearIsometryEquiv.refl ℂ (V p)

private theorem fiberCast_value {B : Type} (V : B → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    {p q : B} (h : p = q) (x : V p) :
    fiberCast V h x = cast (congrArg V h) x := by
  cases h
  rfl

run_cmd recordBoundary "DEPENDENT_FIBER_CAST"

private theorem actual_fiber_isometry {B : Type} (V : B → Type u)
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    (b R : B → B) (hb : Function.Injective b) (hBase : ∀ p, b p = R p)
    (a : (p : B) → V p →L[ℂ] V (b p)) (hNorm : ∀ p x, ‖a p x‖ = ‖x‖)
    (hOnto : Function.Surjective (fun z : Bundle.TotalSpace F V =>
      Bundle.TotalSpace.mk' F (b z.proj) (a z.proj z.snd))) :
    ∃ d : (p : B) → V p ≃ₗᵢ[ℂ] V (R p),
      (∀ p x, d p x = cast (congrArg V (hBase p)) (a p x)) ∧
      (fun z : Bundle.TotalSpace F V => Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd)) =
        (fun z : Bundle.TotalSpace F V => Bundle.TotalSpace.mk' F (b z.proj) (a z.proj z.snd)) := by
  let i (p : B) : V p →ₗᵢ[ℂ] V (R p) :=
    { toLinearMap := (fiberCast V (hBase p)).toLinearEquiv.toLinearMap.comp (a p).toLinearMap
      norm_map' := fun x => ((fiberCast V (hBase p)).norm_map (a p x)).trans (hNorm p x) }
  have hi (p : B) (x : V p) : i p x = cast (congrArg V (hBase p)) (a p x) :=
    fiberCast_value V (hBase p) (a p x)
  let T (z : Bundle.TotalSpace F V) := Bundle.TotalSpace.mk' F (b z.proj) (a z.proj z.snd)
  have hVal (z : Bundle.TotalSpace F V) :
      Bundle.TotalSpace.mk' F (R z.proj) (i z.proj z.snd) = T z := by
    rw [hi]
    exact total_cast_mk (hBase z.proj) (a z.proj z.snd)
  have hSurj (p : B) : Function.Surjective (i p) := by
    intro y
    obtain ⟨z, hz⟩ := hOnto (Bundle.TotalSpace.mk' F (R p) y)
    have hproj : b z.proj = R p := congrArg Bundle.TotalSpace.proj hz
    have hzproj : z.proj = p := hb (hproj.trans (hBase p).symm)
    let x : V p := cast (congrArg V hzproj) z.snd
    have hzx : Bundle.TotalSpace.mk' F p x = z := total_cast_mk hzproj z.snd
    have himage : Bundle.TotalSpace.mk' F (R p) (i p x) = Bundle.TotalSpace.mk' F (R p) y :=
      (hVal (Bundle.TotalSpace.mk' F p x)).trans ((congrArg T hzx).trans hz)
    exact ⟨x, Bundle.TotalSpace.mk_injective (R p) himage⟩
  let d (p : B) : V p ≃ₗᵢ[ℂ] V (R p) := LinearIsometryEquiv.ofSurjective (i p) (hSurj p)
  have hd (p : B) (x : V p) : d p x = i p x := by
    simp only [d, LinearIsometryEquiv.coe_ofSurjective]
  refine ⟨d, fun p x => (hd p x).trans (hi p x), ?_⟩
  funext z
  simp only [hd]
  exact hVal z

run_cmd recordBoundary "FIBER_ISOMETRY_AND_FORWARD"

private theorem actual_zmod_total_laws {X : Type u} (n : ℕ)
    (T : Multiplicative (ZMod n) → X → X) (hOne : T 1 = id)
    (hMul : ∀ g h, T (g * h) = T g ∘ T h) :
    let γ := Multiplicative.ofAdd (1 : ZMod n)
    Function.LeftInverse (T γ⁻¹) (T γ) ∧
    Function.RightInverse (T γ⁻¹) (T γ) ∧ (T γ)^[n] = id := by
  intro γ
  have hInv := total_mul_inverse T hOne hMul γ
  have hγ : γ ^ n = 1 := generator_pow n
  have hPower : (T γ)^[n] = id :=
    (total_iterate_eq_pow T hOne hMul γ n).trans ((congrArg T hγ).trans hOne)
  exact ⟨hInv.1, hInv.2, hPower⟩

run_cmd recordBoundary "ACTUAL_ZMOD_LAWS"

run_cmd recordBoundary "EXACT_FORWARD_AND_SIGNED_BEGIN"

set_option maxHeartbeats 210000 in
theorem same_original_fundamental_generator_gives_forward_and_signed_tensors :
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
  let S4 := RoundS4CyclicGeometry.S4;
  let F := ASDSectors.SU2Model;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ), 0 < ν →
    let G := Multiplicative (ZMod ν);
    let γ : G := Multiplicative.ofAdd (1 : ZMod ν);
    let θ : ℝ := 2 * Real.pi / (ν : ℝ);
    let R := RoundS4CyclicGeometry.sphereRotate θ;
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
            TM^[2 * ν] = id)) := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  intro S4 F E ν hν G γ θ R inst A ATotal hOne hMul hNorm hSmooth hBase
  have hLaws := actual_zmod_total_laws ν ATotal hOne hMul
  have hActionInjective : Function.Injective (fun p : RoundS4CyclicGeometry.S4 => γ • p) :=
    MulAction.injective γ
  obtain ⟨d, hValue, hForward⟩ :=
    actual_fiber_isometry E.Fiber (fun p : RoundS4CyclicGeometry.S4 => γ • p) R
      hActionInjective hBase (A γ) (hNorm γ) hLaws.2.1.surjective
  let D (z : Bundle.TotalSpace F E.Fiber) :=
    Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd)
  have hD : D = ATotal γ := hForward
  have hPeriod : D^[ν] = id := hD.symm ▸ hLaws.2.2
  have hSmoothD : ContMDiff ((𝓡 4).prod 𝓘(ℝ, F)) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ D :=
    hD.symm ▸ hSmooth γ
  run_tac Lean.logInfo m!"B592:EXACT_FORWARD_PERIOD_SMOOTH:NOT_PASS {← IO.monoMsNow}"
  refine ⟨d, hValue, hD, hPeriod, hSmoothD, ?_⟩
  exact S4OriginalSpinTwistedDeckPowers.original_spin_twisted_total_deck_has_signed_cyclic_powers
    E ν hν d hPeriod

run_cmd recordBoundary "EXACT_FORWARD_AND_SIGNED_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameFundamentalForwardSignedGenerator
