import KnotHolonomy.ProofExecution20261113.S4ExactTwistedDeckFiberIsometry

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalSpinTwistedDeckPowers

open Manifold Bundle KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofExecution20261113
open scoped Manifold TensorProduct InnerProductSpace

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B573:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ef7f68b2949d_B573_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B573" then
    IO.FS.withFile "B573_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def orbit {B : Type*} (R : B → B) (p : B) : ℕ → B
  | 0 => p
  | n + 1 => R (orbit R p n)

private def fiberPower {B : Type*} {V : B → Type*}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (R : B → B) (L : (p : B) → V p →ₗ[ℂ] V (R p)) (p : B) :
    (n : ℕ) → V p →ₗ[ℂ] V (orbit R p n)
  | 0 => LinearMap.id
  | n + 1 => (L (orbit R p n)).comp (fiberPower R L p n)

private def totalMap {B : Type*} {V : B → Type*}
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (F : Type*) (R : B → B) (L : (p : B) → V p →ₗ[ℂ] V (R p)) :
    Bundle.TotalSpace F V → Bundle.TotalSpace F V :=
  fun z => Bundle.TotalSpace.mk' F (E := V) (R z.proj) (L z.proj z.snd)

private theorem totalMap_iterate
    {B : Type*} {V : B → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (F : Type*) (R : B → B) (L : (p : B) → V p →ₗ[ℂ] V (R p))
    (p : B) (z : V p) (n : ℕ) :
    (totalMap F R L)^[n] (Bundle.TotalSpace.mk' F (E := V) p z) =
      Bundle.TotalSpace.mk' F (E := V) (orbit R p n) (fiberPower R L p n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private def castFiber {B : Type*} (V : B → Type*)
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    {p q : B} (h : p = q) : V p →ₗ[ℂ] V q := by
  subst q
  exact LinearMap.id

private theorem mk_castFiber {B : Type*} (F : Type*) (V : B → Type*)
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    {p q : B} (h : p = q) (x : V p) :
    Bundle.TotalSpace.mk' F (E := V) q (castFiber V h x) =
      Bundle.TotalSpace.mk' F (E := V) p x := by
  subst q
  rfl

private theorem castFiber_eq_of_mk_eq {B : Type*} (F : Type*) (V : B → Type*)
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    {p q : B} (h : p = q) {x : V p} {y : V q}
    (heq : Bundle.TotalSpace.mk' F (E := V) p x = Bundle.TotalSpace.mk' F (E := V) q y) :
    castFiber V h x = y := by
  subst q
  exact Bundle.TotalSpace.mk_inj.mp heq

section TensorCompositions

variable {B : Type*} {S V : B → Type*}
  [∀ p, AddCommGroup (S p)] [∀ p, Module ℂ (S p)]
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]

private theorem castFiber_tmul {p q : B} (h : p = q) (x : S p) (y : V p) :
    castFiber (fun b => S b ⊗[ℂ] V b) h (x ⊗ₜ[ℂ] y) =
      castFiber S h x ⊗ₜ[ℂ] castFiber V h y := by
  subst q
  rfl

private theorem fiberPower_tmul (R : B → B)
    (a : (p : B) → S p →ₗ[ℂ] S (R p)) (b : (p : B) → V p →ₗ[ℂ] V (R p))
    (Q : (p : B) → (S p ⊗[ℂ] V p) →ₗ[ℂ] (S (R p) ⊗[ℂ] V (R p)))
    (hQ : ∀ p (x : S p) (y : V p), Q p (x ⊗ₜ[ℂ] y) = a p x ⊗ₜ[ℂ] b p y)
    (p : B) (x : S p) (y : V p) (n : ℕ) :
    fiberPower R Q p n (x ⊗ₜ[ℂ] y) =
      fiberPower R a p n x ⊗ₜ[ℂ] fiberPower R b p n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Q (orbit R p n) (fiberPower R Q p n (x ⊗ₜ[ℂ] y)) =
      a (orbit R p n) (fiberPower R a p n x) ⊗ₜ[ℂ] b (orbit R p n) (fiberPower R b p n y)
    rw [ih, hQ]

private theorem tensor_total_signed_powers (FS FV FT : Type*) (R : B → B)
    (a : (p : B) → S p →ₗ[ℂ] S (R p)) (b : (p : B) → V p →ₗ[ℂ] V (R p))
    (Q : (p : B) → (S p ⊗[ℂ] V p) →ₗ[ℂ] (S (R p) ⊗[ℂ] V (R p)))
    (hQ : ∀ p (x : S p) (y : V p), Q p (x ⊗ₜ[ℂ] y) = a p x ⊗ₜ[ℂ] b p y)
    (ν : ℕ)
    (hSpin : ∀ p (x : S p), (totalMap FS R a)^[ν] (Bundle.TotalSpace.mk' FS (E := S) p x) =
      Bundle.TotalSpace.mk' FS (E := S) p (-x))
    (hFund : ∀ p (y : V p), (totalMap FV R b)^[ν] (Bundle.TotalSpace.mk' FV (E := V) p y) =
      Bundle.TotalSpace.mk' FV (E := V) p y) :
    (∀ z, (totalMap FT R Q)^[ν] z =
      Bundle.TotalSpace.mk' FT (E := fun p => S p ⊗[ℂ] V p) z.proj (-z.snd)) ∧
    (totalMap FT R Q)^[2 * ν] = id := by
  have hPow : ∀ z, (totalMap FT R Q)^[ν] z =
      Bundle.TotalSpace.mk' FT (E := fun p => S p ⊗[ℂ] V p) z.proj (-z.snd) := by
    rintro ⟨p, z⟩
    have hFundEndpoint (y : V p) :
        Bundle.TotalSpace.mk' FV (E := V) (orbit R p ν) (fiberPower R b p ν y) =
          Bundle.TotalSpace.mk' FV (E := V) p y :=
      (totalMap_iterate FV R b p y ν).symm.trans (hFund p y)
    have hp : orbit R p ν = p := congrArg Bundle.TotalSpace.proj (hFundEndpoint 0)
    have hA (x : S p) : castFiber S hp (fiberPower R a p ν x) = -x :=
      castFiber_eq_of_mk_eq FS S hp ((totalMap_iterate FS R a p x ν).symm.trans (hSpin p x))
    have hB (y : V p) : castFiber V hp (fiberPower R b p ν y) = y :=
      castFiber_eq_of_mk_eq FV V hp (hFundEndpoint y)
    have hLinear : (castFiber (fun p => S p ⊗[ℂ] V p) hp).comp (fiberPower R Q p ν) =
        -(LinearMap.id : (S p ⊗[ℂ] V p) →ₗ[ℂ] (S p ⊗[ℂ] V p)) := by
      apply TensorProduct.ext'
      intro x y
      change castFiber (fun b => S b ⊗[ℂ] V b) hp (fiberPower R Q p ν (x ⊗ₜ[ℂ] y)) =
        -(x ⊗ₜ[ℂ] y)
      rw [fiberPower_tmul R a b Q hQ, castFiber_tmul hp, hA x, hB y, TensorProduct.neg_tmul]
    change (totalMap FT R Q)^[ν] (Bundle.TotalSpace.mk' FT p z) =
      Bundle.TotalSpace.mk' FT p (-z)
    calc
      _ = Bundle.TotalSpace.mk' FT (orbit R p ν) (fiberPower R Q p ν z) :=
        totalMap_iterate FT R Q p z ν
      _ = Bundle.TotalSpace.mk' FT p
          (castFiber (fun b => S b ⊗[ℂ] V b) hp (fiberPower R Q p ν z)) :=
        (mk_castFiber FT (fun b => S b ⊗[ℂ] V b) hp _).symm
      _ = _ := congrArg (Bundle.TotalSpace.mk' FT p) (DFunLike.congr_fun hLinear z)
  refine ⟨hPow, ?_⟩
  funext z
  calc
    (totalMap FT R Q)^[2 * ν] z = (totalMap FT R Q)^[ν] ((totalMap FT R Q)^[ν] z) := by
      rw [two_mul, Function.iterate_add_apply]
    _ = (totalMap FT R Q)^[ν] (Bundle.TotalSpace.mk' FT z.proj (-z.snd)) :=
      congrArg (fun w => (totalMap FT R Q)^[ν] w) (hPow z)
    _ = Bundle.TotalSpace.mk' FT z.proj (-(-z.snd)) :=
      hPow (Bundle.TotalSpace.mk' FT z.proj (-z.snd))
    _ = id z := by cases z; simp

end TensorCompositions

run_cmd recordBoundary "ORIGINAL_ORDERED_TENSOR_POWERS"

private theorem additive_action_iterate {T : Type*} (L : ℝ → T → T)
    (hGroup : ∀ a b, L a ∘ L b = L (a + b)) (hZero : L 0 = id)
    (θ : ℝ) (n : ℕ) : (L θ)^[n] = L ((n : ℝ) * θ) := by
  induction n with
  | zero => simp only [Function.iterate_zero, Nat.cast_zero, zero_mul, hZero]
  | succ n ih =>
    funext z
    rw [Function.iterate_succ_apply', ih]
    have hAngle : θ + (n : ℝ) * θ = (n.succ : ℝ) * θ := by
      rw [Nat.cast_succ]
      ring
    exact (congrFun (hGroup θ ((n : ℝ) * θ)) z).trans
      (congrArg (fun a => L a z) hAngle)

private theorem plus_spin_two_pi
    (z : Bundle.TotalSpace S4NativeSpinBundles.H2 S4NativeSpinBundles.NativePlus) :
    S4NativeSpinLift.totalPlus (2 * Real.pi) z =
      Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 z.proj (-z.snd) := by
  apply (S4NativeSpinBundles.totalSpaceEquiv S4AmbientClifford.Pplus).injective
  apply Subtype.ext
  apply Prod.ext
  · exact (S4NativeSpinLift.base_periods z.proj).1
  · change (S4NativeSpinLift.liftPlus (2 * Real.pi) z.proj z.snd : S4NativeSpinBundles.H4) =
      -(z.snd : S4NativeSpinBundles.H4)
    exact (S4NativeSpinLift.fiber_central_signs.1 z.proj z.snd).1

private theorem minus_spin_two_pi
    (z : Bundle.TotalSpace S4NativeSpinBundles.H2 S4NativeSpinBundles.NativeMinus) :
    S4NativeSpinLift.totalMinus (2 * Real.pi) z =
      Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 z.proj (-z.snd) := by
  apply (S4NativeSpinBundles.totalSpaceEquiv S4AmbientClifford.Pminus).injective
  apply Subtype.ext
  apply Prod.ext
  · exact (S4NativeSpinLift.base_periods z.proj).1
  · change (S4NativeSpinLift.liftMinus (2 * Real.pi) z.proj z.snd : S4NativeSpinBundles.H4) =
      -(z.snd : S4NativeSpinBundles.H4)
    exact (S4NativeSpinLift.fiber_central_signs.2 z.proj z.snd).1

run_cmd recordBoundary "ORIGINAL_CENTRAL_SPIN_SIGN"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem original_spin_twisted_total_deck_has_signed_cyclic_powers :
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := RoundS4CyclicGeometry.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (ν : ℕ), 0 < ν →
  let θ : ℝ := 2 * Real.pi / (ν : ℝ);
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p)),
    let D := fun z : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
      Bundle.TotalSpace.mk' ASDSectors.SU2Model (R z.proj) (d z.proj z.snd);
    D^[ν] = id →
    ∃ (P : (p : S4) →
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
       TM^[2 * ν] = id) := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E ν hν d hD
  let θ : ℝ := 2 * Real.pi / (ν : ℝ)
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let D := fun z : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
    Bundle.TotalSpace.mk' ASDSectors.SU2Model (R z.proj) (d z.proj z.snd)
  have hνR : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hν)
  have hAngle : (ν : ℝ) * θ = 2 * Real.pi := by
    change (ν : ℝ) * (2 * Real.pi / (ν : ℝ)) = _
    field_simp
  classical
  have hSupplied (p : RoundS4CyclicGeometry.S4) :
      ∃ (P : S4LocalTwistedCharts.TwistedPlus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedPlus E (R p))
        (M : S4LocalTwistedCharts.TwistedMinus E p ≃ₗᵢ[ℂ] S4LocalTwistedCharts.TwistedMinus E (R p)),
        (∀ (z : S4NativeSpinBundles.NativePlus p) (s : E.Fiber p),
          P (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p s) ∧
        (∀ (z : S4NativeSpinBundles.NativeMinus p) (s : E.Fiber p),
          M (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p s) := by
    obtain ⟨P, M, hP, hM, _, _⟩ :=
      S4ExactTwistedDeckFiberIsometry.same_original_spin_and_fundamental_action_isometric_and_clifford
        E θ p (d p)
    exact ⟨P, M, hP, hM⟩
  choose P M hP hM using hSupplied
  have hPlusPower : (S4NativeSpinLift.totalPlus θ)^[ν] =
      S4NativeSpinLift.totalPlus (2 * Real.pi) := by
    rw [additive_action_iterate S4NativeSpinLift.totalPlus
      S4NativeSpinLift.total_group.1 S4NativeSpinLift.total_group.2.2.1, hAngle]
  have hMinusPower : (S4NativeSpinLift.totalMinus θ)^[ν] =
      S4NativeSpinLift.totalMinus (2 * Real.pi) := by
    rw [additive_action_iterate S4NativeSpinLift.totalMinus
      S4NativeSpinLift.total_group.2.1 S4NativeSpinLift.total_group.2.2.2, hAngle]
  have hFund (p : RoundS4CyclicGeometry.S4) (s : E.Fiber p) :
      D^[ν] (Bundle.TotalSpace.mk' ASDSectors.SU2Model p s) =
        Bundle.TotalSpace.mk' ASDSectors.SU2Model p s :=
    congrFun hD _
  refine ⟨P, M, hP, hM, ?_, ?_⟩
  · exact tensor_total_signed_powers (S := S4NativeSpinBundles.NativePlus) (V := E.Fiber)
      S4NativeSpinBundles.H2 ASDSectors.SU2Model S4LocalTwistedCharts.TensorModel R
      (S4NativeSpinLift.liftPlus θ) (fun p => (d p).toLinearEquiv.toLinearMap)
      (fun p => (P p).toLinearEquiv.toLinearMap) hP ν
      (fun p x => (congrFun hPlusPower (Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 p x)).trans
        (plus_spin_two_pi (Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 p x))) hFund
  · exact tensor_total_signed_powers (S := S4NativeSpinBundles.NativeMinus) (V := E.Fiber)
      S4NativeSpinBundles.H2 ASDSectors.SU2Model S4LocalTwistedCharts.TensorModel R
      (S4NativeSpinLift.liftMinus θ) (fun p => (d p).toLinearEquiv.toLinearMap)
      (fun p => (M p).toLinearEquiv.toLinearMap) hM ν
      (fun p x => (congrFun hMinusPower (Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 p x)).trans
        (minus_spin_two_pi (Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 p x))) hFund

run_cmd recordBoundary "ORIGINAL_BOTH_SIGNED_TOTAL_POWERS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalSpinTwistedDeckPowers
