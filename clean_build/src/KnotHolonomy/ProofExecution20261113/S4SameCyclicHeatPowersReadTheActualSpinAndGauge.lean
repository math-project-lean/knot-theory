import KnotHolonomy.ProofExecution20261113.S4SameChiralDeckCoordinateHeatAction
import KnotHolonomy.ProofExecution20261113.S4SameCyclicSpectralDiagonalCharacter

noncomputable section
open Set Filter MeasureTheory Function Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameCyclicHeatPowersReadTheActualSpinAndGauge

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B752:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_FIBRE_COMPOSITIONS_BEGIN"

private def orbit {B : Type*} (R : B → B) (p : B) : ℕ → B
  | 0 => p
  | n + 1 => R (orbit R p n)

private theorem orbit_eq_iterate {B : Type*} (R : B → B) (p : B) (r : ℕ) :
    orbit R p r = (R^[r]) p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

private def fibreEvalPower {B : Type*} {F : B → Type*}
    (R : B → B) (f : ∀ p, F p → F (R p)) (p : B) : (r : ℕ) → F p → F (orbit R p r)
  | 0 => id
  | r + 1 => f (orbit R p r) ∘ fibreEvalPower R f p r

private def fibreIsoPower {B : Type*} {F : B → Type*}
    [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℂ (F p)]
    (R : B → B) (f : ∀ p, F p ≃ₗᵢ[ℂ] F (R p)) (p : B) : (r : ℕ) → F p ≃ₗᵢ[ℂ] F (orbit R p r)
  | 0 => LinearIsometryEquiv.refl ℂ (F p)
  | r + 1 => (fibreIsoPower R f p r).trans (f (orbit R p r))

private theorem fibreIsoPower_apply {B : Type*} {F : B → Type*}
    [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℂ (F p)]
    (R : B → B) (f : ∀ p, F p ≃ₗᵢ[ℂ] F (R p)) (p : B) (r : ℕ) (z : F p) :
    fibreIsoPower R f p r z = fibreEvalPower R (fun b w => f b w) p r z := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change f (orbit R p r) (fibreIsoPower R f p r z) =
      f (orbit R p r) (fibreEvalPower R (fun b w => f b w) p r z)
    rw [ih]

private def castPoint {B : Type*} (F : B → Type*) {p q : B} (h : p = q) (z : F p) : F q :=
  h ▸ z

private def castIso {B : Type*} (F : B → Type*)
    [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℂ (F p)]
    {p q : B} (h : p = q) : F p ≃ₗᵢ[ℂ] F q := by
  subst q
  exact LinearIsometryEquiv.refl ℂ (F p)

private theorem castIso_apply {B : Type*} (F : B → Type*)
    [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℂ (F p)]
    {p q : B} (h : p = q) (z : F p) : castIso F h z = castPoint F h z := by
  subst q
  rfl

private theorem pack_castPoint {B : Type*} (F : B → Type*) (F₀ : Type*)
    {p q : B} (h : p = q) (z : F p) :
    Bundle.TotalSpace.mk' F₀ q (castPoint F h z) = Bundle.TotalSpace.mk' F₀ p z := by
  subst q
  rfl

private theorem castPoint_of_pack_eq {B : Type*} (F : B → Type*) (F₀ : Type*)
    {p q : B} (h : p = q) (z : F p) (z' : F q)
    (eq : Bundle.TotalSpace.mk' F₀ p z = Bundle.TotalSpace.mk' F₀ q z') : castPoint F h z = z' := by
  subst q
  exact Bundle.TotalSpace.mk_inj.mp eq

private theorem read_castPoint {B C : Type*} {F : B → Type*} (read : ∀ p, F p → C)
    {p q : B} (h : p = q) (z : F p) : read q (castPoint F h z) = read p z := by
  subst q
  rfl

private def totalMap {B : Type*} {F : B → Type*} (F₀ : Type*)
    (R : B → B) (f : ∀ p, F p → F (R p)) : Bundle.TotalSpace F₀ F → Bundle.TotalSpace F₀ F :=
  fun z => Bundle.TotalSpace.mk' F₀ (R z.proj) (f z.proj z.snd)

private theorem total_iterate {B : Type*} {F : B → Type*} (F₀ : Type*)
    (R : B → B) (f : ∀ p, F p → F (R p)) (p : B) (z : F p) (r : ℕ) :
    (totalMap F₀ R f)^[r] (Bundle.TotalSpace.mk' F₀ p z) =
      Bundle.TotalSpace.mk' F₀ (orbit R p r) (fibreEvalPower R f p r z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private theorem transported_total_iterate {B : Type*} {F : B → Type*} (F₀ : Type*)
    [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℂ (F p)]
    (R : B → B) (f : ∀ p, F p ≃ₗᵢ[ℂ] F (R p)) (p : B) (z : F p) (r : ℕ)
    {endpoint : B} (h : orbit R p r = endpoint) :
    (totalMap F₀ R (fun b x => f b x))^[r] (Bundle.TotalSpace.mk' F₀ p z) =
      Bundle.TotalSpace.mk' F₀ endpoint ((fibreIsoPower R f p r).trans (castIso F h) z) := by
  change _ = Bundle.TotalSpace.mk' F₀ endpoint (castIso F h (fibreIsoPower R f p r z))
  rw [castIso_apply, fibreIsoPower_apply, pack_castPoint]
  exact total_iterate F₀ R (fun b x => f b x) p z r

private theorem fibre_at_endpoint_of_total_iterate {B : Type*} {F : B → Type*} (F₀ : Type*)
    (R endpoint : B → B) (f : ∀ p, F p → F (R p)) (g : ∀ p, F p → F (endpoint p))
    (p : B) (z : F p) (r : ℕ) (h : orbit R p r = endpoint p)
    (hTotal : (totalMap F₀ R f)^[r] = totalMap F₀ endpoint g) :
    castPoint F h (fibreEvalPower R f p r z) = g p z :=
  castPoint_of_pack_eq F F₀ h _ _ <|
    (total_iterate F₀ R f p z r).symm.trans (congrFun hTotal (Bundle.TotalSpace.mk' F₀ p z))

private theorem fibre_eval_pair {B : Type*} {F G V : B → Type*} (R : B → B)
    (a : ∀ p, F p → F (R p)) (b : ∀ p, G p → G (R p)) (f : ∀ p, V p → V (R p))
    (pair : ∀ p, F p → G p → V p)
    (h : ∀ p x y, f p (pair p x y) = pair (R p) (a p x) (b p y))
    (p : B) (x : F p) (y : G p) (r : ℕ) :
    fibreEvalPower R f p r (pair p x y) =
      pair (orbit R p r) (fibreEvalPower R a p r x) (fibreEvalPower R b p r y) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change f (orbit R p r) (fibreEvalPower R f p r (pair p x y)) = _
    rw [ih, h]
    rfl

private theorem castPoint_pair {B : Type*} {F G V : B → Type*}
    (pair : ∀ p, F p → G p → V p) {p q : B} (h : p = q) (x : F p) (y : G p) :
    castPoint V h (pair p x y) = pair q (castPoint F h x) (castPoint G h y) := by
  subst q
  rfl

private theorem transported_fibre_pair {B : Type*} {F G V : B → Type*}
    [∀ p, NormedAddCommGroup (G p)] [∀ p, NormedSpace ℂ (G p)]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    (R : B → B) (a : ∀ p, F p → F (R p))
    (b : ∀ p, G p ≃ₗᵢ[ℂ] G (R p)) (f : ∀ p, V p ≃ₗᵢ[ℂ] V (R p))
    (pair : ∀ p, F p → G p → V p)
    (h : ∀ p x y, f p (pair p x y) = pair (R p) (a p x) (b p y))
    (p : B) (x : F p) (y : G p) (r : ℕ) {endpoint : B} (he : orbit R p r = endpoint) :
    (fibreIsoPower R f p r).trans (castIso V he) (pair p x y) =
      pair endpoint (castPoint F he (fibreEvalPower R a p r x))
        ((fibreIsoPower R b p r).trans (castIso G he) y) := by
  change castIso V he (fibreIsoPower R f p r (pair p x y)) =
    pair endpoint (castPoint F he (fibreEvalPower R a p r x)) (castIso G he (fibreIsoPower R b p r y))
  rw [castIso_apply, castIso_apply, fibreIsoPower_apply, fibreIsoPower_apply,
    fibre_eval_pair R a (fun p y => b p y) (fun p z => f p z) pair h, castPoint_pair]

private theorem transported_fibre_read {B C : Type*} {F : B → Type*}
    [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℂ (F p)]
    (R : B → B) (f : ∀ p, F p ≃ₗᵢ[ℂ] F (R p)) (read : ∀ p, F p → C)
    (p : B) (r : ℕ) {endpoint : B} (he : orbit R p r = endpoint) (z : F p) :
    read endpoint ((fibreIsoPower R f p r).trans (castIso F he) z) =
      read (orbit R p r) (fibreEvalPower R (fun b x => f b x) p r z) := by
  change read endpoint (castIso F he (fibreIsoPower R f p r z)) = _
  rw [castIso_apply, fibreIsoPower_apply]
  exact read_castPoint read he _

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

run_cmd recordBoundary "TOTAL_AND_FIBRE_POWERS"

private theorem coordinate_powers_at_orbit
    {B C A : Type*} {P M : B → Type*} (R Rinv : B → B) (hInv : LeftInverse Rinv R)
    (plus : ∀ p, P p → P (R p)) (minus : ∀ p, M p → M (R p))
    (IP : ∀ p, P p → C) (IM : ∀ p, M p → C) (XP : ∀ p, C → P p) (XM : ∀ p, C → M p)
    (hXP : ∀ p z, XP p (IP p z) = z) (hXM : ∀ p z, XM p (IM p z) = z)
    (pack : C → C → A) (T : B → A → A) (Tpow : ℕ → B → A → A)
    (hT : ∀ p v w, T (R p) (pack v w) =
      pack (IP (R p) (plus p (XP p v))) (IM (R p) (minus p (XM p w))))
    (hZero : ∀ p z, Tpow 0 p z = z)
    (hRec : ∀ r p z, Tpow (r + 1) p z = T p (Tpow r (Rinv p) z)) :
    (∀ r p v w, Tpow r (orbit R p r) (pack (IP p v) (IM p w)) =
      pack (IP (orbit R p r) (fibreEvalPower R plus p r v))
        (IM (orbit R p r) (fibreEvalPower R minus p r w))) ∧
    (∀ r, 0 < r → ∀ p v w, Tpow r (orbit R p r) (pack v w) =
      pack (IP (orbit R p r) (fibreEvalPower R plus p r (XP p v)))
        (IM (orbit R p r) (fibreEvalPower R minus p r (XM p w)))) := by
  have hStep (r : ℕ) (p : B) (z : A) (x : P (orbit R p r)) (y : M (orbit R p r))
      (hz : Tpow r (orbit R p r) z = pack (IP (orbit R p r) x) (IM (orbit R p r) y)) :
      Tpow (r + 1) (orbit R p (r + 1)) z =
        pack (IP (orbit R p (r + 1)) (plus (orbit R p r) x))
          (IM (orbit R p (r + 1)) (minus (orbit R p r) y)) := by
    change Tpow (r + 1) (R (orbit R p r)) z = _
    rw [hRec, hInv (orbit R p r), hz, hT, hXP, hXM]
    rfl
  constructor
  · intro r p v w
    induction r with
    | zero => exact hZero p _
    | succ r ih => exact hStep r p _ _ _ ih
  · have hPositive (r : ℕ) (p : B) (v w : C) :
        Tpow (r + 1) (orbit R p (r + 1)) (pack v w) =
          pack (IP (orbit R p (r + 1)) (fibreEvalPower R plus p (r + 1) (XP p v)))
            (IM (orbit R p (r + 1)) (fibreEvalPower R minus p (r + 1) (XM p w))) := by
      induction r with
      | zero =>
        change Tpow 1 (R p) (pack v w) = _
        rw [hRec, hInv p, hZero]
        exact hT p v w
      | succ r ih => exact hStep (r + 1) p _ _ _ ih
    intro r hr
    cases r with
    | zero => exact (Nat.lt_irrefl 0 hr).elim
    | succ r => exact hPositive r

run_cmd recordBoundary "IMAGE_AND_POSITIVE_AMBIENT_COORDINATE_POWERS"

theorem the_same_original_cyclic_heat_action_has_its_actual_fibre_powers :
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
  let Fund := ASDSectors.SU2Model;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  ∀ (d : ∀ p : S4, E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (P : ∀ p : S4, VP p ≃ₗᵢ[ℂ] VP (R p))
    (M : ∀ p : S4, VM p ≃ₗᵢ[ℂ] VM (R p)),
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    ∀ (n : ℕ),
      let C := EuclideanSpace ℂ (Fin n);
      let V := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : ∀ p : S4, VP p →ₗᵢ[ℂ] C) (IM : ∀ p : S4, VM p →ₗᵢ[ℂ] C)
        (XP : ∀ p : S4, C →ₗ[ℂ] VP p) (XM : ∀ p : S4, C →ₗ[ℂ] VM p)
        (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] V),
        (∀ p z, XP p (IP p z) = z) →
        (∀ p z, XM p (IM p z) = z) →
        ∀ (T : S4 → V →L[ℂ] V) (Tpow : ℕ → S4 → V →L[ℂ] V),
          (∀ (p : S4) (v w : C),
            T (R p) (Xi (WithLp.toLp 2 (v,w))) =
              Xi (WithLp.toLp 2 (IP (R p) (P p (XP p v)), IM (R p) (M p (XM p w))))) →
          (∀ p : S4, Tpow 0 p = ContinuousLinearMap.id ℂ V) →
          (∀ (r : ℕ) (p : S4), Tpow (r + 1) p = (T p).comp (Tpow r (Rinv p))) →
          let D := fun z : Bundle.TotalSpace Fund E.Fiber =>
            Bundle.TotalSpace.mk' Fund (R z.proj) (d z.proj z.snd);
          let TP := fun z : Bundle.TotalSpace TensorModel VP =>
            Bundle.TotalSpace.mk' TensorModel (R z.proj) (P z.proj z.snd);
          let TM := fun z : Bundle.TotalSpace TensorModel VM =>
            Bundle.TotalSpace.mk' TensorModel (R z.proj) (M z.proj z.snd);
          ∀ r : ℕ,
            let ang := (r : ℝ) * θ;
            let Rr := RoundS4CyclicGeometry.sphereRotate ang;
            (∀ p : S4, (R^[r]) p = Rr p) ∧
            ∃ (dr : ∀ p : S4, E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Rr p))
              (Pr : ∀ p : S4, VP p ≃ₗᵢ[ℂ] VP (Rr p))
              (Mr : ∀ p : S4, VM p ≃ₗᵢ[ℂ] VM (Rr p)),
              (∀ (p : S4) (s : E.Fiber p),
                (D^[r]) (Bundle.TotalSpace.mk' Fund p s) =
                  Bundle.TotalSpace.mk' Fund (Rr p) (dr p s)) ∧
              (∀ (p : S4) (z : VP p),
                (TP^[r]) (Bundle.TotalSpace.mk' TensorModel p z) =
                  Bundle.TotalSpace.mk' TensorModel (Rr p) (Pr p z)) ∧
              (∀ (p : S4) (z : VM p),
                (TM^[r]) (Bundle.TotalSpace.mk' TensorModel p z) =
                  Bundle.TotalSpace.mk' TensorModel (Rr p) (Mr p z)) ∧
              (∀ (p : S4) (z : NativePlus p) (s : E.Fiber p),
                Pr p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus ang p z ⊗ₜ[ℂ] dr p s) ∧
              (∀ (p : S4) (z : NativeMinus p) (s : E.Fiber p),
                Mr p (z ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus ang p z ⊗ₜ[ℂ] dr p s) ∧
              (∀ (p : S4) (v : VP p) (w : VM p),
                Tpow r (Rr p) (Xi (WithLp.toLp 2 (IP p v, IM p w))) =
                  Xi (WithLp.toLp 2 (IP (Rr p) (Pr p v), IM (Rr p) (Mr p w)))) ∧
              (0 < r → ∀ (p : S4) (v w : C),
                Tpow r (Rr p) (Xi (WithLp.toLp 2 (v,w))) =
                  Xi (WithLp.toLp 2 (IP (Rr p) (Pr p (XP p v)), IM (Rr p) (Mr p (XM p w))))) := by
  intro S4 E θ R Rinv Fund VP VM d P M hP hM n C V IP IM XP XM Xi hXP hXM T Tpow hT hZero hRec D TP TM r ang Rr
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  have hBase (p : S4) : (R^[r]) p = Rr p := RoundS4CyclicGeometry.sphereRotate_iterate θ r p
  let atEndpoint (p : S4) : orbit R p r = Rr p := (orbit_eq_iterate R p r).trans (hBase p)
  let dr (p : S4) : E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (Rr p) :=
    (fibreIsoPower R d p r).trans (castIso E.Fiber (atEndpoint p))
  let Pr (p : S4) : VP p ≃ₗᵢ[ℂ] VP (Rr p) := by
    let power : VP p ≃ₗᵢ[ℂ] VP (orbit R p r) :=
      fibreIsoPower (F := VP) R P p r
    let cast : VP (orbit R p r) ≃ₗᵢ[ℂ] VP (Rr p) :=
      castIso VP (atEndpoint p)
    exact power.trans cast
  let Mr (p : S4) : VM p ≃ₗᵢ[ℂ] VM (Rr p) := by
    let power : VM p ≃ₗᵢ[ℂ] VM (orbit R p r) :=
      fibreIsoPower (F := VM) R M p r
    let cast : VM (orbit R p r) ≃ₗᵢ[ℂ] VM (Rr p) :=
      castIso VM (atEndpoint p)
    exact power.trans cast
  let lp (p : S4) (z : NativePlus p) : NativePlus (R p) := S4NativeSpinLift.liftPlus θ p z
  let lm (p : S4) (z : NativeMinus p) : NativeMinus (R p) := S4NativeSpinLift.liftMinus θ p z
  let lpr (p : S4) (z : NativePlus p) : NativePlus (Rr p) := S4NativeSpinLift.liftPlus ang p z
  let lmr (p : S4) (z : NativeMinus p) : NativeMinus (Rr p) := S4NativeSpinLift.liftMinus ang p z
  have hPlusTotal : (totalMap S4NativeSpinBundles.H2 R lp)^[r] = totalMap S4NativeSpinBundles.H2 Rr lpr :=
    additive_action_iterate S4NativeSpinLift.totalPlus S4NativeSpinLift.total_group.1
      S4NativeSpinLift.total_group.2.2.1 θ r
  have hMinusTotal : (totalMap S4NativeSpinBundles.H2 R lm)^[r] = totalMap S4NativeSpinBundles.H2 Rr lmr :=
    additive_action_iterate S4NativeSpinLift.totalMinus S4NativeSpinLift.total_group.2.1
      S4NativeSpinLift.total_group.2.2.2 θ r
  have readSpinPlus (p : S4) (z : NativePlus p) :
      castPoint NativePlus (atEndpoint p) (fibreEvalPower R lp p r z) = lpr p z :=
    fibre_at_endpoint_of_total_iterate S4NativeSpinBundles.H2 R Rr lp lpr p z r (atEndpoint p) hPlusTotal
  have readSpinMinus (p : S4) (z : NativeMinus p) :
      castPoint NativeMinus (atEndpoint p) (fibreEvalPower R lm p r z) = lmr p z :=
    fibre_at_endpoint_of_total_iterate S4NativeSpinBundles.H2 R Rr lm lmr p z r (atEndpoint p) hMinusTotal
  have hInv : LeftInverse Rinv R := by
    intro p
    change RoundS4CyclicGeometry.sphereRotate (-θ) (RoundS4CyclicGeometry.sphereRotate θ p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add, neg_add_cancel, RoundS4CyclicGeometry.sphereRotate_zero]
  let pack (v w : C) : V := Xi (WithLp.toLp 2 (v,w))
  have hCoordinates := coordinate_powers_at_orbit R Rinv hInv
    (fun p z => P p z) (fun p z => M p z) (fun p z => IP p z) (fun p z => IM p z)
    (fun p z => XP p z) (fun p z => XM p z) hXP hXM pack (fun p z => T p z) (fun n p z => Tpow n p z)
    hT (fun p z => DFunLike.congr_fun (hZero p) z)
    (fun k p z => DFunLike.congr_fun (hRec k p) z)
  have readPlus (p : S4) (z : VP p) : IP (Rr p) (Pr p z) =
      IP (orbit R p r) (fibreEvalPower R (fun q v => P q v) p r z) :=
    transported_fibre_read R P (fun q v => IP q v) p r (atEndpoint p) z
  have readMinus (p : S4) (z : VM p) : IM (Rr p) (Mr p z) =
      IM (orbit R p r) (fibreEvalPower R (fun q v => M q v) p r z) :=
    transported_fibre_read R M (fun q v => IM q v) p r (atEndpoint p) z
  refine ⟨hBase, dr, Pr, Mr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x
    exact transported_total_iterate Fund R d p x r (atEndpoint p)
  · intro p z
    exact transported_total_iterate TensorModel R P p z r (atEndpoint p)
  · intro p z
    exact transported_total_iterate TensorModel R M p z r (atEndpoint p)
  · intro p z x
    calc
      Pr p (z ⊗ₜ[ℂ] x) =
          castPoint NativePlus (atEndpoint p) (fibreEvalPower R lp p r z) ⊗ₜ[ℂ] dr p x :=
        transported_fibre_pair R lp d P (fun _ v w => v ⊗ₜ[ℂ] w) hP p z x r (atEndpoint p)
      _ = _ := congrArg (fun y => y ⊗ₜ[ℂ] dr p x) (readSpinPlus p z)
  · intro p z x
    calc
      Mr p (z ⊗ₜ[ℂ] x) =
          castPoint NativeMinus (atEndpoint p) (fibreEvalPower R lm p r z) ⊗ₜ[ℂ] dr p x :=
        transported_fibre_pair R lm d M (fun _ v w => v ⊗ₜ[ℂ] w) hM p z x r (atEndpoint p)
      _ = _ := congrArg (fun y => y ⊗ₜ[ℂ] dr p x) (readSpinMinus p z)
  · intro p v w
    change Tpow r (Rr p) (pack (IP p v) (IM p w)) = pack (IP (Rr p) (Pr p v)) (IM (Rr p) (Mr p w))
    rw [readPlus p v, readMinus p w, ← atEndpoint p]
    exact hCoordinates.1 r p v w
  · intro hr p v w
    change Tpow r (Rr p) (pack v w) = pack (IP (Rr p) (Pr p (XP p v))) (IM (Rr p) (Mr p (XM p w)))
    rw [readPlus p (XP p v), readMinus p (XM p w), ← atEndpoint p]
    exact hCoordinates.2 r hr p v w

run_cmd recordBoundary "SAME_ANGLE_AND_ACTUAL_NATIVE_READOUTS"

end KnotHolonomy.ProofExecution20261113.S4SameCyclicHeatPowersReadTheActualSpinAndGauge
