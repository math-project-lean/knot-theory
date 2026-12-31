import KnotHolonomy.ProofExecution20261113.OriginalOneQuarterTurnGivesAllTheActualHighRotationIdentities

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalOneQuarterTurnGivesAllTheActualHighRotationIdentities

namespace KnotHolonomy.ProofExecution20261113.OriginalAnAlmostEverywhereQuarterTurnOfOneQuadraticReadGivesEveryProjectedIdentity

private theorem faithful_read
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {W : Type} [AddCommGroup W] [Module ℝ W] (F : Y → Ω → W)
    (hadd : ∀ y y', ∀ᵐ q ∂μ, F (y + y') q = F y q + F y' q)
    (hsmul : ∀ (c : ℝ) y, ∀ᵐ q ∂μ, F (c • y) q = c • F y q)
    (hsep : ∀ y y', F y =ᵐ[μ] F y' → y = y') :
    ∃ ι : Y →ₗ[ℝ] Germ (ae μ) W, Function.Injective ι ∧
      ∀ y, ι y = ↑(F y) := by
  let ι : Y →ₗ[ℝ] Germ (ae μ) W :=
    { toFun := fun y => ↑(F y)
      map_add' := by
        intro y z
        change (↑(F (y + z)) : Germ (ae μ) W) = ↑(fun q => F y q + F z q)
        exact Germ.coe_eq.mpr (hadd y z)
      map_smul' := by
        intro c y
        change (↑(F (c • y)) : Germ (ae μ) W) = ↑(fun q => c • F y q)
        exact Germ.coe_eq.mpr (hsmul c y) }
  refine ⟨ι, ?_, fun _ => rfl⟩
  intro y z h
  change (↑(F y) : Germ (ae μ) W) = ↑(F z) at h
  exact hsep y z (Germ.coe_eq.mp h)

private theorem pointwise_action
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {W : Type} [AddCommGroup W] [Module ℝ W] (u : Ω → W →ₗ[ℝ] W) :
    ∃ U : Germ (ae μ) W →ₗ[ℝ] Germ (ae μ) W,
      ∀ g : Ω → W, U (↑g) = ↑(fun q => u q (g q)) := by
  let act : Germ (ae μ) W → Germ (ae μ) W :=
    Germ.map₂ (fun (A : W →ₗ[ℝ] W) (w : W) => A w)
      (↑u : Germ (ae μ) (W →ₗ[ℝ] W))
  have ha : ∀ v w, act (v + w) = act v + act w := by
    intro v w
    refine Germ.inductionOn₂ v w (p := fun a b => act (a + b) = act a + act b) ?_
    · intro g h
      change (↑(fun q => u q (g q + h q)) : Germ (ae μ) W) =
        ↑(fun q => u q (g q) + u q (h q))
      exact Germ.coe_eq.mpr (Eventually.of_forall fun q => map_add (u q) (g q) (h q))
  have hs : ∀ (c : ℝ) v, act (c • v) = c • act v := by
    intro c v
    refine Germ.inductionOn v (p := fun a => act (c • a) = c • act a) ?_
    · intro g
      change (↑(fun q => u q (c • g q)) : Germ (ae μ) W) =
        ↑(fun q => c • u q (g q))
      exact Germ.coe_eq.mpr (Eventually.of_forall fun q => map_smul (u q) c (g q))
  let U : Germ (ae μ) W →ₗ[ℝ] Germ (ae μ) W :=
    { toFun := act
      map_add' := ha
      map_smul' := hs }
  exact ⟨U, fun _ => rfl⟩

private theorem polarize_read
    {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup Z] [Module ℝ Z]
    (R : X →L[ℝ] X) (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z)
    (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (hsym : ∀ x z, B x z = B z x) :
    let D := fun x : X => T x + (1 / 2 : ℝ) • B x x
    (∀ x, ι (D (R x)) = U (ι (D x))) →
    (∀ x, ι (T (R x)) = U (ι (T x))) ∧
    (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) := by
  intro D hD
  have oddPart (x : X) : T x = (1 / 2 : ℝ) • (D x - D (-x)) := by
    dsimp only [D]
    rw [map_neg T, map_neg B, _root_.neg_apply, map_neg (B x)]
    (module)
  have mixed (x z : X) : B x z = D (x + z) - D x - D z := by
    dsimp only [D]
    rw [map_add T, map_add B, _root_.add_apply, map_add (B x), map_add (B z), hsym z x]
    (module)
  constructor
  · intro x
    rw [oddPart (R x), oddPart x, ← map_neg R x, map_smul, map_sub,
      hD x, hD (-x), map_smul ι, map_sub ι, map_smul U, map_sub U]
  · intro x z
    rw [mixed (R x) (R z), mixed x z, ← map_add R x z, map_sub, map_sub,
      hD (x + z), hD x, hD z, map_sub ι, map_sub ι, map_sub U, map_sub U]

theorem an_almost_everywhere_quarter_turn_of_one_quadratic_read_gives_every_projected_identity :
    ∀ (X Y : Type)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
      ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (F : Y → Ω → W),
      (∀ y y', ∀ᵐ q ∂μ, F (y + y') q = F y q + F y' q) →
      (∀ (c : ℝ) y, ∀ᵐ q ∂μ, F (c • y) q = c • F y q) →
      (∀ y y', F y =ᵐ[μ] F y' → y = y') →
      ∀ (u : Ω → W →ₗ[ℝ] W) (R : X →L[ℝ] X),
      let P : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P
      (∀ x, R (R (R (R x))) = x) →
      (∀ x, R (R x) = x → R x = x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x z, B x z = B z x) →
      let D := fun x : X => T x + (1 / 2 : ℝ) • B x x
      (∀ x, ∀ᵐ q ∂μ, F (D (R x)) q = u q (F (D x) q)) →
      (∀ᵐ q ∂μ, u q (F f q) = F f q) →
      let Z := Filter.Germ (ae μ) W
      ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
      let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
      let K := U.comp Q
      Function.Injective ι ∧
      (∀ y, ι y = ↑(F y)) ∧
      (∀ g : Ω → W, U (↑g) = ↑(fun q => u q (g q))) ∧
      (∀ x, ι (T (R x)) = U (ι (T x))) ∧
      (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x, P (J x) = J x) ∧
      (∀ x, J (P x) = J x) ∧
      (∀ x, J (J x) = -P x) ∧
      (∀ x, ι (T (P x)) = Q (ι (T x))) ∧
      (∀ x, ι (T (J x)) = K (ι (T x))) ∧
      Q (ι f) = 0 ∧ K (ι f) = 0 ∧
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) := by
  intro X Y _ _ _ _ _ _ Ω _ μ W _ _ F hadd hsmul hsep u R P J h4 hfix T f B hsym D hrot hf Z
  obtain ⟨ι, hinj, hι⟩ := faithful_read μ F hadd hsmul hsep
  obtain ⟨U, hU⟩ := pointwise_action μ u
  have hD (x : X) : ι (D (R x)) = U (ι (D x)) := by
    rw [hι, hι, hU]
    exact Germ.coe_eq.mpr (hrot x)
  have hfixed : U (ι f) = ι f := by
    rw [hι, hU]
    exact Germ.coe_eq.mpr hf
  obtain ⟨hT, hB⟩ := polarize_read R ι U T B hsym hD
  have hB0 (p z : X) (hp : P p = 0) : ι (B p (R z)) = U (ι (B p z)) := by
    change (1 / 2 : ℝ) • (p - R (R p)) = 0 at hp
    have hz : p - R (R p) = 0 :=
      (smul_eq_zero.mp hp).resolve_left (by norm_num)
    have hr := hfix p (sub_eq_zero.mp hz).symm
    simpa only [hr] using hB p z
  obtain ⟨hPP, hPJ, hJP, hJJ, hTP, hTJ, hfQ, hfK, hpair, _⟩ :=
    one_quarter_turn_gives_all_the_actual_high_rotation_identities
      X Y Z R U ι hinj h4 hfix T f B hT hfixed hB0
  refine ⟨ι, U, ?_⟩
  intro Q K
  exact ⟨hinj, hι, hU, hT, hB, hPP, hPJ, hJP, hJJ, hTP, hTJ, hfQ, hfK, hpair⟩

private theorem checkedExpected :
  ∀ (X Y : Type)
      [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
      ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (F : Y → Ω → W),
      (∀ y y', ∀ᵐ q ∂μ, F (y + y') q = F y q + F y' q) →
      (∀ (c : ℝ) y, ∀ᵐ q ∂μ, F (c • y) q = c • F y q) →
      (∀ y y', F y =ᵐ[μ] F y' → y = y') →
      ∀ (u : Ω → W →ₗ[ℝ] W) (R : X →L[ℝ] X),
      let P : X →L[ℝ] X := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
      let J := R.comp P
      (∀ x, R (R (R (R x))) = x) →
      (∀ x, R (R x) = x → R x = x) →
      ∀ (T : X →L[ℝ] Y) (f : Y) (B : X →L[ℝ] X →L[ℝ] Y),
      (∀ x z, B x z = B z x) →
      let D := fun x : X => T x + (1 / 2 : ℝ) • B x x
      (∀ x, ∀ᵐ q ∂μ, F (D (R x)) q = u q (F (D x) q)) →
      (∀ᵐ q ∂μ, u q (F f q) = F f q) →
      let Z := Filter.Germ (ae μ) W
      ∃ (ι : Y →ₗ[ℝ] Z) (U : Z →ₗ[ℝ] Z),
      let Q : Z →ₗ[ℝ] Z := (1 / 2 : ℝ) • ((LinearMap.id : Z →ₗ[ℝ] Z) - U.comp U)
      let K := U.comp Q
      Function.Injective ι ∧
      (∀ y, ι y = ↑(F y)) ∧
      (∀ g : Ω → W, U (↑g) = ↑(fun q => u q (g q))) ∧
      (∀ x, ι (T (R x)) = U (ι (T x))) ∧
      (∀ x z, ι (B (R x) (R z)) = U (ι (B x z))) ∧
      (∀ x, P (P x) = P x) ∧
      (∀ x, P (J x) = J x) ∧
      (∀ x, J (P x) = J x) ∧
      (∀ x, J (J x) = -P x) ∧
      (∀ x, ι (T (P x)) = Q (ι (T x))) ∧
      (∀ x, ι (T (J x)) = K (ι (T x))) ∧
      Q (ι f) = 0 ∧ K (ι f) = 0 ∧
      (∀ p z, P p = 0 → Q (ι (B p z)) = ι (B p (P z)) ∧
        K (ι (B p z)) = ι (B p (J z))) := an_almost_everywhere_quarter_turn_of_one_quadratic_read_gives_every_projected_identity

end KnotHolonomy.ProofExecution20261113.OriginalAnAlmostEverywhereQuarterTurnOfOneQuadraticReadGivesEveryProjectedIdentity
