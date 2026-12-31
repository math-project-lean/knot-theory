import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyHasItsAllOrderPhysicalSeries

noncomputable section

open Set Function Filter
open scoped ContDiff _root_.Topology BigOperators ENNReal

set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyDerivativeHasItsExactNonlocalCutoff

section

universe u v w z

open OriginalASDActualBodyHasItsAllOrderPhysicalSeries (the_original_full_body_has_its_all_order_physical_series)

private theorem hasFDerivAt_body_parameter
    {X P Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {eval : X → P →L[ℝ] Y} {x : X} (h : DifferentiableAt ℝ eval x) (p : P) :
    HasFDerivAt (fun y => eval y p)
      ((ContinuousLinearMap.apply ℝ Y p).comp (fderiv ℝ eval x)) x :=
  (ContinuousLinearMap.apply ℝ Y p).hasFDerivAt.comp x h.hasFDerivAt

private theorem norm_body_parameter_evaluation_le
    {P Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : P) :
    ‖ContinuousLinearMap.apply ℝ Y p‖ ≤ ‖p‖ := by
  refine (ContinuousLinearMap.apply ℝ Y p).opNorm_le_bound (norm_nonneg _) ?_
  intro T
  simpa only [ContinuousLinearMap.apply_apply, mul_comm] using T.le_opNorm p

private theorem norm_first_derivative_sub_le
    {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Z} {M₂ : ℝ} (hSmooth : ContDiff ℝ 2 f)
    (hSecond : ∀ x : X, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) (x x' : X) :
    ‖fderiv ℝ f x - fderiv ℝ f x'‖ ≤ M₂ * ‖x - x'‖ := by
  have hFDerivSmooth : ContDiff ℝ 1 (fderiv ℝ f) := by
    apply hSmooth.fderiv_right
    norm_num
  have hSecondFDeriv (y : X) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]
    exact hSecond y
  exact (convex_univ : Convex ℝ (univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => hFDerivSmooth.differentiable (by norm_num) t)
    (fun t _ => hSecondFDeriv t) (mem_univ x') (mem_univ x)

/-- The derivative at a fixed coefficient has a background variation controlled by the
second jet, and its variation in the coefficient is controlled by the first jet. -/
theorem the_same_body_evaluation_has_its_quantitative_mixed_derivative :
  ∀ (X : Type u) (Y : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    let BD := lp (fun _ : ℕ => ℝ) 1
    ∀ (eval : X → BD →L[ℝ] Y) (M₁ M₂ : ℝ),
      0 ≤ M₁ → 0 ≤ M₂ → ContDiff ℝ 2 eval →
      (∀ x : X, ‖fderiv ℝ eval x‖ ≤ M₁) →
      (∀ x : X, ‖iteratedFDeriv ℝ 2 eval x‖ ≤ M₂) →
      let D := fun (p : BD) (x : X) => fderiv ℝ (fun y => eval y p) x
      (∀ (p : BD) (x : X), ‖D p x‖ ≤ M₁ * ‖p‖) ∧
      (∀ (p q : BD) (x : X), D (p - q) x = D p x - D q x) ∧
      ∀ (p q : BD) (x x' : X),
        ‖D p x - D q x'‖ ≤ M₂ * ‖p‖ * ‖x - x'‖ + M₁ * ‖p - q‖ := by
  intro X Y _ _ _ _ BD eval M₁ M₂ _hM₁ _hM₂ hSmooth hFirst hSecond D
  let atParameter := fun (p : BD) => ContinuousLinearMap.apply ℝ Y p
  have hEval : Differentiable ℝ eval := hSmooth.differentiable (by norm_num)
  have hD (p : BD) (x : X) : D p x = (atParameter p).comp (fderiv ℝ eval x) :=
    (hasFDerivAt_body_parameter (hEval x) p).fderiv
  have hSize (p : BD) (x : X) : ‖D p x‖ ≤ M₁ * ‖p‖ := by
    rw [hD]
    calc
      ‖(atParameter p).comp (fderiv ℝ eval x)‖ ≤
          ‖atParameter p‖ * ‖fderiv ℝ eval x‖ := (atParameter p).opNorm_comp_le _
      _ ≤ ‖p‖ * M₁ := mul_le_mul (norm_body_parameter_evaluation_le p)
          (hFirst x) (fderiv ℝ eval x).opNorm_nonneg (norm_nonneg p)
      _ = M₁ * ‖p‖ := mul_comm _ _
  have hSub (p q : BD) (x : X) : D (p - q) x = D p x - D q x := by
    simp only [hD, ← ContinuousLinearMap.sub_comp, atParameter, map_sub]
  have hBackground := norm_first_derivative_sub_le hSmooth hSecond
  have hFixed (p : BD) (x x' : X) :
      ‖D p x - D p x'‖ ≤ M₂ * ‖p‖ * ‖x - x'‖ := by
    rw [hD, hD, ← ContinuousLinearMap.comp_sub]
    calc
      ‖(atParameter p).comp (fderiv ℝ eval x - fderiv ℝ eval x')‖ ≤
          ‖atParameter p‖ * ‖fderiv ℝ eval x - fderiv ℝ eval x'‖ :=
        (atParameter p).opNorm_comp_le _
      _ ≤ ‖p‖ * (M₂ * ‖x - x'‖) := mul_le_mul (norm_body_parameter_evaluation_le p)
          (hBackground x x') (fderiv ℝ eval x - fderiv ℝ eval x').opNorm_nonneg
          (norm_nonneg p)
      _ = M₂ * ‖p‖ * ‖x - x'‖ := by ring
  refine ⟨hSize, hSub, ?_⟩
  intro p q x x'
  calc
    ‖D p x - D q x'‖ = ‖(D p x - D p x') + (D p x' - D q x')‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖D p x - D p x'‖ + ‖D p x' - D q x'‖ := norm_add_le _ _
    _ ≤ M₂ * ‖p‖ * ‖x - x'‖ + M₁ * ‖p - q‖ := by
      rw [← hSub]
      exact add_le_add (hFixed p x x') (hSize (p - q) x')

private theorem norm_read_lift_comp_le
    {X XL YL Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (read : X →L[ℝ] XL) (lift : YL →L[ℝ] Y) (T : XL →L[ℝ] YL) :
    ‖lift.comp (T.comp read)‖ ≤ ‖lift‖ * (‖T‖ * ‖read‖) :=
  (lift.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (T.opNorm_comp_le read) (norm_nonneg _))

private theorem iteratedFDeriv_read_lift_apply
    {X XL YL Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (read : X →L[ℝ] XL) (lift : YL →L[ℝ] Y)
    {f : XL → YL} (hf : ContDiff ℝ ∞ f) (x : X) (j : ℕ) (v : Fin j → X) :
    iteratedFDeriv ℝ j (fun y => lift (f (read y))) x v =
      lift (iteratedFDeriv ℝ j f (read x) (fun k => read (v k))) := by
  change iteratedFDeriv ℝ j (lift ∘ (f ∘ read)) x v = _
  rw [lift.iteratedFDeriv_comp_left (hf.comp read.contDiff).contDiffAt (by simp),
    read.iteratedFDeriv_comp_right hf x (by simp)]
  rfl

/-- The same full-body evaluation carries its smoothness and quantitative jets through
the actual read and lift. The matching plateaux can be applied in each derivative slot. -/
theorem the_same_original_body_derivative_has_its_exact_nonlocal_cutoff_and_mixed_bound :
  ∀ (X : Type u) (XL : Type v) (YL : Type w) (Y : Type z)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL] [CompleteSpace YL]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y],
    let BD := lp (fun _ : ℕ => ℝ) 1
    let atom := fun i : ℕ => (lp.single 1 i (1 : ℝ) : BD)
    ∀ (read : X →L[ℝ] XL) (lift : YL →L[ℝ] Y)
      (eval : XL → BD →L[ℝ] YL) (M : ℕ → ℝ)
      (cutX : Bool → X →L[ℝ] X) (cutY : Bool → Y →L[ℝ] Y),
      (∀ j, 0 ≤ M j) →
      (∀ i, ContDiff ℝ ∞ (fun x => eval x (atom i))) →
      (∀ (j i : ℕ) (x : XL),
        ‖iteratedFDeriv ℝ j (fun y => eval y (atom i)) x‖ ≤ M j) →
      (∀ side : Bool,
        let c : ℝ := if side then 1 else 0
        read.comp (cutX side) = c • read ∧ (cutY side).comp lift = c • lift) →
      let body := fun (p : BD) (x : X) => lift (eval (read x) p)
      let D := fun (p : BD) (x : X) => fderiv ℝ (body p) x
      ContDiff ℝ ∞ (fun z : X × BD => body z.2 z.1) ∧
      (∀ (p : BD) (x : X),
        D p x = lift.comp (((ContinuousLinearMap.apply ℝ YL p).comp
          (fderiv ℝ eval (read x))).comp read)) ∧
      (∀ (p : BD) (x x' : X), read x = read x' → body p x = body p x' ∧ D p x = D p x') ∧
      (∀ (side : Bool) (p : BD) (x : X),
        (D p x).comp (cutX side) = (cutY side).comp (D p x)) ∧
      (∀ (side : Bool) (p : BD) (x : X) (j : ℕ) (v : Fin j → X) (i : Fin j),
        iteratedFDeriv ℝ j (body p) x (Function.update v i (cutX side (v i))) =
          cutY side (iteratedFDeriv ℝ j (body p) x v)) ∧
      ∀ (p q : BD) (x x' : X),
        ‖D p x - D q x'‖ ≤
          (‖lift‖ * ‖read‖ ^ 2 * M 2) * ‖p‖ * ‖x - x'‖ +
          (‖lift‖ * ‖read‖ * M 1) * ‖p - q‖ := by
  intro X XL YL Y _ _ _ _ _ _ _ _ _ BD atom read lift eval M cutX cutY hM hAtom hBound
    hCut body D
  have hBase := the_original_full_body_has_its_all_order_physical_series
    XL YL eval M (fun _ => 0) hM hAtom hBound contDiff_const
  have hSmoothEval : ContDiff ℝ ∞ eval := hBase.1
  have hJoint : ContDiff ℝ ∞ (fun xp : XL × BD => eval xp.1 xp.2) := by
    simpa only [zero_add] using hBase.2.1
  have hJetNorm (j : ℕ) (x : XL) : ‖iteratedFDeriv ℝ j eval x‖ ≤ M j :=
    hBase.2.2.2.1 j x
  have hSmoothBody : ContDiff ℝ ∞ (fun xp : X × BD => body xp.2 xp.1) :=
    lift.contDiff.comp (hJoint.comp ((read.contDiff.comp contDiff_fst).prodMk contDiff_snd))
  let localD := fun (p : BD) (x : XL) => fderiv ℝ (fun y => eval y p) x
  have hLocalD (p : BD) (x : XL) :
      HasFDerivAt (fun y => eval y p)
        ((ContinuousLinearMap.apply ℝ YL p).comp (fderiv ℝ eval x)) x :=
    hasFDerivAt_body_parameter (hSmoothEval.differentiable (by simp) x) p
  have hDerivative (p : BD) (x : X) :
      D p x = lift.comp (((ContinuousLinearMap.apply ℝ YL p).comp
        (fderiv ℝ eval (read x))).comp read) :=
    (lift.hasFDerivAt.comp x ((hLocalD p (read x)).comp x read.hasFDerivAt)).fderiv
  have hTransport (p : BD) (x : X) : D p x = lift.comp ((localD p (read x)).comp read) := by
    change D p x = lift.comp ((fderiv ℝ (fun y => eval y p) (read x)).comp read)
    rw [(hLocalD p (read x)).fderiv, hDerivative]
  have hOnRead (side : Bool) (d : X) :
      read (cutX side d) = (if side then (1 : ℝ) else 0) • read d :=
    DFunLike.congr_fun (hCut side).1 d
  have hOnLift (side : Bool) (y : YL) :
      cutY side (lift y) = (if side then (1 : ℝ) else 0) • lift y :=
    DFunLike.congr_fun (hCut side).2 y
  have hBodyJet (p : BD) (x : X) (j : ℕ) (v : Fin j → X) :
      iteratedFDeriv ℝ j (body p) x v =
        lift (iteratedFDeriv ℝ j (fun y => eval y p) (read x) (fun k => read (v k))) :=
    iteratedFDeriv_read_lift_apply read lift
      (hSmoothEval.clm_apply contDiff_const) x j v
  refine ⟨hSmoothBody, hDerivative, ?_, ?_, ?_, ?_⟩
  · intro p x x' hRead
    refine ⟨congrArg (fun y => lift (eval y p)) hRead, ?_⟩
    rw [hTransport, hTransport, hRead]
  · intro side p x
    rw [hTransport]
    ext d
    simp only [ContinuousLinearMap.comp_apply]
    rw [hOnRead, hOnLift, map_smul, map_smul]
  · intro side p x j v i
    let c : ℝ := if side then 1 else 0
    let T := iteratedFDeriv ℝ j (fun y => eval y p) (read x)
    let w := fun k => read (v k)
    have hSlot :
        (fun k => read (Function.update v i (cutX side (v i)) k)) =
          Function.update w i (c • w i) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self]
        exact hOnRead side (v i)
      · simp only [Function.update_of_ne hk, w]
    rw [hBodyJet, hBodyJet, hSlot]
    change lift (T (Function.update w i (c • w i))) = cutY side (lift (T w))
    rw [T.map_update_smul, Function.update_eq_self, map_smul, hOnLift]
  · intro p q x x'
    have hFirst (y : XL) : ‖fderiv ℝ eval y‖ ≤ M 1 := by
      rw [← norm_iteratedFDeriv_one eval]
      exact hJetNorm 1 y
    have hMixed := (the_same_body_evaluation_has_its_quantitative_mixed_derivative
      XL YL eval (M 1) (M 2) (hM 1) (hM 2) (hSmoothEval.of_le (by simp))
      hFirst (hJetNorm 2)).2.2
    have hReadNorm : ‖read x - read x'‖ ≤ ‖read‖ * ‖x - x'‖ := by
      rw [← map_sub]
      exact read.le_opNorm _
    have hScale : 0 ≤ M 2 * ‖p‖ := mul_nonneg (hM 2) (norm_nonneg _)
    rw [hTransport, hTransport, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    calc
      ‖lift.comp ((localD p (read x) - localD q (read x')).comp read)‖ ≤
          ‖lift‖ * (‖localD p (read x) - localD q (read x')‖ * ‖read‖) :=
        norm_read_lift_comp_le read lift _
      _ ≤ ‖lift‖ * ((M 2 * ‖p‖ * ‖read x - read x'‖ + M 1 * ‖p - q‖) * ‖read‖) := by
        have h := hMixed p q (read x) (read x')
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ‖lift‖ * ((M 2 * ‖p‖ * (‖read‖ * ‖x - x'‖) + M 1 * ‖p - q‖) * ‖read‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hReadNorm hScale) le_rfl)
          (norm_nonneg _)) (norm_nonneg _)
      _ = (‖lift‖ * ‖read‖ ^ 2 * M 2) * ‖p‖ * ‖x - x'‖ +
          (‖lift‖ * ‖read‖ * M 1) * ‖p - q‖ := by ring

end

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyDerivativeHasItsExactNonlocalCutoff
