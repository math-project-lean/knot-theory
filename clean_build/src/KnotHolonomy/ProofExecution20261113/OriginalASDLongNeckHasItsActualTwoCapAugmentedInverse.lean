import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyDerivativeHasItsExactNonlocalCutoff
import KnotHolonomy.ProofExecution20261113.GluingNeumannGeneric
import KnotHolonomy.ProofExecution20261113.GluingAugmentedGeneric

noncomputable section

open Set Function Filter
open scoped ContDiff _root_.Topology ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckHasItsActualTwoCapAugmentedInverse

universe u v w z

private theorem iteratedFDeriv_read_lift_apply
    {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    (read : A →L[ℝ] B) (lift : C →L[ℝ] D)
    {f : B → C} (hf : ContDiff ℝ ∞ f) (x : A) (j : ℕ) (v : Fin j → A) :
    iteratedFDeriv ℝ j (fun y => lift (f (read y))) x v =
      lift (iteratedFDeriv ℝ j f (read x) (fun k => read (v k))) := by
  change iteratedFDeriv ℝ j (lift ∘ (f ∘ read)) x v = _
  rw [lift.iteratedFDeriv_comp_left (hf.comp read.contDiff).contDiffAt (by simp),
    read.iteratedFDeriv_comp_right hf x (by simp)]
  rfl

/-- Feeding the same whole-body AGY123 evaluation through the actual left (`side = true`, `c = 1`)
and right (`side = false`, `c = 0`) cap transfers cancels the body derivative defect in both
cutoff and return directions, preserves all positive-order Fréchet jets, and retains AGY123's
quantitative mixed bound. -/
theorem the_same_original_body_derivative_cancels_in_both_cap_transfers :
  ∀ (X XC : Type u) (Y YC : Type v) (XB : Type w) (YB : Type z)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup XC] [NormedSpace ℝ XC]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup YC] [NormedSpace ℝ YC]
    [NormedAddCommGroup XB] [NormedSpace ℝ XB]
    [NormedAddCommGroup YB] [NormedSpace ℝ YB] [CompleteSpace YB],
    let BD := lp (fun _ : ℕ => ℝ) 1
    let atom := fun i : ℕ => (lp.single 1 i (1 : ℝ) : BD)
    ∀ (read : X →L[ℝ] XB) (readC : XC →L[ℝ] XB)
      (lift : YB →L[ℝ] Y) (liftC : YB →L[ℝ] YC)
      (eval : XB → BD →L[ℝ] YB) (M : ℕ → ℝ)
      (CX : X →L[ℝ] XC) (CY : Y →L[ℝ] YC)
      (RX : XC →L[ℝ] X) (RY : YC →L[ℝ] Y)
      (side : Bool) (p : BD) (x : X) (a : XC),
      (∀ j, 0 ≤ M j) →
      (∀ i, ContDiff ℝ ∞ (fun b => eval b (atom i))) →
      (∀ (j i : ℕ) (b : XB),
        ‖iteratedFDeriv ℝ j (fun y => eval y (atom i)) b‖ ≤ M j) →
      (side = true → read x = readC a) →
      let c : ℝ := if side then 1 else 0
      readC.comp CX = c • read → CY.comp lift = c • liftC →
      read.comp RX = c • readC → RY.comp liftC = c • lift →
      let body := fun (q : BD) (b : X) => lift (eval (read b) q)
      let cap := fun (q : BD) (b : XC) => liftC (eval (readC b) q)
      let DG := fun (q : BD) (b : X) => fderiv ℝ (body q) b
      let DC := fderiv ℝ (cap p) a
      ContDiff ℝ ∞ (fun z : X × BD => body z.2 z.1) ∧
      ContDiff ℝ ∞ (fun z : XC × BD => cap z.2 z.1) ∧
      DC.comp CX = CY.comp (DG p x) ∧
      (DG p x).comp RX = RY.comp DC ∧
      (∀ (j : ℕ) (vs : Fin j → X),
        iteratedFDeriv ℝ j (cap p) a (fun i => CX (vs i)) =
          CY (iteratedFDeriv ℝ j (body p) x vs) ∨ j = 0) ∧
      (∀ (j : ℕ) (vs : Fin j → XC),
        iteratedFDeriv ℝ j (body p) x (fun i => RX (vs i)) =
          RY (iteratedFDeriv ℝ j (cap p) a vs) ∨ j = 0) ∧
      ∀ (q : BD) (x' : X),
        ‖DG p x - DG q x'‖ ≤
          (‖lift‖ * ‖read‖ ^ 2 * M 2) * ‖p‖ * ‖x - x'‖ +
          (‖lift‖ * ‖read‖ * M 1) * ‖p - q‖ := by
  intro X XC Y YC XB YB _ _ _ _ _ _ _ _ _ _ _ _ _ BD atom
    read readC lift liftC eval M CX CY RX RY side p x a
    hM hAtom hBound hAgree c hReadCX hCYLift hReadRX hRYLiftC body cap DG DC
  let cutX0 : Bool → X →L[ℝ] X := fun s => if s then ContinuousLinearMap.id ℝ X else 0
  let cutY0 : Bool → Y →L[ℝ] Y := fun s => if s then ContinuousLinearMap.id ℝ Y else 0
  let cutXC0 : Bool → XC →L[ℝ] XC := fun s => if s then ContinuousLinearMap.id ℝ XC else 0
  let cutYC0 : Bool → YC →L[ℝ] YC := fun s => if s then ContinuousLinearMap.id ℝ YC else 0
  have hBodyAGY :=
    OriginalASDActualBodyDerivativeHasItsExactNonlocalCutoff.the_same_original_body_derivative_has_its_exact_nonlocal_cutoff_and_mixed_bound
      X XB YB Y read lift eval M cutX0 cutY0 hM hAtom hBound (fun s => by cases s <;> simp [cutX0, cutY0])
  have hCapAGY :=
    OriginalASDActualBodyDerivativeHasItsExactNonlocalCutoff.the_same_original_body_derivative_has_its_exact_nonlocal_cutoff_and_mixed_bound
      XC XB YB YC readC liftC eval M cutXC0 cutYC0 hM hAtom hBound (fun s => by cases s <;> simp [cutXC0, cutYC0])
  have hSmoothEval : ContDiff ℝ ∞ eval :=
    (OriginalASDActualBodyHasItsAllOrderPhysicalSeries.the_original_full_body_has_its_all_order_physical_series
      XB YB eval M (fun _ => 0) hM hAtom hBound contDiff_const).1
  have hEvalP : ContDiff ℝ ∞ (fun y : XB => eval y p) :=
    hSmoothEval.clm_apply contDiff_const
  have hDG : DG p x = lift.comp (((ContinuousLinearMap.apply ℝ YB p).comp
      (fderiv ℝ eval (read x))).comp read) := hBodyAGY.2.1 p x
  have hDC : DC = liftC.comp (((ContinuousLinearMap.apply ℝ YB p).comp
      (fderiv ℝ eval (readC a))).comp readC) := hCapAGY.2.1 p a
  have hCutDeriv : DC.comp CX = CY.comp (DG p x) := by
    rw [hDC, hDG]
    cases hside : side
    · have hrc : readC.comp CX = 0 := by simpa [c, hside] using hReadCX
      have hcy : CY.comp lift = 0 := by simpa [c, hside] using hCYLift
      simp only [ContinuousLinearMap.comp_assoc, hrc, ContinuousLinearMap.comp_zero]
      rw [← ContinuousLinearMap.comp_assoc CY lift, hcy, ContinuousLinearMap.zero_comp]
    · have hrc : readC.comp CX = read := by simpa [c, hside] using hReadCX
      have hcy : CY.comp lift = liftC := by simpa [c, hside] using hCYLift
      have hpt : read x = readC a := hAgree hside
      simp only [ContinuousLinearMap.comp_assoc, hrc, hpt]
      rw [← ContinuousLinearMap.comp_assoc CY lift, hcy]
  have hRetDeriv : (DG p x).comp RX = RY.comp DC := by
    rw [hDG, hDC]
    cases hside : side
    · have hrr : read.comp RX = 0 := by simpa [c, hside] using hReadRX
      have hry : RY.comp liftC = 0 := by simpa [c, hside] using hRYLiftC
      simp only [ContinuousLinearMap.comp_assoc, hrr, ContinuousLinearMap.comp_zero]
      rw [← ContinuousLinearMap.comp_assoc RY liftC, hry, ContinuousLinearMap.zero_comp]
    · have hrr : read.comp RX = readC := by simpa [c, hside] using hReadRX
      have hry : RY.comp liftC = lift := by simpa [c, hside] using hRYLiftC
      have hpt : read x = readC a := hAgree hside
      simp only [ContinuousLinearMap.comp_assoc, hrr, hpt]
      rw [← ContinuousLinearMap.comp_assoc RY liftC, hry]
  refine ⟨hBodyAGY.1, hCapAGY.1, hCutDeriv, hRetDeriv, ?_, ?_, fun q x' => hBodyAGY.2.2.2.2.2 p q x x'⟩
  · intro j vs
    cases j with
    | zero => exact Or.inr rfl
    | succ k =>
      left
      rw [iteratedFDeriv_read_lift_apply readC liftC hEvalP a (k + 1) (fun i => CX (vs i)),
        iteratedFDeriv_read_lift_apply read lift hEvalP x (k + 1) vs]
      cases hside : side
      · have hrc (d : X) : readC (CX d) = 0 := by
          have h := DFunLike.congr_fun hReadCX d
          simpa [c, hside] using h
        have hcy (y : YB) : CY (lift y) = 0 := by
          have h := DFunLike.congr_fun hCYLift y
          simpa [c, hside] using h
        rw [hcy]
        have hzero :
            iteratedFDeriv ℝ (k + 1) (fun y => eval y p) (readC a) (fun i => readC (CX (vs i))) = 0 :=
          ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (k + 1)) (hrc (vs 0))
        rw [hzero, map_zero]
      · have hrc (d : X) : readC (CX d) = read d := by
          have h := DFunLike.congr_fun hReadCX d
          simpa [c, hside] using h
        have hcy (y : YB) : CY (lift y) = liftC y := by
          have h := DFunLike.congr_fun hCYLift y
          simpa [c, hside] using h
        have hpt : read x = readC a := hAgree hside
        rw [hcy, hpt]
        simp only [hrc]
  · intro j vs
    cases j with
    | zero => exact Or.inr rfl
    | succ k =>
      left
      rw [iteratedFDeriv_read_lift_apply read lift hEvalP x (k + 1) (fun i => RX (vs i)),
        iteratedFDeriv_read_lift_apply readC liftC hEvalP a (k + 1) vs]
      cases hside : side
      · have hrr (d : XC) : read (RX d) = 0 := by
          have h := DFunLike.congr_fun hReadRX d
          simpa [c, hside] using h
        have hry (y : YB) : RY (liftC y) = 0 := by
          have h := DFunLike.congr_fun hRYLiftC y
          simpa [c, hside] using h
        rw [hry]
        have hzero :
            iteratedFDeriv ℝ (k + 1) (fun y => eval y p) (read x) (fun i => read (RX (vs i))) = 0 :=
          ContinuousMultilinearMap.map_coord_zero _ (0 : Fin (k + 1)) (hrr (vs 0))
        rw [hzero, map_zero]
      · have hrr (d : XC) : read (RX d) = readC d := by
          have h := DFunLike.congr_fun hReadRX d
          simpa [c, hside] using h
        have hry (y : YB) : RY (liftC y) = lift y := by
          have h := DFunLike.congr_fun hRYLiftC y
          simpa [c, hside] using h
        have hpt : read x = readC a := hAgree hside
        rw [hry, hpt]
        simp only [hrr]

/-- On the original long-neck carriers `X, Y` with left/right cap operators `LL, LR`, inverses
`QL, QR`, cutoff/return maps, and right-cap kernel seed `κ`, the four exact transfer defects
yield the approximate parametrix `Qapp`, its exact Neumann right inverse `Q`, the full
one-dimensional kernel spanned by `w = vT - Q (L vT)`, and the two-sided marker-augmented
inverse `J : (Y × ℝ) →L[ℝ] X` with quantitative operator norm bound. -/
theorem the_same_original_long_neck_has_its_actual_two_cap_augmented_inverse :
  ∀ (X XL XR : Type u) (Y YL YR : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup XL] [NormedSpace ℝ XL]
    [NormedAddCommGroup XR] [NormedSpace ℝ XR]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup YL] [NormedSpace ℝ YL]
    [NormedAddCommGroup YR] [NormedSpace ℝ YR],
    ∀ (L : X →L[ℝ] Y) (LL : XL →L[ℝ] YL) (LR : XR →L[ℝ] YR)
      (QL : YL →L[ℝ] XL) (QR : YR →L[ℝ] XR)
      (CXl : X →L[ℝ] XL) (CXr : X →L[ℝ] XR)
      (CYl : Y →L[ℝ] YL) (CYr : Y →L[ℝ] YR)
      (RXl : XL →L[ℝ] X) (RXr : XR →L[ℝ] X)
      (RYl : YL →L[ℝ] Y) (RYr : YR →L[ℝ] Y)
      (κ : XR) (phaseR : XR →L[ℝ] ℝ) (ell : X →L[ℝ] ℝ),
      LL.comp QL = ContinuousLinearMap.id ℝ YL →
      QL.comp LL = ContinuousLinearMap.id ℝ XL →
      LR.comp QR = ContinuousLinearMap.id ℝ YR →
      LR κ = 0 → phaseR κ = 1 →
      (∀ x : XR, x = QR (LR x) + phaseR x • κ) →
      RXl.comp CXl + RXr.comp CXr = ContinuousLinearMap.id ℝ X →
      RYl.comp CYl + RYr.comp CYr = ContinuousLinearMap.id ℝ Y →
      let EretL := L.comp RXl - RYl.comp LL
      let EretR := L.comp RXr - RYr.comp LR
      let EcutL := LL.comp CXl - CYl.comp L
      let EcutR := LR.comp CXr - CYr.comp L
      let Qapp := RXl.comp (QL.comp CYl) + RXr.comp (QR.comp CYr)
      let c := phaseR.comp CXr
      let vT := RXr κ
      let M₀ := ‖RXl‖ * ‖QL‖ * ‖CYl‖ + ‖RXr‖ * ‖QR‖ * ‖CYr‖
      ∀ (eRet eCut d₀ : ℝ), 0 ≤ eRet → 0 ≤ eCut → 0 < d₀ →
        ‖EretL‖ ≤ eRet → ‖EretR‖ ≤ eRet →
        ‖EcutL‖ ≤ eCut → ‖EcutR‖ ≤ eCut →
        let aRet := eRet * (‖QL‖ * ‖CYl‖ + ‖QR‖ * ‖CYr‖)
        let aCut := eCut * (‖RXl‖ * ‖QL‖ + ‖RXr‖ * ‖QR‖)
        aRet ≤ (1 / 2 : ℝ) → aCut < 1 →
        d₀ + ‖ell‖ * (2 * M₀ * eRet * ‖κ‖) ≤ |ell vT| →
        ‖Qapp‖ ≤ M₀ ∧
        L.comp Qapp - ContinuousLinearMap.id ℝ Y =
          EretL.comp (QL.comp CYl) + EretR.comp (QR.comp CYr) ∧
        ‖L.comp Qapp - ContinuousLinearMap.id ℝ Y‖ ≤ aRet ∧
        (∀ x : X, L x = 0 →
          x - c x • vT = RXl (QL (EcutL x)) + RXr (QR (EcutR x)) ∧
          ‖x - c x • vT‖ ≤ aCut * ‖x‖) ∧
        (∀ x y : X, L x = 0 → L y = 0 → c x = c y → x = y) ∧
        ∃ (hUnit : ‖ContinuousLinearMap.id ℝ Y - L.comp Qapp‖ < 1),
        ∃ (Q : Y →L[ℝ] X) (w : X) (R : Y →L[ℝ] X) (J : (Y × ℝ) →L[ℝ] X),
          Q = GluingNeumannGeneric.exactRightInverse L Qapp hUnit ∧
          L.comp Q = ContinuousLinearMap.id ℝ Y ∧ ‖Q‖ ≤ 2 * M₀ ∧
          w = vT - Q (L vT) ∧ L vT = EretR κ ∧
          ‖w - vT‖ ≤ 2 * M₀ * eRet * ‖κ‖ ∧
          d₀ ≤ |ell w| ∧
          (∀ x : X, L x = 0 ↔ ∃ a : ℝ, x = a • w) ∧
          (∀ y : Y, R y = Q y - (ell (Q y) / ell w) • w) ∧
          (∀ z : Y × ℝ, J z = R z.1 + (z.2 / ell w) • w) ∧
          (∀ z : Y × ℝ, (L (J z), ell (J z)) = z) ∧
          (∀ x : X, J (L x, ell x) = x) ∧
          ‖J‖ ≤ 2 * M₀ * (1 + ‖w‖ * ‖ell‖ / d₀) + ‖w‖ / d₀ := by
  intro X XL XR Y YL YR _ _ _ _ _ _ _ _ _ _ _ _ _ _
    L LL LR QL QR CXl CXr CYl CYr RXl RXr RYl RYr κ phaseR ell
    hLLQL hQLLL hLRQR hLRκ _hphaseκ hXRsplit hPartX hPartY
    EretL EretR EcutL EcutR Qapp c vT M₀
    eRet eCut d₀ heRet heCut hd₀ hEretL hEretR hEcutL hEcutR
    aRet aCut haRet haCut hEllvT
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hQappNorm : ‖Qapp‖ ≤ M₀ := by
    have hL : ‖RXl.comp (QL.comp CYl)‖ ≤ ‖RXl‖ * ‖QL‖ * ‖CYl‖ := by
      calc
        ‖RXl.comp (QL.comp CYl)‖ ≤ ‖RXl‖ * ‖QL.comp CYl‖ := RXl.opNorm_comp_le _
        _ ≤ ‖RXl‖ * (‖QL‖ * ‖CYl‖) := mul_le_mul_of_nonneg_left (QL.opNorm_comp_le CYl) (norm_nonneg _)
        _ = ‖RXl‖ * ‖QL‖ * ‖CYl‖ := by ring
    have hR : ‖RXr.comp (QR.comp CYr)‖ ≤ ‖RXr‖ * ‖QR‖ * ‖CYr‖ := by
      calc
        ‖RXr.comp (QR.comp CYr)‖ ≤ ‖RXr‖ * ‖QR.comp CYr‖ := RXr.opNorm_comp_le _
        _ ≤ ‖RXr‖ * (‖QR‖ * ‖CYr‖) := mul_le_mul_of_nonneg_left (QR.opNorm_comp_le CYr) (norm_nonneg _)
        _ = ‖RXr‖ * ‖QR‖ * ‖CYr‖ := by ring
    exact (norm_add_le _ _).trans (add_le_add hL hR)
  have hRightDefect :
      L.comp Qapp - ContinuousLinearMap.id ℝ Y =
        EretL.comp (QL.comp CYl) + EretR.comp (QR.comp CYr) := by
    apply ContinuousLinearMap.ext
    intro y
    have hY : RYl (CYl y) + RYr (CYr y) = y := DFunLike.congr_fun hPartY y
    have hL1 : LL (QL (CYl y)) = CYl y := DFunLike.congr_fun hLLQL (CYl y)
    have hR1 : LR (QR (CYr y)) = CYr y := DFunLike.congr_fun hLRQR (CYr y)
    change L (RXl (QL (CYl y)) + RXr (QR (CYr y))) - y =
      (L (RXl (QL (CYl y))) - RYl (LL (QL (CYl y)))) +
        (L (RXr (QR (CYr y))) - RYr (LR (QR (CYr y))))
    rw [map_add, hL1, hR1]
    calc
      L (RXl (QL (CYl y))) + L (RXr (QR (CYr y))) - y
          = L (RXl (QL (CYl y))) + L (RXr (QR (CYr y))) - (RYl (CYl y) + RYr (CYr y)) := by
            rw [hY]
      _ = (L (RXl (QL (CYl y))) - RYl (CYl y)) + (L (RXr (QR (CYr y))) - RYr (CYr y)) := by abel
  have hRightDefectNorm : ‖L.comp Qapp - ContinuousLinearMap.id ℝ Y‖ ≤ aRet := by
    rw [hRightDefect]
    have hL : ‖EretL.comp (QL.comp CYl)‖ ≤ eRet * (‖QL‖ * ‖CYl‖) := by
      calc
        ‖EretL.comp (QL.comp CYl)‖ ≤ ‖EretL‖ * ‖QL.comp CYl‖ := EretL.opNorm_comp_le _
        _ ≤ eRet * (‖QL‖ * ‖CYl‖) :=
          mul_le_mul hEretL (QL.opNorm_comp_le CYl) (norm_nonneg _) heRet
    have hR : ‖EretR.comp (QR.comp CYr)‖ ≤ eRet * (‖QR‖ * ‖CYr‖) := by
      calc
        ‖EretR.comp (QR.comp CYr)‖ ≤ ‖EretR‖ * ‖QR.comp CYr‖ := EretR.opNorm_comp_le _
        _ ≤ eRet * (‖QR‖ * ‖CYr‖) :=
          mul_le_mul hEretR (QR.opNorm_comp_le CYr) (norm_nonneg _) heRet
    calc
      ‖EretL.comp (QL.comp CYl) + EretR.comp (QR.comp CYr)‖
          ≤ ‖EretL.comp (QL.comp CYl)‖ + ‖EretR.comp (QR.comp CYr)‖ := norm_add_le _ _
      _ ≤ eRet * (‖QL‖ * ‖CYl‖) + eRet * (‖QR‖ * ‖CYr‖) := add_le_add hL hR
      _ = aRet := by dsimp [aRet]; ring
  have hKerDecomp : ∀ x : X, L x = 0 →
      x - c x • vT = RXl (QL (EcutL x)) + RXr (QR (EcutR x)) ∧
      ‖x - c x • vT‖ ≤ aCut * ‖x‖ := by
    intro x hLx
    have hX : RXl (CXl x) + RXr (CXr x) = x := DFunLike.congr_fun hPartX x
    have hLeft : CXl x = QL (EcutL x) := by
      have h1 : QL (LL (CXl x)) = CXl x := DFunLike.congr_fun hQLLL (CXl x)
      have h2 : EcutL x = LL (CXl x) := by
        change LL (CXl x) - CYl (L x) = LL (CXl x)
        rw [hLx, map_zero, sub_zero]
      rw [h2, h1]
    have hRight : CXr x = QR (EcutR x) + c x • κ := by
      have h1 : EcutR x = LR (CXr x) := by
        change LR (CXr x) - CYr (L x) = LR (CXr x)
        rw [hLx, map_zero, sub_zero]
      rw [h1]
      exact hXRsplit (CXr x)
    have hEq : x - c x • vT = RXl (QL (EcutL x)) + RXr (QR (EcutR x)) := by
      calc
        x - c x • vT = (RXl (CXl x) + RXr (CXr x)) - c x • RXr κ := by rw [hX]
        _ = RXl (QL (EcutL x)) + RXr (QR (EcutR x) + c x • κ) - c x • RXr κ := by
          rw [hLeft, hRight]
        _ = RXl (QL (EcutL x)) + (RXr (QR (EcutR x)) + c x • RXr κ) - c x • RXr κ := by
          rw [map_add, map_smul]
        _ = RXl (QL (EcutL x)) + RXr (QR (EcutR x)) := by abel
    refine ⟨hEq, ?_⟩
    rw [hEq]
    have hL : ‖RXl (QL (EcutL x))‖ ≤ (‖RXl‖ * ‖QL‖) * (eCut * ‖x‖) := by
      have h1 : ‖EcutL x‖ ≤ eCut * ‖x‖ :=
        (EcutL.le_opNorm x).trans (mul_le_mul_of_nonneg_right hEcutL (norm_nonneg x))
      have h2 : ‖QL (EcutL x)‖ ≤ ‖QL‖ * (eCut * ‖x‖) :=
        (QL.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      calc
        ‖RXl (QL (EcutL x))‖ ≤ ‖RXl‖ * ‖QL (EcutL x)‖ := RXl.le_opNorm _
        _ ≤ ‖RXl‖ * (‖QL‖ * (eCut * ‖x‖)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = (‖RXl‖ * ‖QL‖) * (eCut * ‖x‖) := by ring
    have hR : ‖RXr (QR (EcutR x))‖ ≤ (‖RXr‖ * ‖QR‖) * (eCut * ‖x‖) := by
      have h1 : ‖EcutR x‖ ≤ eCut * ‖x‖ :=
        (EcutR.le_opNorm x).trans (mul_le_mul_of_nonneg_right hEcutR (norm_nonneg x))
      have h2 : ‖QR (EcutR x)‖ ≤ ‖QR‖ * (eCut * ‖x‖) :=
        (QR.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      calc
        ‖RXr (QR (EcutR x))‖ ≤ ‖RXr‖ * ‖QR (EcutR x)‖ := RXr.le_opNorm _
        _ ≤ ‖RXr‖ * (‖QR‖ * (eCut * ‖x‖)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = (‖RXr‖ * ‖QR‖) * (eCut * ‖x‖) := by ring
    calc
      ‖RXl (QL (EcutL x)) + RXr (QR (EcutR x))‖
          ≤ ‖RXl (QL (EcutL x))‖ + ‖RXr (QR (EcutR x))‖ := norm_add_le _ _
      _ ≤ (‖RXl‖ * ‖QL‖) * (eCut * ‖x‖) + (‖RXr‖ * ‖QR‖) * (eCut * ‖x‖) := add_le_add hL hR
      _ = aCut * ‖x‖ := by dsimp [aCut]; ring
  have hKerInj : ∀ x y : X, L x = 0 → L y = 0 → c x = c y → x = y := by
    intro x y hLx hLy hcxy
    have hLz : L (x - y) = 0 := by rw [map_sub, hLx, hLy, sub_self]
    have hcz : c (x - y) = 0 := by rw [map_sub, hcxy, sub_self]
    have hbound : ‖x - y‖ ≤ aCut * ‖x - y‖ := by
      have h := (hKerDecomp (x - y) hLz).2
      simpa only [hcz, zero_smul, sub_zero] using h
    have hnorm0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hErrHalf : ‖L.comp Qapp - ContinuousLinearMap.id ℝ Y‖ ≤ (1 / 2 : ℝ) :=
    hRightDefectNorm.trans haRet
  have hUnit : ‖ContinuousLinearMap.id ℝ Y - L.comp Qapp‖ < 1 := by
    rw [norm_sub_rev]
    linarith
  obtain ⟨Q, hQeq, hLQ, hQnorm⟩ :=
    GluingNeumannGeneric.gl_neumann L Qapp M₀ hM₀ hQappNorm hErrHalf hUnit
  have hQeq' : Q = GluingNeumannGeneric.exactRightInverse L Qapp hUnit := hQeq
  have hLQcomp : L.comp Q = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    exact hLQ y
  let w : X := vT - Q (L vT)
  have hLw : L w = 0 := by
    change L (vT - Q (L vT)) = 0
    rw [map_sub, hLQ, sub_self]
  have hLvT : L vT = EretR κ := by
    change L (RXr κ) = L (RXr κ) - RYr (LR κ)
    rw [hLRκ, map_zero, sub_zero]
  have hDiffW : ‖w - vT‖ ≤ 2 * M₀ * eRet * ‖κ‖ := by
    have hsub : w - vT = -Q (L vT) := by dsimp [w]; abel
    rw [hsub, norm_neg, hLvT]
    have h1 : ‖EretR κ‖ ≤ eRet * ‖κ‖ :=
      (EretR.le_opNorm κ).trans (mul_le_mul_of_nonneg_right hEretR (norm_nonneg κ))
    calc
      ‖Q (EretR κ)‖ ≤ ‖Q‖ * ‖EretR κ‖ := Q.le_opNorm _
      _ ≤ (2 * M₀) * (eRet * ‖κ‖) := mul_le_mul hQnorm h1 (norm_nonneg _) (by positivity)
      _ = 2 * M₀ * eRet * ‖κ‖ := by ring
  have hEllWLower : d₀ ≤ |ell w| := by
    have h1 : |ell vT| - |ell w| ≤ |ell w - ell vT| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub _ _
    have h2 : |ell w - ell vT| ≤ ‖ell‖ * (2 * M₀ * eRet * ‖κ‖) := by
      rw [← map_sub, ← Real.norm_eq_abs]
      exact (ell.le_opNorm (w - vT)).trans (mul_le_mul_of_nonneg_left hDiffW (norm_nonneg ell))
    linarith
  have hEllWNe : ell w ≠ 0 := by
    intro h0
    have : (0 : ℝ) < 0 := by
      rw [h0, abs_zero] at hEllWLower
      linarith
    exact lt_irrefl 0 this
  have hcwNe : c w ≠ 0 := by
    intro h0
    have hw0 : w = 0 := hKerInj w 0 hLw (map_zero L) (by simpa [map_zero] using h0)
    exact hEllWNe (by rw [hw0, map_zero])
  have hKerSpan : ∀ x : X, L x = 0 ↔ ∃ a : ℝ, x = a • w := by
    intro x
    constructor
    · intro hLx
      refine ⟨c x / c w, ?_⟩
      apply hKerInj x ((c x / c w) • w) hLx (by rw [map_smul, hLw, smul_zero])
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hcwNe]
    · rintro ⟨a, rfl⟩
      rw [map_smul, hLw, smul_zero]
  obtain ⟨R, J, hR, hJ, hLJ, hJL, hJnorm0⟩ :=
    GluingAugmentedGeneric.gl_augmented_inverse L Q ell w hLQ hLw hKerSpan hEllWNe
  have hInvLe : (|ell w|)⁻¹ ≤ d₀⁻¹ :=
    inv_anti₀ hd₀ hEllWLower
  have hJnorm : ‖J‖ ≤ 2 * M₀ * (1 + ‖w‖ * ‖ell‖ / d₀) + ‖w‖ / d₀ := by
    have hDiv1 : ‖w‖ * ‖ell‖ / |ell w| ≤ ‖w‖ * ‖ell‖ / d₀ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInvLe (by positivity)
    have hDiv2 : ‖w‖ / |ell w| ≤ ‖w‖ / d₀ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hInvLe (norm_nonneg w)
    have hTerm1 :
        ‖Q‖ * (1 + ‖w‖ * ‖ell‖ / |ell w|) ≤ 2 * M₀ * (1 + ‖w‖ * ‖ell‖ / d₀) :=
      mul_le_mul hQnorm (add_le_add le_rfl hDiv1) (by positivity) (by positivity)
    exact hJnorm0.trans (add_le_add hTerm1 hDiv2)
  exact ⟨hQappNorm, hRightDefect, hRightDefectNorm, hKerDecomp, hKerInj,
    hUnit, Q, w, R, J, hQeq', hLQcomp, hQnorm, rfl, hLvT, hDiffW, hEllWLower,
    hKerSpan, hR, hJ, hLJ, hJL, hJnorm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDLongNeckHasItsActualTwoCapAugmentedInverse
