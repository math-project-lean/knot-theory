import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeHighPatchesReturnTheSameGlobalScalarInverse

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1472:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_83b233fa62ae_B1472_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem two_slot_norm_le {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (z : WithLp 2 (A × B)) : ‖z‖ ≤ ‖z.ofLp.1‖ + ‖z.ofLp.2‖ := by
  apply (sq_le_sq₀ (norm_nonneg z) (add_nonneg (norm_nonneg z.ofLp.1) (norm_nonneg z.ofLp.2))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 ≤ (‖z.ofLp.1‖ + ‖z.ofLp.2‖) ^ 2
  nlinarith only [mul_nonneg (norm_nonneg z.ofLp.1) (norm_nonneg z.ofLp.2)]

private theorem patch_bound_from_square {A : Type} [NormedAddCommGroup A]
    (v : A) {a S : ℝ} (ha : 0 ≤ a) (hS : S ≤ a ^ 2) (hv : ‖v‖ ^ 2 ≤ 2 * S) :
    ‖v‖ ≤ 2 * a := by
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (by norm_num) ha)).mp
  exact hv.trans ((mul_le_mul_of_nonneg_left hS (by norm_num)).trans (by nlinarith only [sq_nonneg a]))

run_cmd recordBoundary "END_SQUARE_AND_PRODUCT_BOUND"

set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_same_native_body_and_two_end_high_returns_assemble_the_original_scalar_inverse :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  S.GeometryConditions →
    let Jet := fun k : ℕ => ASDDomains.JetSpace μ 0 k;
    let Native := fun k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    ∀ (X : (k : ℕ) → Submodule ℝ (Jet k))
      (hX : ∀ k, (X k : Set (Jet k)) = Native k),
      let phys := fun (k : ℕ) (x : X k) (T : Tensor) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k S.weight
          ⟨x.val, by
            change x.val ∈ Native k
            rw [← hX k]
            exact x.property⟩ T;
      ∀ (h2 : 2 ≤ S.order+1),
      let k := S.order+1;
      let h := S.order-1;
      ∀ (toLow : X h →L[ℝ] X 0) (toXlow : X k →L[ℝ] X 2),
        (∀ y, (toLow y).val.ofLp 0 = y.val.ofLp 0) →
        (∀ x (i : Fin 3), (toXlow x).val.ofLp i =
          x.val.ofLp (Fin.castLE (Nat.succ_le_succ h2) i)) →
        ∀ (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0)
          (Ghigh : WithLp 2 (X k × ℝ) →L[ℝ] X h),
          (∀ d, toLow (Ghigh d) = Rlow
            (WithLp.toLp 2 (toXlow (WithLp.ofLp d).1, (WithLp.ofLp d).2))) →
          ∀ (patch : Bool → ℕ → Set P), (∀ e m, MeasurableSet (patch e m)) →
            (∀ e (q : P) (I : Finset ℕ), (∀ m ∈ I, q ∈ patch e m) → I.card ≤ 2) →
          ∀ (β : P → ℝ) (α : Bool → ℕ → P → ℝ) (σ : Bool → P → ℝ),
            (∀ e q, HasSum (fun m => α e m q) (σ e q)) →
            (∀ q, β q + σ false q + σ true q = 1) →
          ∀ D > (0 : ℝ),
            (∀ y : X h,
              let low := WithLp.ofLp (Rlow.symm (toLow y));
              let z := fun q : P => low.1.val.ofLp 0 q;
              ∃ (body : X k) (endPiece : Bool → ℕ → X k),
                ‖body‖ ≤ D * ‖y‖ ∧
                (∀ e, Summable (fun m => ‖endPiece e m‖^2) ∧
                  (∑' m, ‖endPiece e m‖^2) ≤ (D * ‖y‖)^2) ∧
                ((fun q : P => body.val.ofLp 0 q) =ᵐ[μ] fun q => β q • z q) ∧
                (∀ e m (j : Fin (k+1)), ∀ᵐ q ∂μ,
                  q ∉ patch e m → (endPiece e m).val.ofLp j q = 0) ∧
                ∀ e m, (fun q : P => (endPiece e m).val.ofLp 0 q) =ᵐ[μ]
                  fun q => α e m q • z q) →
            ∃ (Rhigh : WithLp 2 (X k × ℝ) ≃L[ℝ] X h) (C : ℝ),
              Rhigh.toContinuousLinearMap = Ghigh ∧ 0 < C ∧
              ∀ y : X h,
                let low := WithLp.ofLp (Rlow.symm (toLow y));
                let high := WithLp.ofLp (Rhigh.symm y);
                toXlow high.1 = low.1 ∧ high.2 = low.2 ∧
                ‖Rhigh.symm y‖ ≤ C * ‖y‖ ∧
                high.1.val.ofLp 0 = low.1.val.ofLp 0 ∧
                ∀ T : Tensor, phys 2 low.1 T → phys k high.1 T := by
  classical

  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad μ hGeom Jet Native Tensor X hX phys h2 k h
    toLow toXlow hLowRead hXlowRead Rlow Ghigh hInter patch hPatchMeas hOverlap
    β α σ hSum hOne D hD hReturns
  obtain ⟨restrict, hSlots, hRestrictInj, _, _, _, _, hPhys⟩ :=
    OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain.the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction
      S hGeom X hX
  have hRzero (n m : ℕ) (hnm : n ≤ m) (x : X m) :
      (restrict n m hnm x).val.ofLp 0 = x.val.ofLp 0 := by
    exact hSlots n m hnm x 0
  have hFaith (n : ℕ) {x y : X n} (heq : x.val.ofLp 0 = y.val.ofLp 0) : x = y := by
    apply hRestrictInj 0 n (Nat.zero_le n)
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = 0 := by
      apply Fin.ext
      change i.val = 0
      have hlt := i.isLt
      omega
    subst i
    exact (hRzero 0 n (Nat.zero_le n) x).trans (heq.trans (hRzero 0 n (Nat.zero_le n) y).symm)
  have hLowCanon (y : X h) : toLow y = restrict 0 h (Nat.zero_le h) y :=
    hFaith 0 ((hLowRead y).trans (hRzero 0 h (Nat.zero_le h) y).symm)
  have hXlowCanon (x : X k) : toXlow x = restrict 2 k h2 x :=
    hFaith 2 ((hXlowRead x 0).trans (hRzero 2 k h2 x).symm)
  have hToLow : Function.Injective toLow := by
    intro x y hh
    exact hRestrictInj 0 h (Nat.zero_le h) ((hLowCanon x).symm.trans (hh.trans (hLowCanon y)))
  have hToXlow : Function.Injective toXlow := by
    intro x y hh
    exact hRestrictInj 2 k h2 ((hXlowCanon x).symm.trans (hh.trans (hXlowCanon y)))
  run_tac liftM (recordBoundary "CANONICAL_ZERO_AND_LOW_SLOT_RESTRICTIONS")
  let Hd := WithLp 2 (X k × ℝ)
  let Ld := WithLp 2 (X 2 × ℝ)
  let low (y : X h) := (Rlow.symm (toLow y)).ofLp
  let cart : X h →L[ℝ] ℝ :=
    ((WithLp.sndL 2 ℝ (↥(X 2)) ℝ).comp Rlow.symm.toContinuousLinearMap).comp toLow
  let Zu := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let zero (n : ℕ) : X n →L[ℝ] Lp Zu 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun i : Fin (n+1) =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ)
      (0 : Fin (n+1))).comp (X n).subtypeL
  have hPieces (y : X h) :
      ∃ z : X k, zero k z = zero 2 (low y).1 ∧ ‖z‖ ≤ 5 * D * ‖y‖ := by
    obtain ⟨body, endPiece, hBodyBound, hEndSq, hBodyRead, hSupported, hEndRead⟩ := hReturns y
    have hEndExists (e : Bool) :
        ∃ v : X k, HasSum (endPiece e) v ∧ ‖v‖ ^ 2 ≤ 2 * (∑' n, ‖endPiece e n‖ ^ 2) ∧
          ∀ j : Fin (k+1), (fun q : P => v.val.ofLp j q) =ᵐ[μ]
            fun q => ∑' n, (endPiece e n).val.ofLp j q := by
      exact (OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain.the_actual_bounded_overlap_native_jet_patches_sum_to_the_same_global_completed_tensor
        S hGeom 0 k (X k) (hX k) (patch e) (hPatchMeas e) 2 (hOverlap e) (endPiece e)
        (hSupported e) (hEndSq e).1).2
    choose ends hEndsSum hEndsSq hEndsRead using hEndExists
    have hEndBound (e : Bool) : ‖ends e‖ ≤ 2 * (D * ‖y‖) :=
      patch_bound_from_square (ends e) (mul_nonneg hD.le (norm_nonneg y))
        (hEndSq e).2 (hEndsSq e)
    let z (q : P) : Zu := zero 2 (low y).1 q
    have hRead (e : Bool) : (fun q : P => zero k (ends e) q) =ᵐ[μ] fun q => σ e q • z q := by
      have hAll : ∀ᵐ q ∂μ, ∀ n, (endPiece e n).val.ofLp 0 q = α e n q • z q :=
        ae_all_iff.mpr (fun n => hEndRead e n)
      filter_upwards [hEndsRead e 0, hAll] with q hs hα
      exact hs.trans ((tsum_congr hα).trans ((hSum e q).smul_const (z q)).tsum_eq)
    let total := body + ends false + ends true
    have hTotalNorm : ‖total‖ ≤ 5 * D * ‖y‖ := calc
      _ ≤ (‖body‖ + ‖ends false‖) + ‖ends true‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
      _ ≤ (D * ‖y‖ + 2 * (D * ‖y‖)) + 2 * (D * ‖y‖) :=
        add_le_add (add_le_add hBodyBound (hEndBound false)) (hEndBound true)
      _ = _ := by ring
    have hZeroRead : zero k total = zero 2 (low y).1 := by
      apply Lp.ext
      have hL := Lp.coeFn_add (zero k body + zero k (ends false)) (zero k (ends true))
      have hR := Lp.coeFn_add (zero k body) (zero k (ends false))
      have hCalc : zero k total = zero k body + zero k (ends false) + zero k (ends true) := by
        unfold total
        rw [map_add, map_add]
      rw [hCalc]
      have hBody0 : (fun q : P => zero k body q) =ᵐ[μ] fun q => β q • z q := hBodyRead
      filter_upwards [hL,hR,hBody0,hRead false,hRead true] with q hq hq' hBody hFalse hTrue
      calc
        _ = (β q • z q + σ false q • z q) + σ true q • z q :=
          hq.trans (congrArg₂ (fun a b : Zu => a+b)
            (hq'.trans (congrArg₂ (fun a b : Zu => a+b) hBody hFalse)) hTrue)
        _ = (β q + σ false q + σ true q) • z q := by rw [add_smul, add_smul]
        _ = _ := by rw [hOne q, one_smul]
    exact ⟨total,hZeroRead,hTotalNorm⟩
  run_tac liftM (recordBoundary "SAME_TWO_END_SUMS_AND_BODY_RECOVER_NATIVE_ZERO")
  let C := 5 * D + ‖cart‖
  have hC : 0 < C := add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hD) (norm_nonneg cart)
  have hCandidate (y : X h) :
      ∃ d : Hd, Ghigh d = y ∧ toXlow d.ofLp.1 = (low y).1 ∧
        d.ofLp.2 = (low y).2 ∧ ‖d‖ ≤ C * ‖y‖ ∧
        d.ofLp.1.val.ofLp 0 = (low y).1.val.ofLp 0 := by
    obtain ⟨v, hv, hn⟩ := hPieces y
    have hxRead : v.val.ofLp 0 = (low y).1.val.ofLp 0 := hv
    have hXRead : toXlow v = (low y).1 :=
      hFaith 2 ((hXlowRead v 0).trans hxRead)
    let d : Hd := WithLp.toLp 2 (v,(low y).2)
    have hSol : Ghigh d = y := by
      apply hToLow
      calc
        toLow (Ghigh d) = Rlow (WithLp.toLp 2 (toXlow d.ofLp.1,d.ofLp.2)) := hInter d
        _ = Rlow (Rlow.symm (toLow y)) := by
          apply congrArg Rlow
          apply WithLp.ofLp_injective
          exact Prod.ext hXRead rfl
        _ = toLow y := Rlow.apply_symm_apply _
    have hCartNorm : ‖(low y).2‖ ≤ ‖cart‖ * ‖y‖ := cart.le_opNorm y
    have hd : ‖d‖ ≤ C * ‖y‖ := calc
      _ ≤ ‖v‖ + ‖(low y).2‖ := two_slot_norm_le d
      _ ≤ 5 * D * ‖y‖ + ‖cart‖ * ‖y‖ := add_le_add hn hCartNorm
      _ = _ := by dsimp only [C]; ring
    exact ⟨d,hSol,hXRead,rfl,hd,hxRead⟩
  have hHighInj : Function.Injective Ghigh := by
    intro d₁ d₂ heq
    have hh := Rlow.injective ((hInter d₁).symm.trans ((congrArg toLow heq).trans (hInter d₂)))
    have hFst := congrArg (fun d : Ld => d.ofLp.1) hh
    have hSnd := congrArg (fun d : Ld => d.ofLp.2) hh
    apply WithLp.ofLp_injective
    exact Prod.ext (hToXlow hFst) hSnd
  have hHighSurj : Function.Surjective Ghigh := by
    intro y
    obtain ⟨d, hd, _⟩ := hCandidate y
    exact ⟨d,hd⟩
  have hClosed (n : ℕ) : IsClosed ((X n : Submodule ℝ (Jet n)) : Set (Jet n)) := by
    rw [hX n]
    exact isClosed_closure
  letI : CompleteSpace (↥(X k)) := IsClosed.completeSpace_coe (hs := hClosed k)
  letI : CompleteSpace (↥(X h)) := IsClosed.completeSpace_coe (hs := hClosed h)
  let Rhigh : Hd ≃L[ℝ] X h :=
    ContinuousLinearEquiv.ofBijective Ghigh (LinearMap.ker_eq_bot.mpr hHighInj)
      (LinearMap.range_eq_top.mpr hHighSurj)
  have hRhigh : Rhigh.toContinuousLinearMap = Ghigh :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  run_tac liftM (recordBoundary "SAME_GHIGH_BIJECTIVE_ON_THE_NATIVE_DOMAINS")
  refine ⟨Rhigh,C,hRhigh,hC,?_⟩
  intro y ly hy
  obtain ⟨d,hd,hx,hb,hn,hzero⟩ := hCandidate y
  have hExact : Rhigh.symm y = d :=
    (congrArg Rhigh.symm hd).symm.trans (Rhigh.symm_apply_apply d)
  have hXmatch : toXlow hy.1 = ly.1 :=
    (congrArg (fun d : Hd => toXlow d.ofLp.1) hExact).trans hx
  have hBmatch : hy.2 = ly.2 :=
    (congrArg (fun d : Hd => d.ofLp.2) hExact).trans hb
  have hNorm : ‖Rhigh.symm y‖ ≤ C * ‖y‖ := hExact.symm ▸ hn
  have hZero : hy.1.val.ofLp 0 = ly.1.val.ofLp 0 :=
    (congrArg (fun d : Hd => d.ofLp.1.val.ofLp 0) hExact).trans hzero
  refine ⟨hXmatch,hBmatch,hNorm,hZero,?_⟩
  intro T hT
  have hLower : restrict 2 k h2 hy.1 = ly.1 :=
    (hXlowCanon hy.1).symm.trans hXmatch
  exact (hPhys 2 k h2 hy.1 T).mp (hLower.symm ▸ hT)

run_cmd recordBoundary "EXACT_GLOBAL_HIGH_INVERSE_AND_PHYSICAL_REALIZATION"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeHighPatchesReturnTheSameGlobalScalarInverse
