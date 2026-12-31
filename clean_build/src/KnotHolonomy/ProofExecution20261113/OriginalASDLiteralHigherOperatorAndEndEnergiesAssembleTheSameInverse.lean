import KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeHighPatchesReturnTheSameGlobalScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalHighEndReturnEnergiesSumAgainstTheActualInputJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option linter.unusedTactic false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLiteralHigherOperatorAndEndEnergiesAssembleTheSameInverse

universe u


private theorem restricted_l2_sq_norm {M F : Type*} [MeasurableSpace M]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure M}
    (u : Lp F 2 μ) (v : M → F) (h : (fun q : M => u q) =ᵐ[μ] v) :
    ‖u‖ ^ 2 = ∫ q : M, ‖v q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with q hq
  rw [real_inner_self_eq_norm_sq, hq]


private def recordAssemblyBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn ("B1513: " ++ stage)
  out.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e7a1f28c263a_B1513_BOUNDARIES.log" .append fun log => do
      log.putStrLn stage
      log.flush

run_cmd recordAssemblyBoundary "IMPORTS_READY"

private theorem bounded_two_factor_norm_sq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y →L[ℝ] WithLp 2 (X × ℝ)) (y : Y) :
    ‖(WithLp.ofLp (L y)).1‖^2 ≤ (‖L‖ * ‖y‖)^2 ∧
      (WithLp.ofLp (L y)).2^2 ≤ (‖L‖ * ‖y‖)^2 := by
  have hNorm : ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
  have hM : 0 ≤ ‖L‖ * ‖y‖ := mul_nonneg (norm_nonneg L) (norm_nonneg y)
  have hFirst : ‖(WithLp.ofLp (L y)).1‖ ≤ ‖L‖ * ‖y‖ :=
    (WithLp.norm_fst_le X (L y)).trans hNorm
  have hSecond : |(WithLp.ofLp (L y)).2| ≤ ‖L‖ * ‖y‖ :=
    (WithLp.norm_snd_le X (L y)).trans hNorm
  exact ⟨(sq_le_sq₀ (norm_nonneg _) hM).mpr hFirst,
    by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr hSecond⟩

private theorem uniform_square_bound {K M r x c C d : ℝ}
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hD : Real.sqrt (K * (2 + 2 * M^2 + M^2 * C)) ≤ d)
    (hx : x^2 ≤ (M*r)^2) (hc : c^2 ≤ (M*r)^2) :
    K * (2*r^2 + 2*x^2 + c^2*C) ≤ (d * r)^2 := calc
  _ ≤ K * (2*r^2 + 2*(M*r)^2 + (M*r)^2*C) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl (2*r^2)) (mul_le_mul_of_nonneg_left hx (by norm_num : 0 ≤ (2 : ℝ))))
        (mul_le_mul_of_nonneg_right hc hC)) hK
  _ = (K * (2 + 2 * M^2 + M^2 * C)) * r^2 := by ring
  _ = (Real.sqrt (K * (2 + 2 * M^2 + M^2 * C)) * r)^2 := by
    have hE : 0 ≤ K * (2 + 2 * M^2 + M^2*C) := by positivity
    rw [mul_pow,Real.sq_sqrt hE]
  _ ≤ _ :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hr) (mul_nonneg hd hr)).mpr
      (mul_le_mul_of_nonneg_right hD hr)

private theorem one_side_energy_le {v : Bool × ℕ → ℝ}
    (hn : ∀ p, 0 ≤ v p) (hs : Summable v) (e : Bool) :
    Summable (fun m => v (e,m)) ∧ (∑' m, v (e,m)) ≤ ∑' p, v p := by
  let side : ℕ → Bool × ℕ := fun m => (e,m)
  have hInj : Function.Injective side := fun _ _ ht => congrArg Prod.snd ht
  have hSumSide : Summable (v ∘ side) := hs.comp_injective hInj
  exact ⟨hSumSide,Summable.tsum_le_tsum_of_inj side hInj (fun p _ => hn p)
    (fun _ => le_rfl) hSumSide hs⟩

run_cmd recordAssemblyBoundary "GENERIC_SQUARE_ESTIMATES"

set_option linter.style.haveILetI false in
set_option maxHeartbeats 2500000 in
private theorem uniform_supported_returns :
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
  let μ := S.measure;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    let strip := fun (e : Bool) (m : ℕ) => {q : P | q ∈ region e ∧
      readTime e q ∈ Set.Ioo ((5/4 : ℝ) + m) (13/4 + m)};
    let shell : Finset (Bool × ℕ) := {(false,0),(false,1)};
    let s := S.order;
    let h := s-1;
    let k := s+1;
    let Jet := fun p r : ℕ => ASDDomains.JetSpace μ p r;
    ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)) (a : Jet 1 s)
      (loY : X h →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0)
      (β : P → ℝ) (α : Bool → ℕ → P → ℝ) (Dbody Dend : ℝ),
      0 < Dbody → 0 < Dend →
      let inputEnergy := fun (y : X h) (x : X 2) (c₀ : ℝ) (e : Bool) (m : ℕ) =>
        (∑ j : Fin (h+1), ∫ q in strip e m, ‖y.val.ofLp j q‖^2 ∂μ) +
        (∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
        c₀^2 * ((∑ j : Fin (s+1), ∫ q in strip e m, ‖a.ofLp j q‖^2 ∂μ) +
          if (e,m) ∈ shell then (1 : ℝ) else 0);
      (∀ y : X h,
        let low := WithLp.ofLp (Rlow.symm (loY y));
        let z := fun q : P => low.1.val.ofLp 0 q;
        ∃ (body : X k) (endPiece : Bool → ℕ → X k),
          ‖body‖ ≤ Dbody * ‖y‖ ∧
          ((fun q : P => body.val.ofLp 0 q) =ᵐ[μ] fun q => β q • z q) ∧
          (∀ e m (j : Fin (k+1)), ∀ᵐ q ∂μ,
            q ∉ strip e m → (endPiece e m).val.ofLp j q = 0) ∧
          (∀ e m, (fun q : P => (endPiece e m).val.ofLp 0 q) =ᵐ[μ]
            fun q => α e m q • z q) ∧
          ∀ e m, ‖endPiece e m‖^2 ≤ Dend * inputEnergy y low.1 low.2 e m) →
      ∃ D > (0 : ℝ), ∀ y : X h,
        let low := WithLp.ofLp (Rlow.symm (loY y));
        let z := fun q : P => low.1.val.ofLp 0 q;
        ∃ (body : X k) (endPiece : Bool → ℕ → X k),
          ‖body‖ ≤ D * ‖y‖ ∧
          (∀ e, Summable (fun m => ‖endPiece e m‖^2) ∧
            (∑' m, ‖endPiece e m‖^2) ≤ (D * ‖y‖)^2) ∧
          ((fun q : P => body.val.ofLp 0 q) =ᵐ[μ] fun q => β q • z q) ∧
          (∀ e m (j : Fin (k+1)), ∀ᵐ q ∂μ,
            q ∉ strip e m → (endPiece e m).val.ofLp j q = 0) ∧
          ∀ e m, (fun q : P => (endPiece e m).val.ofLp 0 q) =ᵐ[μ]
            fun q => α e m q • z q := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  letI : BorelSpace P := ⟨rfl⟩

  intro μ cyl em off region readTime hOpen hDisj hRegion hHeight hReadCont
    strip shell s h k Jet X a loY Rlow β α Dbody Dend hDbody hDend inputEnergy hPatch
  run_tac liftM (recordAssemblyBoundary "ENERGY_CONTEXT")
  let lowMap := Rlow.symm.toContinuousLinearMap.comp loY
  run_tac liftM (recordAssemblyBoundary "LOW_MAP_BOUND")
  let M₀ := ‖lowMap‖
  let C₀ := 2 * ‖a‖^2 + 2
  let Ebound := Dend * (2 + 2 * M₀^2 + M₀^2 * C₀)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let D := Dbody + Real.sqrt Ebound + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hBD : Dbody ≤ D := by dsimp [D]; linarith [Real.sqrt_nonneg Ebound]
  have hSqrtD : Real.sqrt Ebound ≤ D := by dsimp [D]; linarith
  run_tac liftM (recordAssemblyBoundary "SAME_UNIFORM_BOUND")
  have hReturns (y : X h) :
      let low := WithLp.ofLp (Rlow.symm (loY y));
      let z := fun q : P => low.1.val.ofLp 0 q;
      ∃ (body : X k) (endPiece : Bool → ℕ → X k),
        ‖body‖ ≤ D * ‖y‖ ∧
        (∀ e, Summable (fun m => ‖endPiece e m‖^2) ∧
          (∑' m, ‖endPiece e m‖^2) ≤ (D * ‖y‖)^2) ∧
        ((fun q : P => body.val.ofLp 0 q) =ᵐ[μ] fun q => β q • z q) ∧
        (∀ e m (j : Fin (k+1)), ∀ᵐ q ∂μ,
          q ∉ strip e m → (endPiece e m).val.ofLp j q = 0) ∧
        ∀ e m, (fun q : P => (endPiece e m).val.ofLp 0 q) =ᵐ[μ]
          fun q => α e m q • z q := by
    let low := WithLp.ofLp (Rlow.symm (loY y))
    obtain ⟨body, piece, hBody, hBodyRead, hSupp, hPieceRead, hEnergy⟩ := hPatch y
    run_tac liftM (recordAssemblyBoundary "ACTUAL_PATCH_INPUT")
    obtain ⟨Yr, Xr, Ar, hYr, hXr, hAr, hJoint⟩ :=
      OriginalASDLocalHighEndReturnEnergiesSumAgainstTheActualInputJets.the_actual_high_scalar_end_pieces_have_a_joint_square_energy_bound S region readTime hOpen hDisj hRegion hHeight hReadCont
        y.val low.1.val a
    run_tac liftM (recordAssemblyBoundary "JOINT_ENERGY_PARENT")
    let u (p : Bool × ℕ) : Jet 0 k := (piece p.1 p.2).val
    have hYsq (e : Bool) (m : ℕ) (j : Fin (h+1)) :
        ‖Yr j (e,m)‖ ^ 2 = ∫ q in strip e m, ‖y.val.ofLp j q‖ ^ 2 ∂μ :=
      restricted_l2_sq_norm _ _ (hYr j (e,m))
    have hXsq (e : Bool) (m : ℕ) (j : Fin 3) :
        ‖Xr j (e,m)‖ ^ 2 = ∫ q in strip e m, ‖low.1.val.ofLp j q‖ ^ 2 ∂μ :=
      restricted_l2_sq_norm _ _ (hXr j (e,m))
    have hAsq (e : Bool) (m : ℕ) (j : Fin (s+1)) :
        ‖Ar j (e,m)‖ ^ 2 = ∫ q in strip e m, ‖a.ofLp j q‖ ^ 2 ∂μ :=
      restricted_l2_sq_norm _ _ (hAr j (e,m))
    have hEnergies (p : Bool × ℕ) : ‖u p‖^2 ≤ Dend *
        ((∑ j, ‖Yr j p‖^2) + (∑ j, ‖Xr j p‖^2) +
          low.2^2 * ((∑ j, ‖Ar j p‖^2) + (if p ∈ shell then (1 : ℝ) else 0))) := by
      rcases p with ⟨e,m⟩
      have hY : (∑ j, ‖Yr j (e,m)‖^2) =
          (∑ j : Fin (h+1), ∫ q in strip e m, ‖y.val.ofLp j q‖^2 ∂μ) :=
        Finset.sum_congr rfl (fun j _ => hYsq e m j)
      have hX : (∑ j, ‖Xr j (e,m)‖^2) =
          (∑ j : Fin 3, ∫ q in strip e m, ‖low.1.val.ofLp j q‖^2 ∂μ) :=
        Finset.sum_congr rfl (fun j _ => hXsq e m j)
      have hA : (∑ j, ‖Ar j (e,m)‖^2) =
          (∑ j : Fin (s+1), ∫ q in strip e m, ‖a.ofLp j q‖^2 ∂μ) :=
        Finset.sum_congr rfl (fun j _ => hAsq e m j)
      rw [hY,hX,hA]
      exact hEnergy e m
    run_tac liftM (recordAssemblyBoundary "SAME_PHYSICAL_STRIP_INTEGRALS")
    obtain ⟨hSummable, hTotal⟩ := hJoint low.2 Dend hDend.le u hEnergies
    run_tac liftM (recordAssemblyBoundary "LOCAL_ENERGY_TO_JOINT_SUM")
    have hLowBound := bounded_two_factor_norm_sq (X := ↥(X 2)) (Y := ↥(X h)) lowMap y
    run_tac liftM (recordAssemblyBoundary "LOW_PAIR_SQUARED")
    have hFirstSq : ‖low.1‖^2 ≤ (M₀ * ‖y‖)^2 := hLowBound.1
    have hSecondSq : low.2^2 ≤ (M₀ * ‖y‖)^2 := hLowBound.2
    have hScalarBound : Dend * (2*‖y‖^2 + 2*‖low.1‖^2 + low.2^2*C₀) ≤ (D * ‖y‖)^2 :=
      uniform_square_bound (K := Dend) (M := M₀) (r := ‖y‖) (x := ‖low.1‖)
        (c := low.2) (C := C₀) (d := D) hDend.le (norm_nonneg y) hC₀ hD.le hSqrtD hFirstSq hSecondSq
    run_tac liftM (recordAssemblyBoundary "SCALAR_ENERGY_COMPARISON")
    have hTotalD : (∑' p, ‖u p‖^2) ≤ (D * ‖y‖)^2 := hTotal.trans hScalarBound
    run_tac liftM (recordAssemblyBoundary "GLOBAL_ENERGY_BOUND")
    refine ⟨body,piece,?_,?_,?_,?_,?_⟩
    · exact hBody.trans (mul_le_mul_of_nonneg_right hBD (norm_nonneg y))
    · run_tac liftM (recordAssemblyBoundary "ASYMPTOTIC_SIDE_ESTIMATE_GOAL")
      intro e
      have hSide := one_side_energy_le (v := fun p : Bool × ℕ => ‖u p‖^2)
        (fun p => sq_nonneg ‖u p‖) hSummable e
      run_tac liftM (recordAssemblyBoundary "SIDE_ENERGY_SUMS")
      change Summable (fun m => ‖u (e,m)‖^2) ∧
        (∑' m, ‖u (e,m)‖^2) ≤ (D * ‖y‖)^2
      exact ⟨hSide.1,hSide.2.trans hTotalD⟩
    · exact hBodyRead
    · exact hSupp
    · exact hPieceRead
  exact ⟨D, hD, hReturns⟩

run_cmd recordAssemblyBoundary "UNIFORM_SUPPORTED_RETURNS"

set_option linter.style.haveILetI false in
theorem the_same_original_higher_operator_gives_the_inverse_from_actual_supported_local_returns :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    (∀ e, ∃ z : cyl, off e z) →
    (∀ (e : Bool) (m : ℕ),
      let Am := em e '' {z : cyl | z.2.val ∈ Icc ((3 / 2 : ℝ)+m) (3+m)};
      let Bm := em e '' {z : cyl | z.2.val ∈ Ioo ((5 / 4 : ℝ)+m) (13/4+m)};
      IsCompact Am ∧ IsOpen Bm ∧ Am ⊆ Bm) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      let Δref := scalarNativeDeltaCore E S.adjoint g S.reference.val.val Dref;
      let J := S.adjoint;
      let μ := S.measure;
      let Aref := S.reference.val.val;
      let b := ASDDomains.coefficientBasis;
      let Tensor := ASDAdjoint.CovariantTensor E;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Sob := fun p k : ℕ => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
      let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let jet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
      let phys := fun (p k : ℕ) (a : Sob p k) (u : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a u;
      let scalar := fun (u : Tensor 0) (q : P) => S.weight q • u q;
      let invScale := fun (u : Tensor 0) (q : P) => (S.weight q)⁻¹ • u q;
      let coeff := fun (u : Tensor 0) (j : ℕ) =>
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) u j;
      let s := S.order;
      let k := s+1;
      let h := s-1;
      ∀ (h2 : 2 ≤ k) (q₀ : P) (model : ASDAdjoint.ModelIdentification)
        (XA : Submodule ℝ (Jet 1 s)) (hXA : (XA : Set (Jet 1 s)) = Native 1 s),
        ∀ (aH : XA) (aRef : Tensor 1),
          phys 1 s ⟨aH.val,by
            change aH.val ∈ Native 1 s
            rw [← hXA]
            exact aH.property⟩ aRef →
          CovariantSobolev.SmoothTensor ad aRef →
          let Ac := ASDAdjoint.addToConnection E Aref aRef;
          ∀ DA : ASDAdjoint.NativeAdjointConnection E J Ac,
          let ΔA := scalarNativeDeltaCore E J g Ac DA;
          ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)),
            ∀ (hX : ∀ j, (X j : Set (Jet 0 j)) = Native 0 j),
            ∀ (loX : X k →L[ℝ] X 2) (loY : X h →L[ℝ] X 0),
              (∀ x (i : Fin 3), (loX x).val.ofLp i =
                x.val.ofLp (Fin.castLE (Nat.succ_le_succ h2) i)) →
              (∀ y, (loY y).val.ofLp 0 = y.val.ofLp 0) →
              ∀ (encY : X 0 ≃ₜ Sob 0 0) (readY : X 0 → Tensor 0),
                (∀ y, (encY y).val = y.val) → (∀ y, phys 0 0 (encY y) (readY y)) →
                (∀ y z (c : ℝ), readY (y+c•z) = readY y+c•readY z) →
                ∀ (Nref L₀ : X 2 →L[ℝ] X 0)
                  (gRef gR : ℝ →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0),
                  (∀ (u : Core 0 2) (x : X 2), x.val = jet 0 2 u →
                    ∃ out : Core 0 0, out.val.val = invScale (Δref (scalar u.val.val)) ∧ (Nref x).val = jet 0 0 out) →
                  (∀ (u : Core 0 2) (x : X 2), x.val = jet 0 2 u →
                    ∀ᵐ q ∂μ, readY (L₀ x) q 0 = ΔA (scalar u.val.val) q 0) →
                  (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
                  (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) →
                  (∀ d : WithLp 2 (X 2 × ℝ), Rlow d = L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
                  let M := Completion.Ambient disk;
                  let Time := Completion.PositiveTime;
                  let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
                  let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
                  let Am := fun e m => em e '' {z : UnitS3 × Time | z.2.val ∈ A m};
                  let Bm := fun e m => em e '' {z : UnitS3 × Time | z.2.val ∈ B m};
                  let tr := Real.smoothTransition;
                  let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * tr (t - 2));
                  let residual := fun t : ℝ => Real.cos ((Real.pi / 2) * tr (t - 2));
                  let step := fun t : ℝ => tr (2 * (t - 3 / 2));
                  let b := fun (m : ℕ) (t : ℝ) => step (t-m) - step (t-(m+1 : ℕ));
                  let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (p.val+1) * b m t;
                  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ)
                    (localCut : Bool → Fin 2 → ℕ → M → ℝ),
                    (∀ e, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (endWeight e)) ∧
                    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
                    (∀ e (z : UnitS3 × Time), endWeight e (em e z) = cut z.2.val ∧
                      endWeight (!e) (em e z) = 0 ∧ bodyWeight (em e z) = residual z.2.val) ∧
                    (∀ x ∉ Set.range (em false) ∪ Set.range (em true), bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
                    (∀ e p m, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (localCut e p m) ∧
                      HasCompactSupport (localCut e p m) ∧ tsupport (localCut e p m) ⊆ Am e m ∧
                      (∀ x : M, 0 ≤ localCut e p m x ∧ localCut e p m x ≤ 1) ∧
                      (∀ z : UnitS3 × Time, localCut e p m (em e z) = c p m z.2.val) ∧
                      (∀ x ∉ Am e m, localCut e p m x = 0)) ∧
                    (∀ e p x, HasSum (fun m : ℕ => localCut e p m x) (endWeight e x ^ (p.val+1))) ∧
                    (∀ x : M, bodyWeight x ^ 2 +
                      (∑' m, localCut false (1 : Fin 2) m x) + (∑' m, localCut true (1 : Fin 2) m x) = 1) ∧
                    (∀ (s : Completion.Surface disk) e p m,
                      let C := S.atlas.charts s;
                      let U := ASDGeometry.uniformizingSource G ν C.chart;
                      let F := ASDGeometry.uniformizingMap G ν C.chart;
                      let O := U ∩ F ⁻¹' (em e '' {z : UnitS3 × Time | 1 < z.2.val});
                      let lift := (localCut e p m) ∘ F;
                      IsOpen O ∧ ContDiffOn ℝ ∞ (actualCompletedHeight disk ∘ F) O ∧ ContDiffOn ℝ ∞ lift U ∧
                      EqOn lift (c p m ∘ actualCompletedHeight disk ∘ F) O ∧
                      (∀ z ∈ U, F z ∉ Am e m → lift z = 0) ∧
                      ∀ j : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν j) lift U) ∧
                    let β := fun q : P => (bodyWeight q.val)^2;
                    let α := fun e n (q : P) => localCut e (1 : Fin 2) n q.val;
                    let σ := fun e (q : P) => (endWeight e q.val)^2;
                    let strip := fun (e : Bool) (m : ℕ) => {q : P | q ∈ region e ∧
                      readTime e q ∈ Set.Ioo ((5/4 : ℝ) + m) (13/4 + m)};
                    let shell : Finset (Bool × ℕ) := {(false,0),(false,1)};
                    let inputEnergy := fun (y : X h) (x : X 2) (c₀ : ℝ) (e : Bool) (m : ℕ) =>
                      (∑ j : Fin (h+1), ∫ q in strip e m, ‖y.val.ofLp j q‖^2 ∂μ) +
                      (∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
                      c₀^2 * ((∑ j : Fin (s+1), ∫ q in strip e m, ‖aH.val.ofLp j q‖^2 ∂μ) +
                        if (e,m) ∈ shell then (1 : ℝ) else 0);
                      ∀ (Dbody Dend : ℝ), 0 < Dbody → 0 < Dend →
                        (∀ y : X h,
                          let low := WithLp.ofLp (Rlow.symm (loY y));
                          let z := fun q : P => low.1.val.ofLp 0 q;
                          ∃ (body : X k) (endPiece : Bool → ℕ → X k),
                            ‖body‖ ≤ Dbody * ‖y‖ ∧
                            ((fun q : P => body.val.ofLp 0 q) =ᵐ[μ] fun q => β q • z q) ∧
                            (∀ e m (j : Fin (k+1)), ∀ᵐ q ∂μ,
                              q ∉ strip e m → (endPiece e m).val.ofLp j q = 0) ∧
                            (∀ e m, (fun q : P => (endPiece e m).val.ofLp 0 q) =ᵐ[μ]
                              fun q => α e m q • z q) ∧
                            ∀ e m, ‖endPiece e m‖^2 ≤ Dend * inputEnergy y low.1 low.2 e m) →
                        ∃ (Ghigh : WithLp 2 (X k × ℝ) →L[ℝ] X h)
                          (Rhigh : WithLp 2 (X k × ℝ) ≃L[ℝ] X h) (C : ℝ),
                          Rhigh.toContinuousLinearMap = Ghigh ∧ 0 < C ∧
                          (∀ d, loY (Ghigh d) =
                            Rlow (WithLp.toLp 2 (loX (WithLp.ofLp d).1,(WithLp.ofLp d).2))) ∧
                          (∀ (u : Core 0 k) (x : X k), x.val = jet 0 k u →
                            ∀ c : ℝ,
                              (fun q : P => (Ghigh (WithLp.toLp 2 (x,c))).val.ofLp 0 q) =ᵐ[μ]
                                coeff (invScale (ΔA (scalar u.val.val) + ΔA (c • cR))) 0) ∧
                          ∀ y : X h,
                            let low := WithLp.ofLp (Rlow.symm (loY y));
                            let high := WithLp.ofLp (Rhigh.symm y);
                            loX high.1 = low.1 ∧ high.2 = low.2 ∧
                            ‖Rhigh.symm y‖ ≤ C * ‖y‖ ∧
                            high.1.val.ofLp 0 = low.1.val.ofLp 0 ∧
                            ∀ T : Tensor 0,
                              phys 0 2 ⟨low.1.val,by
                                change low.1.val ∈ Native 0 2
                                rw [← hX 2]
                                exact low.1.property⟩ T →
                              phys 0 k ⟨high.1.val,by
                                change high.1.val ∈ Native 0 k
                                rw [← hX k]
                                exact high.1.property⟩ T := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  letI : BorelSpace P := ⟨rfl⟩

  intro E g Dref ad Adj Tan AdjMap TanMap hAdj hTan hGeom hRegular cyl em off
    region readTime hOpen hDisj hRegion hTime hHeight hReadCont hNonempty hShells
    ζ hζ hζPar χ cR Δref J μ Aref b Tensor Jet Native Sob Core jet phys scalar invScale coeff
    s k h h2 q₀ model XA hXA aH aRef hPhysARef haRef Ac DA ΔA X hX
    loX loY hLoX hLoY encY readY hEnc hPhysY hReadLin Nref L₀ gRef gR Rlow
    hNrefCore hLcore hGRef hGR hLowOp M Time A B Am Bm tr cut residual step part c
  obtain ⟨endWeight, bodyWeight, localCut, hEndSmooth, hBodySmooth, hCompact, hOn, hOutside,
    hLocal, hSum, hOne, hCover⟩ :=
    (OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights S hGeom).2
  refine ⟨endWeight, bodyWeight, localCut, hEndSmooth, hBodySmooth, hCompact, hOn, hOutside,
    hLocal, hSum, hOne, hCover, ?_⟩
  intro β α σ strip shell inputEnergy Dbody Dend hDbody hDend hPatch
  run_tac liftM (recordAssemblyBoundary "PHYSICAL_CUTOFFS")
  obtain ⟨Ghigh, hSquare, hCore⟩ :=
    OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator.the_original_higher_extended_action_has_the_same_low_operator_and_physical_core_value S hAdj hTan hGeom hRegular region readTime hOpen hDisj hRegion hTime
      hHeight hReadCont hNonempty hShells ζ hζ hζPar h2 q₀ model XA hXA aH aRef hPhysARef
      haRef DA X hX loX loY hLoX hLoY encY readY hEnc hPhysY hReadLin Nref L₀ gRef gR Rlow
      hNrefCore hLcore hGRef hGR hLowOp
  run_tac liftM (recordAssemblyBoundary "ACTUAL_HIGH_OPERATOR")
  obtain ⟨hStrip, hOverlap, _⟩ :=
    OriginalASDTranslatedEndStripsHaveTheirSameNativeJetEnergyBound.the_actual_two_end_strips_have_overlap_two_and_square_summable_native_jet_reads S region readTime hOpen hDisj hRegion hHeight hReadCont
  have hPatchMeas (e : Bool) (m : ℕ) : MeasurableSet (strip e m) := hStrip (e,m)
  have hOverlapSide (e : Bool) (q : P) (I : Finset ℕ)
      (hI : ∀ m ∈ I, q ∈ strip e m) : I.card ≤ 2 := by
    let emb : ℕ ↪ Bool × ℕ := ⟨fun m => (e,m), fun _ _ ht => congrArg Prod.snd ht⟩
    have hs : ∀ p ∈ I.map emb, q ∈ strip p.1 p.2 := by
      intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hp
      exact hI m hm
    have hc := hOverlap q (I.map emb) hs
    simpa only [Finset.card_map] using hc
  have hSumP (e : Bool) (q : P) : HasSum (fun m => α e m q) (σ e q) :=
    hSum e (1 : Fin 2) q.val
  have hOneP (q : P) : β q + σ false q + σ true q = 1 := by
    rw [← (hSumP false q).tsum_eq, ← (hSumP true q).tsum_eq]
    exact hOne q.val
  obtain ⟨D, hD, hReturns⟩ :=
    uniform_supported_returns S region readTime hOpen hDisj hRegion hHeight hReadCont
      X aH.val loY Rlow β α Dbody Dend hDbody hDend hPatch
  run_tac liftM (recordAssemblyBoundary "ACTUAL_END_RETURNS")
  obtain ⟨Rhigh, C, hCLM, hC, hInverse⟩ :=
    OriginalASDNativeHighPatchesReturnTheSameGlobalScalarInverse.the_same_native_body_and_two_end_high_returns_assemble_the_original_scalar_inverse S hGeom X hX h2 loY loX hLoY hLoX Rlow Ghigh hSquare
      strip hPatchMeas hOverlapSide β α σ hSumP hOneP D hD hReturns
  exact ⟨Ghigh, Rhigh, C, hCLM, hC, hSquare, hCore, hInverse⟩

run_cmd recordAssemblyBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLiteralHigherOperatorAndEndEnergiesAssembleTheSameInverse
