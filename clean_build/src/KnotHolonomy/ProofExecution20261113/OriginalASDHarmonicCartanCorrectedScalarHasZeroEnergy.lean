import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestHasActualDeletedAxisH1Approximants
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAmbientTimeCutoffsHaveCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDHarmonicTimeCutoffGreenPassesFromActualCoreTests
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanEnergyVanishesFromItsActualSignedCutoffIdentities
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCorrectedScalarHasLocalL2OnItsActualFiniteEndBands

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDHarmonicCartanCorrectedScalarHasZeroEnergy

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1066:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d2fa3de84d24_B1066_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
theorem the_same_original_harmonic_cartan_corrected_scalar_has_zero_energy_from_its_actual_time_cutoffs :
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
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let Vadj := ASDAdjoint.Fiber E;
  let Fadj := ASDAdjoint.AdjointModel;
  (∀ a : P,
    @Measurable P (Fadj →L[ℝ] Fadj) (borel P) (borel (Fadj →L[ℝ] Fadj))
      (fun q : P => ((trivializationAt Fadj Vadj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Fadj Vadj a).symmL ℝ q))) →
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let Δ := scalarNativeDeltaCore E J g A.val.val DA;
    let ad := ASDAdjoint.AdjointModel;
    let β := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let iso := originalScalarGradientCoefficientIsometry r;
    let zero := fun (T : ASDAdjoint.CovariantTensor E 0) =>
      CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (0 : ℕ);
    let grad := fun (T : ASDAdjoint.CovariantTensor E 0) (p : P) =>
      iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (1 : ℕ) p);
    let cyl := UnitS3 × Completion.PositiveTime;
    let off := fun e (z : cyl) =>
      ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
    ∀ (region : Bool → Set P) (time : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
        time e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (time e)) →
      let step : Bool → ℝ → P → ℝ := by
        classical
        exact fun e a q =>
          if q ∈ region e then Real.smoothTransition (time e q - a) else 0;
      let χ : ℕ → P → ℝ := fun n q =>
        1 - step false (3+(n : ℝ)) q - step true (3+(n : ℝ)) q;
      ∀ (T V ζ : ASDAdjoint.CovariantTensor E 0) (c : ℝ),
        T = (fun q => V q + c • (step false 2 q • ζ q)) →
        (∀ q ∈ region false, ‖zero ζ q‖ ≤ 1) →
        CovariantSobolev.SmoothTensor ad T →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
        MemLp (zero V) 2 μ → MemLp (grad T) 2 μ →
        (∀ᵐ q ∂μ, Δ T q 0 = 0) →
        let cut := fun (n : ℕ) (p : P) => iso (WithLp.toLp 2
          (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
            mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) *
              zero T p ((fun j => Fin.elim0 j), i.2)));
        let flux := fun (n : ℕ) (q : P) => χ n q * inner ℝ (grad T q) (cut n q);
        let energy := fun (n : ℕ) (q : P) => (χ n q)^2 * ‖grad T q‖^2;
        (∀ n, Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
          (∫ q : P, energy n q ∂μ) = -2 * ∫ q : P, flux n q ∂μ) ∧
        Tendsto (fun n => ∫ q : P, flux n q ∂μ) atTop (𝓝 0) ∧
        (∫ q : P, ‖grad T q‖^2 ∂μ) = 0 ∧
        (∀ᵐ q ∂μ, grad T q = 0) := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let X := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  dsimp only
  intro hTan hAdj hS A DA region time hOpen hDisjoint hRegion hTime hTimeMeas T V ζ c
    hTValue hζ hT hOrb hV₂ hGrad₂ hΔ
  let ad := ASDAdjoint.AdjointModel
  let β := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let iso := originalScalarGradientCoefficientIsometry r
  let ambient : P → X := fun p => p.val
  let zero := fun (Z : ASDAdjoint.CovariantTensor E 0) =>
    CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) Z (0 : ℕ)
  let grad := fun (Z : ASDAdjoint.CovariantTensor E 0) (p : P) =>
    iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) Z (1 : ℕ) p)
  let step : Bool → ℝ → P → ℝ := fun e a p =>
    if p ∈ region e then Real.smoothTransition (time e p - a) else 0
  let χ : ℕ → P → ℝ := fun n p =>
    1 - step false (3+(n : ℝ)) p - step true (3+(n : ℝ)) p
  let cut := fun (a : P → ℝ) (p : P) => iso (WithLp.toLp 2
    (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
      mvfderiv (𝓡 4) a p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) *
        zero T p ((fun j => Fin.elim0 j), i.2)))
  let flux := fun (a : P → ℝ) (p : P) => a p * inner ℝ (grad T p) (cut a p)
  let energy := fun (a : P → ℝ) (p : P) => (a p)^2 * ‖grad T p‖^2
  change (∀ n, Integrable (flux (χ n)) μ ∧ Integrable (energy (χ n)) μ ∧
      (∫ p, energy (χ n) p ∂μ) = -2 * ∫ p, flux (χ n) p ∂μ) ∧
    Tendsto (fun n => ∫ p, flux (χ n) p ∂μ) atTop (𝓝 0) ∧
    (∫ p, ‖grad T p‖^2 ∂μ) = 0 ∧ (∀ᵐ p ∂μ, grad T p = 0)
  obtain ⟨Λ, _, hΛ, hLcut, hLχ, _, ⟨B, hB, hLUnit⟩, _⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hS region time hOpen hDisjoint hRegion hTime
  let χA : ℕ → X → ℝ := fun n x => 1 - Λ false (3+(n : ℝ)) x - Λ true (3+(n : ℝ)) x
  let χP : ℕ → P → ℝ := fun n p => χA n (ambient p)
  have hStep (e : Bool) (a : ℝ) (ha : 1 < a) (p : P) : Λ e a p.val = step e a p := by
    by_cases hp : p ∈ region e
    · obtain ⟨z, hz, htz, rfl⟩ := (hRegion e p).mp hp
      simp only [step, ite_eq_left hp, hTime e z hz htz]
      exact (hΛ e a ha).2.1 z
    · have hn : p ∉ tsupport (fun q : P => Λ e a q.val) :=
        fun hs => hp ((hLcut e a ha).2.1 hs)
      have hz : (fun q : P => Λ e a q.val) p = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun q : P => Λ e a q.val) hn
      simpa only [step, ite_eq_right hp] using hz
  have ha (n : ℕ) : (1 : ℝ) < 3 + (n : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hχEq (n : ℕ) : χP n = χ n := by
    funext p
    change 1 - Λ false (3+(n : ℝ)) p.val - Λ true (3+(n : ℝ)) p.val =
      1 - step false (3+(n : ℝ)) p - step true (3+(n : ℝ)) p
    rw [hStep false _ (ha n) p, hStep true _ (ha n) p]
  have hSmooth (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χP n) := (hLχ n).1
  have hRange (n : ℕ) (p : P) : 0 ≤ χP n p ∧ χP n p ≤ 1 := (hLχ n).2.1 p
  have hDerivative (n : ℕ) (i : Fin 4) (p : P) :
      |mvfderiv (𝓡 4) (χP n) p (CovariantSobolev.metricFrame g p i)| ≤ B :=
    hLUnit n p _ (original_preferred_metric_frame_has_native_unit_length g p i)
  run_tac liftM (recordBoundary "SAME_PHYSICAL_TIME_CUTOFF_AND_TANGENT_BOUND")
  have hGreen (n : ℕ) : Integrable (flux (χ n)) μ ∧ Integrable (energy (χ n)) μ ∧
      (∫ p, energy (χ n) p ∂μ) = -2 * ∫ p, flux (χ n) p ∂μ := by
    obtain ⟨_, hχAS, hχAC, hSupport, hEndBand⟩ :=
      OriginalASDSameAmbientTimeCutoffsHaveCompactSupport.the_same_two_original_ambient_time_profiles_give_a_smooth_compact_cutoff
        disk G (3+(n : ℝ)) (ha n) (fun e => Λ e (3+(n : ℝ))) (fun e => hΛ e _ (ha n))
    let s : Set P := ambient ⁻¹' tsupport (χA n)
    have hsClosed : IsClosed s :=
      (show IsClosed (tsupport (χA n)) from isClosed_closure).preimage continuous_subtype_val
    have hs : @MeasurableSet P (borel P) s :=
      @IsClosed.measurableSet P s _ (borel P) (by infer_instance) hsClosed
    have hTimeUpper (q : P) (hq : q ∈ s) (hqe : q ∈ region false) :
        time false q ≤ 4 + (n : ℝ) := by
      obtain ⟨z, hz, htz, heq⟩ := (hRegion false q).mp hqe
      have hCE := hSupport hq
      have hPoint : ASDGeometry.openEndMap (d := disk) false z = ambient q :=
        congrArg ambient heq
      rw [← hPoint] at hCE
      have hzTime := (hEndBand false z).mp hCE
      rw [← heq, hTime false z hz htz]
      linarith
    have hM : (2 : ℝ) ≤ 4 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hZeroK : MemLp (zero T) 2 (μ.restrict s) :=
      OriginalASDCartanCorrectedScalarHasLocalL2OnItsActualFiniteEndBands.the_same_cartan_corrected_zero_jet_is_l2_on_the_original_restricted_finite_time_band
        S hAdj hS A DA region time hOpen hDisjoint hRegion hTime hTimeMeas
        T V ζ c hTValue hζ hT hV₂ (4+(n : ℝ)) hM s hs hTimeUpper
    have hGradK : MemLp (grad T) 2 (μ.restrict s) :=
      hGrad₂.mono_measure Measure.restrict_le_self
    run_tac liftM (recordBoundary "LITERAL_SUPPORT_SUPPLIES_LOCAL_TWO_JETS")
    obtain ⟨_, _, hGradU, W, hSupportW, _, _, hLimW⟩ :=
      OriginalAmbientCutoffTestHasActualDeletedAxisH1Approximants.the_same_ambient_cutoff_test_has_actual_deleted_axis_approximation_in_both_jets
        S hTan hS A DA (χA n) hχAS hχAC (hRange n) ⟨B,hB.le,hDerivative n⟩
        T hT hOrb hZeroK hGradK
    have hSigned :=
      OriginalASDHarmonicTimeCutoffGreenPassesFromActualCoreTests.the_same_harmonic_scalar_cutoff_has_its_green_flux_from_actual_core_approximation
        S hTan hS A DA T (χP n) hT (hSmooth n) (hRange n) hGrad₂ hΔ hGradU
        ⟨W, fun m => (hSupportW m).1, hLimW⟩
    rw [← hχEq n]
    exact hSigned.2.2
  run_tac liftM (recordBoundary "ACTUAL_APPROXIMATE_CORE_TO_SIGNED_GREEN")
  have hFinal :=
    OriginalASDCartanEnergyVanishesFromItsActualSignedCutoffIdentities.the_same_original_cartan_energy_vanishes_from_its_signed_finite_cutoff_identities
      S hS A DA region time hOpen hDisjoint hRegion hTime hTimeMeas T V ζ c
      hTValue hζ hV₂ hGrad₂ hGreen
  exact ⟨hGreen,hFinal⟩

run_cmd recordBoundary "EXACT_ORIGINAL_HARMONIC_ENERGY_AND_GRADIENT_ZERO"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDHarmonicCartanCorrectedScalarHasZeroEnergy
