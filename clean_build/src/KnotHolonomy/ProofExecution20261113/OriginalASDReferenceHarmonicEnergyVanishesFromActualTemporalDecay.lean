import KnotHolonomy.ProofExecution20261113.OriginalASDHarmonicCartanCorrectedScalarHasZeroEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualCartanColumnHasItsAntisymmetricFullAxisGreenFlux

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHarmonicEnergyVanishesFromActualTemporalDecay

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1382:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2bb2ce373506_B1382_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

elab "timeMetric1382%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDEndTimeProfileHasItsExactProductHessian"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "end_vector_pair_with_time")

elab "cutGerm1382%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "scalar_mvfderiv_zero_of_germ")

elab "green1382% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "shell1382% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDCartanGreenFluxVanishesAlongTheActualEndCutoffs"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "core1382%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "cutoff_mul_is_smooth")

elab "coordinates1382%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "weighted_coordinates_inner")

private theorem zero_energy_of_cutoff_energy_limit
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    (μ : Measure P) (Y : P → F) (χ : ℕ → P → ℝ)
    (hEv : ∀ p, ∀ᶠ n in atTop, χ n p = 1)
    (hInt : ∀ n, Integrable (fun p => (χ n p)^2 * ‖Y p‖^2) μ)
    (hLim : Tendsto (fun n => ∫ p, (χ n p)^2 * ‖Y p‖^2 ∂μ) atTop (𝓝 0)) :
    MemLp Y 2 μ ∧ (∫ p, ‖Y p‖^2 ∂μ) = 0 ∧ ∀ᵐ p ∂μ, Y p = 0 := by
  let F₀ : P → ℝ≥0∞ := fun p => ENNReal.ofReal (‖Y p‖^2)
  let Fχ : ℕ → P → ℝ≥0∞ := fun n p => ENNReal.ofReal ((χ n p)^2 * ‖Y p‖^2)
  have hMχ (n : ℕ) : AEMeasurable (Fχ n) μ :=
    (hInt n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hEq (n : ℕ) : (∫⁻ p, Fχ n p ∂μ) =
      ENNReal.ofReal (∫ p, (χ n p)^2 * ‖Y p‖^2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hInt n)
      (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
  have hL : Tendsto (fun n => ∫⁻ p, Fχ n p ∂μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,← hEq] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hLim
  have hPoint (p : P) : liminf (fun n => Fχ n p) atTop = F₀ p := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [hEv p] with n hn
    simp [Fχ,F₀,hn]
  have hM₀ : AEMeasurable F₀ μ :=
    (AEMeasurable.liminf hMχ).congr (Eventually.of_forall hPoint)
  have hZero : (∫⁻ p, F₀ p ∂μ) = 0 := by
    have h := lintegral_liminf_le' (μ := μ) (u := atTop) hMχ
    simp only [hPoint,hL.liminf_eq] at h
    exact le_antisymm h bot_le
  have hAe : ∀ᵐ p ∂μ, Y p = 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hM₀).mp hZero] with p hp
    have hLe : ‖Y p‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hLe (sq_nonneg _)))
  have hLp : MemLp Y 2 μ := (memLp_congr_ae hAe).mpr MemLp.zero'
  have hI : (∫ p, ‖Y p‖^2 ∂μ) = 0 := by
    calc
      _ = ∫ _ : P, (0 : ℝ) ∂μ := integral_congr_ae (by filter_upwards [hAe] with p hp; simp [hp])
      _ = 0 := integral_zero P ℝ
  exact ⟨hLp,hI,hAe⟩

run_cmd recordBoundary "ACTUAL_SHELL_AND_NONNEGATIVE_ENERGY_HELPERS_READY"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_harmonic_reference_scalar_has_zero_native_energy_from_temporal_shell_decay :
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
    let A := S.reference;
    let DA := S.nativeAdjoint;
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
        1 - step false (4+(n : ℝ)) q - step true (4+(n : ℝ)) q;
      ∀ (T V ζ : ASDAdjoint.CovariantTensor E 0) (c : ℝ),
        T = (fun q => V q + c • (step false 2 q • ζ q)) →
        (∀ q ∈ region false, ‖zero ζ q‖ ≤ 1) →
        CovariantSobolev.SmoothTensor ad T →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
        MemLp (zero V) 2 μ →
        (∀ᵐ q ∂μ, Δ T q 0 = 0) →
        ∀ speed : P → ℝ, (∀ q, 0 ≤ speed q) → MemLp speed 2 μ →
          (∀ e (z : cyl) (hz : off e z), 3 < z.2.val →
            let q := ASDGeometry.endPoint G e z hz;
            speed q = ‖DA.val (fun p => T p 0) q (ASDGeometry.endVector G e z hz (0,1))‖) →
        let cut := fun (n : ℕ) (p : P) => iso (WithLp.toLp 2
          (fun i : CovariantSobolev.JetIndex (n := 4) (r := r) 0 1 =>
            mvfderiv (𝓡 4) (χ n) p (CovariantSobolev.metricFrame g p (i.1 ⟨0, by decide⟩)) *
              zero T p ((fun j => Fin.elim0 j), i.2)));
        let flux := fun (n : ℕ) (q : P) => χ n q * inner ℝ (grad T q) (cut n q);
        let energy := fun (n : ℕ) (q : P) => (χ n q)^2 * ‖grad T q‖^2;
        (∀ n, Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
          (∫ q : P, energy n q ∂μ) = -2 * ∫ q : P, flux n q ∂μ) ∧
        Tendsto (fun n => ∫ q : P, flux n q ∂μ) atTop (𝓝 0) ∧
        MemLp (grad T) 2 μ ∧
        (∫ q : P, ‖grad T q‖^2 ∂μ) = 0 ∧
        (∀ᵐ q ∂μ, grad T q = 0)
:= by
  classical
  intro Kk disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g μ Tan TanMap fixedTan hTan Vadj Fadj hAdj hGeom A DA Δ ad β r iso zero grad cyl off
    region time hOpen hDisj hRegion hTime hTimeMeas step χ T V ζ c hTValue hζ hT hOrb hV₂ hHarm
    speed hSpeed₀ hSpeed hSpeedRead cut flux energy
  let ambient : P → Completion.Ambient disk := fun q => q.val
  let slab (e : Bool) (n : ℕ) :=
    {q : P | q ∈ region e ∧ time e q ∈ Icc (4+(n : ℝ)) (5+(n : ℝ))}
  let shell : ℕ → Set P := fun n => {p | ∃ e : Bool, p ∈ slab e n}
  have hShift (n : ℕ) : (3 : ℝ) + ((n+1 : ℕ) : ℝ) = 4+(n : ℝ) := by
    push_cast
    ring
  have hShiftUpper (n : ℕ) : (4 : ℝ) + ((n+1 : ℕ) : ℝ) = 5+(n : ℝ) := by
    push_cast
    ring
  obtain ⟨Λ,_,hΛ,hCut,hLχ,hLEv,⟨B,hB,hUnit⟩,hAmbient,_⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S hTan hGeom region time hOpen hDisj hRegion hTime
  let χA : ℕ → Completion.Ambient disk → ℝ := fun n q =>
    1 - Λ false (3+(n : ℝ)) q - Λ true (3+(n : ℝ)) q
  let χL : ℕ → P → ℝ := fun n q => χA n (ambient q)
  have ha (n : ℕ) : (1 : ℝ) < 3 + (n : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hStep (e : Bool) (a : ℝ) (ha : 1 < a) (p : P) : Λ e a p.val = step e a p := by
    by_cases hp : p ∈ region e
    · obtain ⟨z,hz,htz,rfl⟩ := (hRegion e p).mp hp
      simp only [step,ite_eq_left hp,hTime e z hz htz]
      exact (hΛ e a ha).2.1 z
    · have hn : p ∉ tsupport (fun q : P => Λ e a q.val) :=
        fun hs => hp ((hCut e a ha).2.1 hs)
      have hz : (fun q : P => Λ e a q.val) p = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun q : P => Λ e a q.val) hn
      simpa only [step,ite_eq_right hp] using hz
  have hχEq (n : ℕ) : χL (n+1) = χ n := by
    funext p
    change 1 - Λ false (3+((n+1 : ℕ) : ℝ)) p.val - Λ true (3+((n+1 : ℕ) : ℝ)) p.val =
      1 - step false (4+(n : ℝ)) p - step true (4+(n : ℝ)) p
    rw [hStep false _ (ha (n+1)), hStep true _ (ha (n+1)), hShift]
  have hSmooth (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) :=
    hχEq n ▸ (hLχ (n+1)).1
  have hRange (n : ℕ) (p : P) : 0 ≤ χ n p ∧ χ n p ≤ 1 :=
    hχEq n ▸ (hLχ (n+1)).2.1 p
  have hEv (p : P) : ∀ᶠ n in atTop, χ n p = 1 := by
    have h := (tendsto_add_atTop_nat 1).eventually (hLEv p)
    filter_upwards [h] with n hn
    exact hχEq n ▸ hn.eq_of_nhds
  have hDO (n : ℕ) (p : P) (hp : p ∉ shell n) : mvfderiv (𝓡 4) (χ n) p = 0 := by
    rw [← hχEq n]
    apply (hLχ (n+1)).2.2.2.2 p
    intro e he
    apply hp
    exact ⟨e,by simpa only [slab,Set.mem_ofPred_eq,hShift,hShiftUpper] using he⟩
  have hDBound (n : ℕ) (p : P) (v : Tan p) (hv : g.tensor p v v = 1) :
      |mvfderiv (𝓡 4) (χ n) p v| ≤ B :=
    hχEq n ▸ hUnit (n+1) p v hv
  have hLaterGerm (n : ℕ) (p : P) (hp : ambient p ∈ tsupport (χA (n+1))) :
      χL (n+3) =ᶠ[𝓝 p] (fun _ => 1) := by
    have hLater (e : Bool) :
        (fun q : P => Λ e (3+((n+3 : ℕ) : ℝ)) q.val) =ᶠ[𝓝 p] (fun _ => 0) := by
      have hOff : p.val ∉ tsupport (Λ e (3+((n+3 : ℕ) : ℝ))) := by
        intro h
        obtain ⟨z,hz,hEq⟩ := (hΛ e _ (ha (n+3))).2.2 h
        have hIn : ASDGeometry.openEndMap (d := disk) e z ∈ tsupport (χA (n+1)) := by
          change ASDGeometry.openEndMap (d := disk) e z = p.val at hEq
          rw [hEq]
          exact hp
        have hSup := (hAmbient (n+1)).2.2.2.2 e z hIn
        change (3 : ℝ) + ((n+3 : ℕ) : ℝ) ≤ z.2.val at hz
        rw [hShiftUpper] at hSup
        push_cast at hz
        linarith
      exact (notMem_tsupport_iff_eventuallyEq.mp hOff).comp_tendsto continuous_subtype_val.continuousAt
    filter_upwards [hLater false,hLater true] with q h0 h1
    change 1 - Λ false (3+((n+3 : ℕ) : ℝ)) q.val - Λ true (3+((n+3 : ℕ) : ℝ)) q.val = 1
    rw [show Λ false (3+((n+3 : ℕ) : ℝ)) q.val = 0 from h0,
      show Λ true (3+((n+3 : ℕ) : ℝ)) q.val = 0 from h1,sub_zero,sub_zero]
  run_tac liftM (recordBoundary "N_PLUS_THREE_IS_ONE_ON_EARLIER_ACTUAL_SUPPORT_GERMS")
  let U (j : ℕ) : ASDAdjoint.CovariantTensor E 0 := fun q => χL j q • T q
  have hUSmooth (j : ℕ) : CovariantSobolev.SmoothTensor ad (U j) :=
    (core1382%) S (χL j) T (hLχ j).1 hT
  have hUOrb (j : ℕ) : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (U j) := by
    intro s
    let C := S.atlas.charts s
    let F := ASDGeometry.uniformizingMap G ν C.chart
    obtain ⟨θ,hθ,hRead,hDeck⟩ := hOrb s
    obtain ⟨hχ,hχDeck⟩ := (hAmbient j).2.2.1 s
    refine ⟨fun x => χA j (F x) • θ x,hχ.smul hθ,?_,?_⟩
    · intro z v
      let q := ASDAdjoint.coverPoint ν C.chart z
      change χA j (F z.val) • θ z.val v =
        C.fiberIsometry z (χA j q.val • T q (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
      have hRead' : θ z.val v = C.fiberIsometry z
          (T q (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := hRead z v
      change χA j q.val • θ z.val v =
        C.fiberIsometry z (χA j q.val • T q (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
      rw [hRead',map_smul]
    · intro k x hx v
      have h := hχDeck k hx
      change χA j (F (ASDAdjoint.deckCoordinates ν k x)) = χA j (F x) at h
      change χA j (F (ASDAdjoint.deckCoordinates ν k x)) •
        θ (ASDAdjoint.deckCoordinates ν k x)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) x (v i)) =
        C.isotropy k (χA j (F x) • θ x v)
      rw [h,hDeck k x hx v,map_smul]
  have hCompactCore :=
    OriginalASDActualSmoothFullAxisTestsEnterTheCompactPhysicalStripCore.the_same_full_axis_ambient_compact_scalar_is_an_actual_core_value
      S hGeom hAdj hTan
  have hUCores (j : ℕ) : MemLp (zero (U j)) 2 μ ∧ MemLp (grad (U j)) 2 μ := by
    obtain ⟨W,hW⟩ := hCompactCore (U j) (tsupport (χA j)) (hAmbient j).2.1
      (fun q hq => by
        have hz : χL j q = 0 := image_eq_zero_of_notMem_tsupport (f := χA j) hq
        apply ContinuousMultilinearMap.ext
        intro v
        change χL j q • T q v = 0
        rw [hz,zero_smul]) (hUSmooth j) (hUOrb j)
    rw [← hW]
    exact ⟨W.val.property.2 (0 : Fin 3),
      (W.val.property.2 (1 : Fin 3)).continuousLinearMap_comp iso.toContinuousLinearEquiv.toContinuousLinearMap⟩
  run_tac liftM (recordBoundary "LATER_FULL_AXIS_CUTOFF_GIVES_SAME_COMPACT_NATIVE_CORES")
  have hNativeGerm (n : ℕ) (p : P) (hp : ambient p ∈ tsupport (χA (n+1))) :
      zero (U (n+3)) p = zero T p ∧ grad (U (n+3)) p = grad T p := by
    have hG : ∀ᶠ q in 𝓝 p, U (n+3) q 0 = T q 0 := by
      filter_upwards [hLaterGerm n p hp] with q hq
      change χL (n+3) q • T q 0 = T q 0
      rw [show χL (n+3) q = 1 from hq,one_smul]
    have hG0 : U (n+3) p 0 = T p 0 :=
      mem_of_mem_nhds (s := {q : P | U (n+3) q 0 = T q 0}) hG
    have hSect := original_smooth_scalar_tensor_has_smooth_native_section E J T hT
    have hSectU := original_smooth_scalar_tensor_has_smooth_native_section E J (U (n+3)) (hUSmooth _)
    have hD := DA.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hSectU p).mdifferentiableAt (by simp)) ((hSect p).mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set P) ∈ 𝓝 p) hG
    run_tac liftM (recordBoundary "SAME_NATIVE_COVARIANT_DERIVATIVE_ON_THE_COMPACT_PLATEAU")
    have hU := (green1382% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val (U (n+3)) p
    have hT' := (green1382% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val T p
    constructor
    · change CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) (U (n+3)) 0 p =
        CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T 0 p
      rw [hU.1,hT'.1,hG0]
    · apply congrArg iso
      apply PiLp.ext
      intro i
      let j : Fin (CovariantSobolev.tensorRank 0 1) := ⟨0, Nat.zero_lt_succ 0⟩
      let v : Tan p := CovariantSobolev.metricFrame g p (i.1 j)
      let F : ASDAdjoint.Fiber E p →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
        CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
      have hv : DA.val (fun q => U (n+3) q 0) p v = DA.val (fun q => T q 0) p v :=
        DFunLike.congr_fun hD v
      have hCoord := congrArg (fun x : ASDAdjoint.Fiber E p => F x i.2) hv
      exact (hU.2 i).trans (hCoord.trans (hT'.2 i).symm)
  run_tac liftM (recordBoundary "RANK_ZERO_AND_FIRST_NATIVE_REFERENCE_JETS_RESPECT_ACTUAL_GERMS")
  let Kχ (n : ℕ) := tsupport (χA (n+1))
  let μχ (n : ℕ) := μ.restrict (ambient ⁻¹' Kχ n)
  have hLocal (n : ℕ) : MemLp (zero T) 2 (μχ n) ∧ MemLp (grad T) 2 (μχ n) := by
    have hClosed : IsClosed (ambient ⁻¹' Kχ n) :=
      isClosed_closure.preimage (continuous_subtype_val : Continuous (Subtype.val : P → Completion.Ambient disk))
    have hm : @MeasurableSet P (borel P) (ambient ⁻¹' Kχ n) :=
      @IsClosed.measurableSet P (ambient ⁻¹' Kχ n) _ (borel P) ⟨le_rfl⟩ hClosed
    have he : ∀ᵐ p ∂μχ n, zero (U (n+3)) p = zero T p ∧ grad (U (n+3)) p = grad T p := by
      filter_upwards [ae_restrict_mem hm] with p hp using hNativeGerm n p hp
    exact ⟨(memLp_congr_ae (he.mono fun _ h => h.1)).mp
        ((hUCores (n+3)).1.mono_measure Measure.restrict_le_self),
      (memLp_congr_ae (he.mono fun _ h => h.2)).mp
        ((hUCores (n+3)).2.mono_measure Measure.restrict_le_self)⟩
  run_tac liftM (recordBoundary "LATER_LITERAL_FULL_AXIS_PLATEAU_GIVES_THE_SAME_LOCAL_MEASURED_JETS")
  have hΔ₂ : MemLp (zero (Δ T)) 2 μ := by
    have hAe : zero (Δ T) =ᵐ[μ] (fun _ : P => 0) := by
      filter_upwards [hHarm] with p hp
      have hz := ((green1382% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val (Δ T) p).1
      change CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) (Δ T) 0 p = 0
      rw [hz,hp,map_zero]
      apply PiLp.ext
      intro i
      rfl
    exact (memLp_congr_ae hAe).mpr MemLp.zero'
  have hGreen (n : ℕ) : Integrable (flux n) μ ∧ Integrable (energy n) μ ∧
      (∫ p : P, energy n p ∂μ) = -2 * ∫ p : P, flux n p ∂μ := by
    have hRange' (p : P) : 0 ≤ χL (n+1) p ∧ χL (n+1) p ≤ 1 :=
      (hLχ (n+1)).2.1 p
    have hMd (i : Fin 4) : AEStronglyMeasurable
        (fun p : P => mvfderiv (𝓡 4) (χL (n+1)) p (CovariantSobolev.metricFrame g p i))
        (μχ n) := ((hAmbient (n+1)).2.2.2.1 i).aestronglyMeasurable
    have hBound : ∃ b : ℝ, 0 ≤ b ∧ ∀ i : Fin 4, ∀ p : P,
        |mvfderiv (𝓡 4) (χL (n+1)) p (CovariantSobolev.metricFrame g p i)| ≤ b :=
      ⟨B,hB.le,fun i p => hUnit (n+1) p _
        (original_preferred_metric_frame_has_native_unit_length g p i)⟩
    obtain ⟨W,hW,hComp⟩ :=
      OriginalASDAmbientScalarCutoffsGiveTheirFullAxisGreenTests.the_actual_ambient_scalar_cutoff_squared_is_an_original_compact_full_axis_test
        S A DA (χA (n+1)) (hAmbient (n+1)).1 (hAmbient (n+1)).2.1
        (fun s => ((hAmbient (n+1)).2.2.1 s).1) hRange' hMd hBound T hT hOrb
        (hLocal n).1 (hLocal n).2
    have hSub : closure (ambient '' {p : P | W.val.val p 0 ≠ 0}) ⊆ Kχ n := by
      apply closure_minimal _ isClosed_closure
      rintro _ ⟨p,hp,rfl⟩
      by_contra h
      have hz : χL (n+1) p = 0 := image_eq_zero_of_notMem_tsupport (f := χA (n+1)) h
      apply hp
      rw [hW]
      change (χL (n+1) p)^2 • T p 0 = 0
      simp only [hz,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_smul]
    have hμ : μ.restrict (ambient ⁻¹' closure (ambient '' {p : P | W.val.val p 0 ≠ 0})) ≤ μχ n :=
      Measure.restrict_mono (Set.preimage_mono hSub) le_rfl
    have h :=
      OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff.the_same_original_compact_orbifold_test_has_green_pairing_and_the_exact_cutoff_flux
        S hTan hGeom A DA T W hT hComp (hΔ₂.mono_measure Measure.restrict_le_self)
        ((hLocal n).2.mono_measure hμ)
    have hValue : W.val.val = fun p => (χ n p)^2 • T p := by
      rw [← hχEq n]
      exact hW
    obtain ⟨he,hf,_,hz⟩ := h.2.2.2 (χ n) (hSmooth n) (hRange n) hValue
    exact ⟨hf,he,hz hHarm⟩
  run_tac liftM (recordBoundary "EACH_FINITE_ORIGINAL_GREEN_ENERGY_EQUALS_NEGATIVE_TWICE_ITS_FLUX")
  have hZeroNorm (Z : ASDAdjoint.CovariantTensor E 0) (p : P) : ‖zero Z p‖ = ‖Z p 0‖ := by
    let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p β
    have hz := ((green1382% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val Z p).1
    have hEq : inner ℝ (zero Z p) (zero Z p) = inner ℝ (Z p 0) (Z p 0) := by
      change zero Z p = WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => R (Z p 0) i.2) at hz
      rw [hz]
      exact ((green1382% "duplicate_unique_slot_inner") r (R (Z p 0)) (R (Z p 0))).trans
        (R.inner_map_map _ _)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hEq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hEq
  have hStepRange (q : P) : 0 ≤ step false 2 q ∧ step false 2 q ≤ 1 := by
    rw [← hStep false 2 (by norm_num) q]
    exact (hCut false 2 (by norm_num)).2.2.1 q
  have hZeroBound (q : P) : ‖T q 0‖ ≤ ‖zero V q‖ + |c| := by
    have ht := congrArg (fun Z : ASDAdjoint.CovariantTensor E 0 => Z q 0) hTValue
    change T q 0 = V q 0 + c • (step false 2 q • ζ q 0) at ht
    rw [smul_smul] at ht
    rw [ht, hZeroNorm V q]
    by_cases hq : q ∈ region false
    · calc
        _ ≤ ‖V q 0‖ + ‖(c * step false 2 q) • ζ q 0‖ := norm_add_le _ _
        _ = ‖V q 0‖ + |c| * (step false 2 q * ‖ζ q 0‖) := by
          rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hStepRange q).1,mul_assoc]
        _ ≤ _ := add_le_add_right (mul_le_of_le_one_right (abs_nonneg _) <|
          (mul_le_of_le_one_left (norm_nonneg _) (hStepRange q).2).trans
            (by rw [← hZeroNorm ζ q]; exact hζ q hq)) _
    · rw [show step false 2 q = 0 by simp only [step,ite_eq_right hq],mul_zero,zero_smul,add_zero]
      exact le_add_of_nonneg_right (abs_nonneg _)
  let derivative (n : ℕ) (q : P) (i : Fin 4) :=
    mvfderiv (𝓡 4) (χ n) q (CovariantSobolev.metricFrame g q i)
  have hContraction (n : ℕ) (q : P) :
      inner ℝ (grad T q) (cut n q) =
        ∑ i : Fin 4, derivative n q i * inner ℝ
          (DA.val (fun p => T p 0) q (CovariantSobolev.metricFrame g q i)) (T q 0) := by
    let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q β
    let a (i : Fin 4) := R (DA.val (fun p => T p 0) q (CovariantSobolev.metricFrame g q i))
    let x := R (T q 0)
    have hA : CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T 1 q =
        (WithLp.toLp 2 (fun i : (Fin 1 → Fin 4) × Fin r => a (i.1 0) i.2) :
          EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r)) := by
      apply PiLp.ext
      intro i
      exact ((green1382% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val T q).2 i
    have hZ : zero T q = (WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin r => x i.2) :
        EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin r)) :=
      ((green1382% "actual_scalar_zero_and_first_jet_coordinates") E J g DA.val T q).1
    change inner ℝ (iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T 1 q))
      (iso (WithLp.toLp 2 (fun i : (Fin 1 → Fin 4) × Fin r =>
        derivative n q (i.1 0) * zero T q ((fun j => Fin.elim0 j),i.2)))) = _
    rw [iso.inner_map_map,hA,hZ]
    refine ((coordinates1382%) (derivative n q) a x).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun w => derivative n q i * w) (R.inner_map_map _ _)
  have hFluxOff (n : ℕ) (q : P) (hq : q ∉ shell n) : flux n q = 0 := by
    change χ n q * inner ℝ (grad T q) (cut n q) = 0
    rw [hContraction n q]
    simp [derivative,hDO n q hq]
  let cutProfile (e : Bool) (a : ℝ) (q : P) := Λ e a q.val
  have hCutOut (e : Bool) (a : ℝ) (ha : 1 < a) (q : P) (hq : q ∉ region e) :
      mvfderiv (𝓡 4) (cutProfile e a) q = 0 := by
    have hout : q ∉ tsupport (cutProfile e a) := fun h => hq ((hCut e a ha).2.1 h)
    exact (cutGerm1382%) (cutProfile e a) q (notMem_tsupport_iff_eventuallyEq.mp hout)
  have hχDer (n : ℕ) (q : P) (w : Tan q) :
      mvfderiv (𝓡 4) (χ n) q w =
        -mvfderiv (𝓡 4) (cutProfile false (4+(n : ℝ))) q w -
          mvfderiv (𝓡 4) (cutProfile true (4+(n : ℝ))) q w := by
    have ha' : (1 : ℝ) < 4+(n : ℝ) := by rw [← hShift n]; exact ha (n+1)
    have hf := ((hCut false _ ha').1 q).mdifferentiableAt (by simp)
    have ht := ((hCut true _ ha').1 q).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun _ : P => (1 : ℝ)) q := mdifferentiableAt_const
    rw [← hχEq n]
    have hFn : χL (n+1) =
        ((fun _ : P => (1 : ℝ)) - cutProfile false (4+(n : ℝ))) -
          cutProfile true (4+(n : ℝ)) := by
      funext p
      change 1 - cutProfile false (3+((n+1 : ℕ) : ℝ)) p -
        cutProfile true (3+((n+1 : ℕ) : ℝ)) p = _
      rw [hShift]
      rfl
    rw [hFn,mvfderiv_sub (hc.sub hf) ht,mvfderiv_sub hc hf,mvfderiv_const]
    change (0 : ℝ) - _ - _ = _
    rw [zero_sub]
    rfl
  have hFluxBound (n : ℕ) (p : P) : ‖flux n p‖ ≤ B * (speed p * (‖zero V p‖ + |c|)) := by
    by_cases hp : p ∈ shell n
    · obtain ⟨e, hRegionP, hTimeP⟩ := hp
      obtain ⟨z,hz,ht,rfl⟩ := (hRegion e p).mp hRegionP
      let q := ASDGeometry.endPoint G e z hz
      let τ : Tan q := ASDGeometry.endVector G e z hz (0,1)
      have hq : q ∈ region e := hRegionP
      have hOther : q ∉ region (!e) := by
        cases e
        · exact fun h => Set.disjoint_left.mp hDisj hq h
        · exact fun h => Set.disjoint_left.mp hDisj h hq
      have h3 : 3 < z.2.val := by
        have hLower := hTimeP.1
        rw [hTime e z hz ht] at hLower
        linarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨L,hL⟩ := original_actual_endVector_is_continuous_linear_equivalence G e z hz
      have hpull (w : Tan q) : ASDGeometry.endVector G e z hz (L.symm w) = w :=
        (hL _).symm.trans (L.apply_symm_apply w)
      let a : ℝ := 4+(n : ℝ)
      have ha' : 1 < a := by change (1 : ℝ) < 4+(n : ℝ); linarith [Nat.cast_nonneg (α := ℝ) n]
      have hCutDer (w : Tan q) :
          mvfderiv (𝓡 4) (cutProfile e a) q w =
            deriv Real.smoothTransition (z.2.val-a) * (L.symm w).2 := by
        have h := (hCut e a ha').2.2.2.2.2 z hz ht (L.symm w)
        rw [hpull w] at h
        exact h
      have hDer (w : Tan q) : mvfderiv (𝓡 4) (χ n) q w =
          -(deriv Real.smoothTransition (z.2.val-a)) * (L.symm w).2 := by
        have hO := hCutOut (!e) a ha' q hOther
        have h := hχDer n q w
        change mvfderiv (𝓡 4) (χ n) q w =
          -mvfderiv (𝓡 4) (cutProfile false a) q w - mvfderiv (𝓡 4) (cutProfile true a) q w at h
        cases e
        · change mvfderiv (𝓡 4) (cutProfile true a) q = 0 at hO
          have hz' : mvfderiv (𝓡 4) (cutProfile true a) q w = 0 :=
            DFunLike.congr_fun hO w
          calc
            _ = -(deriv Real.smoothTransition (z.2.val-a) * (L.symm w).2) - 0 :=
              h.trans (congrArg₂ (fun x y : ℝ => -x-y) (hCutDer w) hz')
            _ = _ := (sub_zero _).trans (neg_mul _ _).symm
        · change mvfderiv (𝓡 4) (cutProfile false a) q = 0 at hO
          have hz' : mvfderiv (𝓡 4) (cutProfile false a) q w = 0 :=
            DFunLike.congr_fun hO w
          calc
            _ = -0 - deriv Real.smoothTransition (z.2.val-a) * (L.symm w).2 :=
              h.trans (congrArg₂ (fun x y : ℝ => -x-y) hz' (hCutDer w))
            _ = _ := (congrArg (fun x : ℝ => x - _) (neg_zero : -(0 : ℝ) = 0)).trans
              ((zero_sub _).trans (neg_mul _ _).symm)
      let m := CovariantSobolev.metricFrame g q
      let θ (i : Fin 4) := (L.symm (m i)).2
      let ONB := CFCMetricReadout.originalMetricONB g q
      let N := PhysicalTangentMetric.PhysicalTangent.toNative g q
      let t := N.symm τ
      have hONB (i : Fin 4) : ONB i = N.symm (m i) :=
        congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i
      have hθ (i : Fin 4) : θ i = inner ℝ (ONB i) t := by
        rw [hONB]
        change θ i = g.tensor q (N (N.symm (m i))) (N t)
        rw [N.apply_symm_apply,show N t = τ from N.apply_symm_apply _]
        have h := (timeMetric1382%) G S.metricData ν hGeom.metric e z ht hz (L.symm (m i))
        rw [hpull (m i)] at h
        exact h.symm
      have hBasis : (∑ i : Fin 4, θ i • m i) = τ := by
        apply N.symm.injective
        rw [map_sum]
        simp only [map_smul,← hONB,hθ]
        exact ONB.sum_repr' t
      have hSum : (∑ i : Fin 4, θ i * inner ℝ (DA.val (fun p => T p 0) q (m i)) (T q 0)) =
          inner ℝ (DA.val (fun p => T p 0) q τ) (T q 0) := by
        have h := congrArg (fun w => inner ℝ (DA.val (fun p => T p 0) q w) (T q 0)) hBasis
        simpa only [map_sum,map_smul,sum_inner,real_inner_smul_left] using h
      have hFormula : inner ℝ (grad T q) (cut n q) =
          -deriv Real.smoothTransition (z.2.val-a) * inner ℝ (DA.val (fun p => T p 0) q τ) (T q 0) := by
        rw [hContraction n q,← hSum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change mvfderiv (𝓡 4) (χ n) q (m i) * _ = _
        rw [hDer (m i)]
        exact mul_assoc _ _ _
      have hUnitTime : g.tensor q τ τ = 1 :=
        (timeMetric1382%) G S.metricData ν hGeom.metric e z ht hz (0,1)
      have hTimePull : L.symm τ = (0,1) := by
        apply L.injective
        rw [L.apply_symm_apply]
        exact (hL _).symm
      have hDerBound : |deriv Real.smoothTransition (z.2.val-a)| ≤ B := by
        have hu := hDBound n q τ hUnitTime
        rw [hDer τ,hTimePull] at hu
        change |-(deriv Real.smoothTransition (z.2.val-a)) * 1| ≤ B at hu
        simpa only [mul_one,abs_neg] using hu
      have hSpeedQ : speed q = ‖DA.val (fun p => T p 0) q τ‖ := hSpeedRead e z hz h3
      change ‖χ n q * inner ℝ (grad T q) (cut n q)‖ ≤ B * (speed q * (‖zero V q‖ + |c|))
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hRange n q).1,hFormula,abs_mul,abs_neg]
      calc
        _ ≤ |deriv Real.smoothTransition (z.2.val-a)| *
            |inner ℝ (DA.val (fun p => T p 0) q τ) (T q 0)| :=
          mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hRange n q).2
        _ ≤ B * (speed q * (‖zero V q‖ + |c|)) := by
          apply mul_le_mul hDerBound _ (abs_nonneg _) hB.le
          exact (abs_real_inner_le_norm _ _).trans
            (by rw [← hSpeedQ]; exact mul_le_mul_of_nonneg_left (hZeroBound q) (hSpeed₀ q))
    · rw [hFluxOff n p hp,norm_zero]
      exact mul_nonneg hB.le (mul_nonneg (hSpeed₀ _) (add_nonneg (norm_nonneg _) (abs_nonneg _)))
  run_tac liftM (recordBoundary "BOTH_ACTUAL_CYLINDER_FLUXES_CONTRACT_TO_THE_LITERAL_TIME_SPEED")
  have hSlabMeas (e : Bool) (n : ℕ) : MeasurableSet (slab e n) :=
    (hOpen e).measurableSet.inter ((hTimeMeas e) measurableSet_Icc)
  have hShellEq (n : ℕ) : shell n = slab false n ∪ slab true n := by
    ext p
    constructor
    · rintro ⟨e,hp⟩
      cases e
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨false,hp⟩
      · exact ⟨true,hp⟩
  have hShellMeas (n : ℕ) : MeasurableSet (shell n) :=
    hShellEq n ▸ (hSlabMeas false n).union (hSlabMeas true n)
  obtain ⟨_,_,_,_,_,M,hM,hVol⟩ :=
    OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct.same_physical_end_measure_is_the_actual_boundary_cone_times_Lebesgue
      S hGeom region time hOpen hRegion hTime
  have hSlabVol (e : Bool) (n : ℕ) : μ (slab e n) ≤ M := by
    simpa only [slab,hShift,hShiftUpper] using hVol e (n+1)
  have hShellVol (n : ℕ) : μ (shell n) ≤ M + M := by
    rw [hShellEq n]
    exact (measure_union_le _ _).trans (add_le_add (hSlabVol false n) (hSlabVol true n))
  have hEscape (p : P) : ∀ᶠ n in atTop, p ∉ shell n := by
    have hLarge : ∀ᶠ n : ℕ in atTop, max (time false p) (time true p) < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [hLarge] with n hn
    rintro ⟨e,_,ht,_⟩
    have hle : time e p ≤ max (time false p) (time true p) := by
      cases e
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith
  have hFluxLim := (shell1382% "shell_integrals_tend_to_zero") shell hShellMeas hEscape (M+M)
    (ENNReal.add_ne_top.mpr ⟨hM.ne,hM.ne⟩) hShellVol speed (fun p => ‖zero V p‖) hSpeed hV₂.norm
    hSpeed₀ (fun _ => norm_nonneg _) B |c| hB.le (abs_nonneg _) flux
    (fun n => (hGreen n).1) hFluxOff hFluxBound
  have hEnergyLim : Tendsto (fun n => ∫ p, energy n p ∂μ) atTop (𝓝 0) := by
    have h := hFluxLim.const_mul (-2)
    simp only [mul_zero] at h
    exact h.congr (fun n => (hGreen n).2.2.symm)
  run_tac liftM (recordBoundary "ORIGINAL_PRODUCT_SHELL_FLUXES_TEND_TO_ZERO_FROM_TEMPORAL_SPEED")
  have hFull := zero_energy_of_cutoff_energy_limit μ (grad T) χ hEv
    (fun n => (hGreen n).2.1) hEnergyLim
  run_tac liftM (recordBoundary "NONNEGATIVE_FATOU_ON_THE_SAME_ENERGY_GIVES_AE_ZERO_NATIVE_JET")
  exact ⟨hGreen,hFluxLim,hFull⟩

run_cmd recordBoundary "ALL_ACTUAL_NATIVE_HARMONIC_ENERGY_DATA_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHarmonicEnergyVanishesFromActualTemporalDecay
