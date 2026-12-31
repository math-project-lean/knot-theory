import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBoundaryModelsSupplyTheirActualSelfAdjointHessians
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFarAxisHasItsLiteralRationalCollarAndPositiveWeight

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1343:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1343_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_e7dd37c5718f_B1343_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_actual_far_axis_centers_supply_the_same_rational_collar_and_positive_weight :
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
  S.GeometryConditions →
  ∀ (ell : ℕ), 0 < ν → (ν : ℝ) * omega = (ell : ℝ) →
    ASDReference.BoundaryNormalForm ν ell S.boundary →
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
      (fun e : Bool => e = false) →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let V := Model 4;
  let Wdom := fun s : Completion.Surface disk =>
    ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart;
  let F := fun s : Completion.Surface disk =>
    ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart;
  let x₀ := fun s : Completion.Surface disk =>
    (S.atlas.charts s).chart.chart.symm (Completion.surfaceMap disk s);
  let q := (ell : ℚ) / (ν : ℚ);
  (q : ℝ) = omega ∧ (ν : ℝ) * (q : ℝ) = (ell : ℝ) ∧
  S.EndWeightConditions (fun e : Bool => e = false) ∧
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight ∧ (∀ a : P, 0 < S.weight a) ∧
  ∃ w : Completion.Surface disk → V → ℝ,
    (∀ s, ContDiffOn ℝ ∞ (w s) (Wdom s) ∧ (∀ x ∈ Wdom s, 0 < w s x) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
        w s z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      ∀ (k : ℤ) x, x ∈ Wdom s → w s (ASDAdjoint.deckCoordinates ν k x) = w s x) ∧
    ∀ (e : Bool),
      let Kb := ASDGeometry.endKnot (K := K) e;
      let A := (S.boundary e).val;
      ∃ (S₀ : ℝ) (β : (c : Circle) → TangentSpace (𝓡 1) c →L[ℝ] ℝ),
        0 < S₀ ∧ S₀ ≤ innerRadius Kb ∧
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        NativeCollarNormalForm Kb A (q : ℝ) β S₀ ∧
        ∀ (s : Completion.Surface disk)
          (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
          endMap e p = Completion.surfaceMap disk s →
          x₀ s ∈ Wdom s ∧
          ∃ (k₀ c : Circle) (lo hi R : ℝ),
            p.1 = Kb k₀ ∧ k₀ ∈ tubeLongitudeArc c ∧
            1 < lo ∧ lo < p.2.val ∧ p.2.val < hi ∧
            0 < R ∧ R ≤ innerRadius Kb ∧ R ≤ S₀ ∧
            F s (x₀ s) = endMap e (Kb k₀,p.2) := by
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
  intro hGeom ell hNu hOmega hBoundary hRegular endMap V Wdom F x₀ q
  have hn : ν ≠ 0 := hNu.ne'
  have hNuReal : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hq : (q : ℝ) = omega := by
    change (((ell : ℚ) / (ν : ℚ) : ℚ) : ℝ) = omega
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    apply (div_eq_iff hNuReal).2
    simpa only [mul_comm omega (ν : ℝ)] using hOmega.symm
  have hqMul : (ν : ℝ) * (q : ℝ) = (ell : ℝ) := hq ▸ hOmega
  obtain ⟨hWeight, hSmoothWeight, hPosWeight, hLifts⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  have hLift (s : Completion.Surface disk) :
      ∃ w : V → ℝ,
        ContDiffOn ℝ ∞ w (Wdom s) ∧ (∀ x ∈ Wdom s, 0 < w x) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
          w z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
        ∀ (k : ℤ) x, x ∈ Wdom s → w (ASDAdjoint.deckCoordinates ν k x) = w x := by
    obtain ⟨w, hw, hRead, hDeck, hPos, _, _⟩ := hLifts s
    exact ⟨w, hw, hPos, hRead, hDeck⟩
  choose w hw using hLift
  refine ⟨hq, hqMul, hWeight, hSmoothWeight, fun a => (hPosWeight a).1, w, hw, ?_⟩
  run_tac liftM (recordBoundary "EXACT_RATIONAL_FREQUENCY_AND_POSITIVE_WEIGHT")
  intro e Kb A
  have hAtEnd : KnotHolonomy.FullContracts20261013.BoundaryModel.NormalForm Kb ν ell
      (S.boundary e) := hBoundary e
  obtain ⟨r, hr, hrInner, longitude, hSmooth, hConst, hFrame⟩ := hAtEnd
  let beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
    fun s => (longitude (s, 0) * tubeLongitudinalSpeed Kb s) • tubeLongitudeForm s
  obtain ⟨hBeta, _, hCollar⟩ :=
    NativeBoundaryNormalFormDescentAndHessian.the_same_regular_boundary_coefficients_descend_to_the_original_collar
      Kb ν ell hn (q : ℝ) hqMul (S.boundary e) r hr hrInner longitude hSmooth hConst hFrame
  refine ⟨r, beta, hr, hrInner, hBeta, hCollar, ?_⟩
  run_tac liftM (recordBoundary "SAME_ORIGINAL_COLLAR_DESCENT")
  intro s p ht hAxis
  have hImage : endMap e p ∈ Set.range (Completion.surfaceMap disk) := ⟨s, hAxis.symm⟩
  have hKnot : p.1 ∈ Set.range Kb := by
    cases e with
    | false =>
      change p ∈ Completion.innerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hImage
      rw [G.innerOpenEnd_surface_preimage] at hImage
      exact hImage
    | true =>
      change p ∈ Completion.outerOpenEnd disk ⁻¹' Set.range (Completion.surfaceMap disk) at hImage
      rw [G.outerOpenEnd_surface_preimage] at hImage
      exact hImage
  obtain ⟨k₀, hk₀⟩ := hKnot
  obtain ⟨hx₀, _, hFx₀, _⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s
  refine ⟨hx₀, k₀, k₀, (1 + p.2.val) / 2, p.2.val + 1, r, hk₀.symm,
    tubeLongitudeArc_self k₀, ?_, ?_, ?_, hr, hrInner, le_rfl, ?_⟩
  · linarith
  · linarith
  · linarith
  · calc
      F s (x₀ s) = Completion.surfaceMap disk s := hFx₀
      _ = endMap e p := hAxis.symm
      _ = endMap e (Kb k₀, p.2) := congrArg (endMap e) (Prod.ext hk₀.symm rfl)

run_cmd recordBoundary "ACTUAL_FAR_AXIS_CENTERS_AND_SAME_COLLAR"

end KnotHolonomy.ProofExecution20261113.OriginalASDFarAxisHasItsLiteralRationalCollarAndPositiveWeight
