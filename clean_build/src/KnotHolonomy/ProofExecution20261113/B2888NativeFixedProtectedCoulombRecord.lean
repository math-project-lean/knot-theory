import KnotHolonomy.ProofExecution20261113.OriginalProtectedCoulombStagesKeepTheirSampledNonflatLimit
import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff Classical BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.B2888NativeFixedProtectedCoulombRecord
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere MetricField μ)
open KnotHolonomy.ProofExecution20261113.OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open KnotHolonomy.ProofExecution20261113.OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta)
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open KnotHolonomy.ProofExecution20261113.OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open KnotHolonomy.ProofExecution20261113.OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)
open KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open KnotHolonomy.ProofExecution20261113.OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open KnotHolonomy.ProofExecution20261113.OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

open KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf stageCurvature stageEnergy)
open KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit
  (actualCommonLimitCurvature)

def ExpectedB2888ActualOriginalProtectedCoulombSameRecord : Prop :=
  let K := Metric.closedBall (0 : E4) (1/6)
  let O := Metric.ball (0 : E4) (1/6)
  let Pstar := Metric.closedBall (0 : E4) (1/8)
  let μP : Measure E4 := volume.restrict Pstar
  ∀ (β : ℝ), 0 < β →
    ∀ (m : ℕ) (basisColor : OrthonormalBasis (Fin m) ℝ V)
      (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (a : ℕ → Fin 4 → X) (a₄ : ℕ → Fin 4 → Lp V 4 μ)
      (aGauge : ℕ → E4 → SU2)
      (rawCurvature : ℕ → Fin 4 → Fin 4 → E4 → V) (ξ : ℕ → E4 → PairValues)
      (q G gm : ℕ → MetricField) (d : ℕ → E4 → ℝ)
      (normal : ℕ → Sphere → Fin 4 → ℝ) (ρ : ℕ → ℝ)
      (Γ : ℕ → E4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (e : ℕ → E4 → ℝ) (E Z Q C₃ C₆ C_sec A₀ M : ℝ),
      let A := fun n i x => (a n i).val.1 x
      let J := fun n j i x => (a n i).val.2 j x
      let F := fun n x => curvatureRow (fun i => A n i x) (fun j i => J n j i x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (F n x)
      actualTraceGraph X tr →
      (∀ n i, (fun x : E4 => a₄ n i x) =ᵐ[μ] A n i) →
      0 ≤ E → 0 ≤ Z → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ C_sec → 0 ≤ A₀ → 0 ≤ M →
      (∀ n, ‖a₄ n‖ ≤ A₀) →
      (∀ n, SamePhysicalLocalW16 basisColor (a n) (a₄ n) (d n) E Z Q C₃ C₆ C_sec M) →
      (∀ n, Measurable (gm n)) →
      (∀ n j i, Measurable (fun x : E4 => (gm n x)⁻¹ j i)) →
      (∀ n j i k, Measurable (fun x : E4 => Γ n x j i k)) →
      (∀ n x, x ∈ K → gm n x = q n x ∧ 0 ≤ d n x ∧ d n x ≤ 2) →
      (∀ n x j i k, x ∈ K → Γ n x j i k = nativeChristoffel (q n) x j i k) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖gm n x - 1‖ ≤ ε) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i,
        ‖(gm n x)⁻¹ j i - (1 : Matrix (Fin 4) (Fin 4) ℝ) j i‖ ≤ ε) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖Γ n x j i k‖ ≤ ε) →
      Tendsto ρ atTop (𝓝 0) →
      (∀ n i j, ContDiff ℝ ∞ (fun x => q n x i j)) →
      (∀ n x, x ∈ ClosedBall → (q n x).PosDef) →
      (∀ n, physicalCoefficientRows (q n) (d n) (G n) (normal n)) →
      (∀ n, Measurable (aGauge n)) →
      (∀ n, metricDelta (d n) (G n) (fun i => (a n i).val) =ᵐ[μ] (0 : E4 → V)) →
      (∀ n p, MemLp (fun x => ξ n x p) ⊤ (physicalVolume Ball (d n))) →
      (∀ n, ∀ᵐ x ∂physicalVolume Ball (d n), ∀ p,
        ‖ξ n x p‖ ≤ (ρ n)^2 * M ∧
        positiveProjectedPair (q n x) (nativePairRead (fun i j => rawCurvature n i j x)) p =
          ξ n x p) →
      (∀ n, ∀ᵐ x ∂μ, ∀ i j, F n x i j = actualAd (aGauge n x) (rawCurvature n i j x)) →
      (∀ n, f n =ᵐ[μ] e n) →
      (∀ n, β ≤ (∫ x in Pstar, e n x)) →
      let stages : ℕ → NativeCoulombStage X := fun n =>
        { a := a n, a₄ := a₄ n, aGauge := aGauge n, rawCurvature := rawCurvature n,
          ξ := ξ n, q := q n, G := G n, gm := gm n, d := d n, normal := normal n,
          scale := ρ n, Γ := Γ n, e := e n }
      ∃ (u : ℕ → ℕ) (L : NativeCoulombLimit K m),
        let Flim := actualCommonLimitCurvature basisColor L
        StrictMono u ∧ NativeCoulombLimitOf O Pstar basisColor (stages ∘ u) L ∧
        β ≤ (∫ x in Pstar, coordinateTwoSquare (Flim x)) ∧
        ¬ (∀ᵐ x ∂μP, ∀ i j, Flim x i j = 0)


private theorem b2884_actual_fixed_inner_smooth_cutoff :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball (0 : E4) (1/6) ∧
      ∀ x ∈ Metric.closedBall (0 : E4) (1/8), χ x = 1 ∧
        ∀ j : Fin 4, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0 := by
  let χ : ContDiffBump (0 : E4) :=
    ⟨(7/48 : ℝ), (5/32 : ℝ), by norm_num, by norm_num⟩
  refine ⟨χ,χ.contDiff,χ.hasCompactSupport,χ.tsupport_eq.le.trans
    (Metric.closedBall_subset_ball (by norm_num : (5/32 : ℝ) < 1/6)),?_⟩
  intro x hx
  have hx' : x ∈ Metric.ball (0 : E4) (7/48) :=
    Metric.closedBall_subset_ball (by norm_num : (1/8 : ℝ) < 7/48) hx
  refine ⟨χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx'),?_⟩
  intro j
  have hLocal : (χ : E4 → ℝ) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
    exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  rw [hLocal.fderiv_eq, fderiv_const_apply]
  exact ContinuousLinearMap.zero_apply _

set_option maxHeartbeats 6500000 in
theorem the_same_actual_B2888_protected_sample_has_its_full_native_coulomb_record :
    ExpectedB2888ActualOriginalProtectedCoulombSameRecord := by
  classical
  intro β hβ m basisColor X tr a a₄ aGauge rawCurvature ξ
    q G gm d normal ρ Γ ec E Z Q C₃ C₆ Csec A0 M A J F f
    hTrace hRead₄ hE hZ hQ hC₃ hC₆ hCsec hA0 hM hA₄ hW16 hGmMeas hInvMeas hΓMeas
    hGm hΓActual hGram hInv hΓ hρ hSmooth hPos hPhysical hGauge hDelta hξ hξRows
    hCurvature hf hMass
  let K := Metric.closedBall (0 : E4) (1/6)
  let O := Metric.ball (0 : E4) (1/6)
  let Pstar := Metric.closedBall (0 : E4) (1/8)
  have hKO : O ⊆ K := Metric.ball_subset_closedBall
  have hPO : Pstar ⊆ O := Metric.closedBall_subset_ball (by norm_num)
  have hPK : Pstar ⊆ K := hPO.trans hKO
  obtain ⟨χ,hχ,hχC,hχO,hχPl⟩ := b2884_actual_fixed_inner_smooth_cutoff
  obtain ⟨u,vColors,lColors,DColors,hu,hColorRead,hColorLim,hColorD,hNativeWeak,
    hNativeDiv,hNativeASD,hFgLp,hLimLp,hCurvStrong,hStrongDensity,_hSamplePos,hFinalPos,hNonflat⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalProtectedCoulombStagesKeepTheirSampledNonflatLimit.the_same_actual_protected_coulomb_stages_keep_their_sampled_nonflat_limit
      K O Pstar
      (show IsCompact K from isCompact_closedBall (0 : E4) (1/6))
      Metric.isOpen_ball hKO
      (Metric.closedBall_subset_ball (by norm_num : (1/6 : ℝ) < 1/4))
      (show IsCompact Pstar from isCompact_closedBall (0 : E4) (1/8)) hPO
      (fun _ => (0 : E4)) 0 (1/8) β hβ tendsto_const_nhds (fun _ => Subset.rfl) Subset.rfl
      m basisColor X tr a a₄ aGauge rawCurvature ξ q G gm d normal ρ Γ ec
      E Z Q C₃ C₆ Csec A0 M hTrace hRead₄ hE hZ hQ hC₃ hC₆ hCsec hA0 hM
      hA₄ hW16 hGmMeas hInvMeas hΓMeas hGm hΓActual hGram hInv hΓ hρ hSmooth
      hPos hPhysical hGauge hDelta hξ hξRows hCurvature hf hMass χ hχ hχC hχO hχPl
  let stage : ℕ → NativeCoulombStage X := fun n =>
    { a := a n, a₄ := a₄ n, aGauge := aGauge n, rawCurvature := rawCurvature n,
      ξ := ξ n, q := q n, G := G n, gm := gm n, d := d n, normal := normal n,
      scale := ρ n, Γ := Γ n, e := ec n }
  let L : NativeCoulombLimit K m := ⟨vColors ∘ u,lColors,DColors⟩
  let Flim := actualCommonLimitCurvature basisColor L
  let μP : Measure E4 := volume.restrict Pstar
  have hPUnit : Pstar ⊆ Ball := Metric.closedBall_subset_ball (by norm_num)
  have hμPLe : μP ≤ μ := Measure.restrict_mono hPUnit le_rfl
  have hPhysicalErrorTransfer : Tendsto
      (fun n => ∫ x, ‖((stage ∘ u) n).e x - coordinateTwoSquare (Flim x)‖ ∂μP)
        atTop (𝓝 0) := by
    refine hStrongDensity.congr' (Eventually.of_forall fun n => ?_)
    have hfP : ∀ᵐ x ∂μP, f (u n) x = ec (u n) x :=
      ae_mono hμPLe (hf (u n))
    apply integral_congr_ae
    filter_upwards [hfP] with x hx
    change ‖f (u n) x - coordinateTwoSquare (Flim x)‖ =
      ‖ec (u n) x - coordinateTwoSquare (Flim x)‖
    rw [hx]
  have hLim : NativeCoulombLimitOf O Pstar basisColor (stage ∘ u) L := by
    refine ⟨?_,hColorLim,hColorD,hNativeWeak,hNativeDiv,hNativeASD,hFgLp,hLimLp,
      hCurvStrong,hStrongDensity,hPhysicalErrorTransfer⟩
    intro n c i
    exact hColorRead (u n) c i
  exact ⟨u,L,hu,hLim,hFinalPos,hNonflat⟩

end KnotHolonomy.ProofExecution20261113.B2888NativeFixedProtectedCoulombRecord

#print axioms KnotHolonomy.ProofExecution20261113.B2888NativeFixedProtectedCoulombRecord.the_same_actual_B2888_protected_sample_has_its_full_native_coulomb_record

open Lean in
run_cmd do
  let env ← getEnv
  let origin := `KnotHolonomy.ProofExecution20261113.B2888NativeFixedProtectedCoulombRecord.the_same_actual_B2888_protected_sample_has_its_full_native_coulomb_record
  let duties : Array (Name × String × Nat) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalProtectedCoulombStagesKeepTheirSampledNonflatLimit, "the_same_actual_protected_coulomb_stages_keep_their_sampled_nonflat_limit", 78)]
  let seen ← IO.mkRef (#[origin] : Array Name)
  let pending ← IO.mkRef (#[origin] : Array Name)
  let calls ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in List.range 500 do
    let queue ← pending.get
    if queue.isEmpty then break
    let n := queue.back!
    pending.set queue.pop
    let some d := env.find? n | throwError "B2888_STAGE_B_MISSING {n}"
    let some pf := d.value? (allowOpaque := true) | continue
    let walk : BaseIO Unit := pf.forEach fun e => do
      if let .const f _ := e then
        if (env.getModuleIdxFor? f).isNone && !(← seen.get).contains f then
          seen.modify (·.push f)
          pending.modify (·.push f)
      if e.isApp then
        if let .const f _ := e.getAppFn then
          if duties.any (fun row => f.toString.endsWith ("." ++ row.2.1)) then
            calls.modify (·.push (f,n,e.getAppNumArgs'))
    liftM walk
  unless (← pending.get).isEmpty do throwError "B2888_STAGE_B_REACHABILITY_LIMIT"
  for (home,leaf,k) in duties do
    let us := (← calls.get).filter (fun z => z.1.toString.endsWith ("." ++ leaf))
    let ar := us.foldl (fun m z => max m z.2.2) 0
    unless !us.isEmpty && ar == k do throwError "B2888_STAGE_B_ACTUAL_ARGC {leaf} expected={k} actual={ar}"
    let selected := us.filter (fun z => z.2.2 == k)
    unless selected.all (fun z => (env.getModuleIdxFor? z.1).map (fun i => env.header.moduleNames[i]!) == some home) do
      throwError "B2888_STAGE_B_ACTUAL_ORIGIN {leaf}"
    logInfo m!"B2888_STAGE_B_ACTUAL {leaf} argv={ar} home={home} proof={selected.toList}"
  let ax ← Lean.collectAxioms origin
  unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do
    throwError "B2888_STAGE_B_NONSTANDARD_AXIOMS {ax}"
  logInfo m!"B2888_STAGE_B_STD3 {origin} {ax}"
