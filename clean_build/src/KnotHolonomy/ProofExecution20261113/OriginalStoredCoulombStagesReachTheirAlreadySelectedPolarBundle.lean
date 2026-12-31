import KnotHolonomy.ProofExecution20261113.OriginalExhaustedStagesSupplyTheirActualCommonHomInput
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles
import KnotHolonomy.ProofExecution20261113.OriginalStageCocyclesReachTheirActualCommonPolarBundle
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualPolarOverlapData
import KnotHolonomy.ProofExecution20261113.OriginalOrbitCocycleBuildsItsActualSmoothPolarCover


noncomputable section
open Set Filter MeasureTheory Matrix TopologicalSpace KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesReachTheirAlreadySelectedPolarBundle

universe u
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup actualFiniteDeckLift)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverOpen orbitCoverPerm)
open OriginalAxisRescaleCarriesItsActualMeasuredDeckRows (axisNativeStage)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (actualStageNativeValue)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (rotatedNativeForm rotatedNativeOrderedJet)
open OriginalExpandedOrbitOverlapLimitsKeepTheirActualDeckCocycle
  (OrbitIndex orbitStageChart orbitStageBack orbitStageOverlap orbitStageRelativeValue)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeRow overlapRelativeW26)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence (OverlapWindowLimit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (ActualCocycle deckBlocks)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (NativeDeckLaw)

open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue nativeLimitOrderedJet)
open OriginalOrbitCocycleBuildsItsActualSmoothPolarCover (orbitSaturation)
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverCutoff)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (SupportedCutoffs localProjection AmbientMatrix)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (quaternionicConj)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (IsNativeProjection actualSignProjection actualPolarComparison)

open OriginalFiniteCoulombCocycleHasItsAmbientProjection (FrameColumn actualWeight actualColumn)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (NativeProjectionFrame actualNormalizedProjectedFrame)

open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverGauge)
open OriginalStageCocyclesReachTheirActualCommonPolarBundle (ActualStageOverlapLimits actualAveragedHom)
open OriginalAmbientCoulombProjectionHasItsActualInverseRoots (inverseRootCoeff)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap (actualPolarTest)

def ExpectedActualStoredStagesReachTheirSameSelectedPolarBundle : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4) (c : I → E4) (r : I → ℝ) (Kphys : Set E4)
    (stageGauge : ℕ → I → E4 → SU2)
    (Kex : OrbitIndex ν I × OrbitIndex ν I → ℕ → Set E4)
    (G : (p : OrbitIndex ν I × OrbitIndex ν I) → (n : ℕ) → OverlapWindowLimit (Kex p n))
    (H : OrbitIndex ν I × OrbitIndex ν I → E4 → Matrix2)
    (DL : OrbitIndex ν I × OrbitIndex ν I → Fin 4 → E4 → Matrix2)
    (D : ℕ → OrbitIndex ν I → OrbitIndex ν I → Fin 4 → E4 → Matrix2)
    (hbase : OrbitIndex ν I → OrbitIndex ν I → E4 → SU2)
    (η : I → E4 → ℝ) (Pm Sm : E4 → AmbientMatrix (OrbitIndex ν I)) (Wp : Set E4),
    let U := Metric.ball (0 : E4) (1 / 8)
    let τ := actualFiniteDeckLift ν ell
    let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
    let chart := orbitStageChart O c r
    let back := orbitStageBack O c r
    let W := orbitStageOverlap O c r
    let V' := fun i => chart i '' U
    let B := fun g : DeckGroup ν => deckBlocks (p g) (fun _ (_ : E4) => τ g) (0 : E4)
    let h := fun n => orbitStageRelativeValue O τ c r (stageGauge n)
    let Vsmall := fun i => Metric.ball (c i) (r i / 8)
    let ψp := orbitCoverCutoff O η
    let Ω := {x : E4 | ∃ q, 0 < ψp q x}
    let K' := orbitSaturation O Kphys
    let Qm := fun x => actualSignProjection (Sm x)
    let R := fun x => actualPolarComparison (Pm x) (Qm x)
    IsCompact Kphys → (∀ i, 0 < r i) →
    (∀ x, O 1 x = x) → (∀ g d x, O (g * d) x = O g (O d x)) →
    (∀ i, V' i = orbitCoverOpen O Vsmall i) →
    (∀ i j, IsActualOverlapCompactExhaustion (W i j) (Kex (i,j))) →
    ExhaustedOverlapRowsOf (fun q => W q.1 q.2) Kex
      (fun q n => h n q.1 q.2) (fun q n => D n q.1 q.2) G H DL →
    ActualCocycle V' hbase →
    (∀ g i, MapsTo (O g) (V' i) (V' (p g i))) →
    (∀ i j, ContinuousOn (fun x => (hbase i j x : Matrix2)) (V' i ∩ V' j)) →
    (∀ i j x, x ∈ V' i → x ∈ V' j → (hbase i j x : Matrix2) = H (i,j) (back i x)) →
    (∀ g i j x, x ∈ V' i → x ∈ V' j →
      hbase (p g i) (p g j) (O g x) = τ g * hbase i j x * (τ g)⁻¹) →
    SupportedCutoffs Vsmall η →
    (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) →
    (∀ x ∈ Kphys, ∃ i, 0 < η i x) → IsCompact K' →
    IsOpen Wp → K' ⊆ Wp → Wp ⊆ Ω →
    (∀ i x, x ∈ Ω → x ∈ V' i → Pm x = localProjection ψp hbase i x) →
    (∀ x ∈ Ω, IsNativeProjection (Pm x)) → ContinuousOn Pm Ω →
    ContDiffOn ℝ ∞ Qm Wp →
    (∀ x ∈ Wp, IsNativeProjection (Qm x) ∧
      (Matrix.instL2OpNormedAddCommGroup).norm (Qm x - Pm x) < 1) →
    (∀ g x, x ∈ Wp → Qm (O g x) = B g * Qm x * (B g)ᴴ ∧
      R (O g x) = B g * R x * (B g)ᴴ) →
    (open scoped Matrix.Norms.L2Operator in
      IsOpen Ω ∧ Ω ⊆ ⋃ i, V' i ∧
      ∃ (C : OrbitIndex ν I → Set E4)
        (g' : ℕ → OrbitIndex ν I → OrbitIndex ν I → E4 → SU2)
        (r' : ℕ → OrbitIndex ν I → OrbitIndex ν I → Fin 4 → E4 → Matrix2),
        let ζ := fun n (i : OrbitIndex ν I) x =>
          orbitCoverGauge O τ (stageGauge n) i (back i x)
        let g := fun n i j x => ζ n i x * (ζ n j x)⁻¹
        let F := actualColumn ψp hbase
        let Fn := fun n => actualColumn ψp (g' n)
        (∀ i, IsCompact (C i) ∧ C i ⊆ K' ∩ V' i) ∧ K' ⊆ ⋃ i, C i ∧
        (∀ n, ActualCocycle V' (g' n)) ∧
        (∀ n i j, ContinuousOn (fun x => (g' n i j x : Matrix2)) (V' i ∩ V' j) ∧
          (fun x => (g' n i j x : Matrix2)) =ᵐ[(volume : Measure E4).restrict (V' i ∩ V' j)]
            (fun x => (g n i j x : Matrix2)) ∧
          ∀ k, ContinuousOn (r' n i j k) (V' i ∩ V' j) ∧
            r' n i j k =ᵐ[(volume : Measure E4).restrict (V' i ∩ V' j)]
              (fun x => D n i j k (back i x))) ∧
        (∀ a n i j x, x ∈ V' i → x ∈ V' j →
          g' n (p a i) (p a j) (O a x) = τ a * g' n i j x * (τ a)⁻¹) ∧
        (∀ i j Kc, IsCompact Kc → Kc ⊆ V' i ∩ V' j →
          TendstoUniformlyOn (fun n x => (g' n i j x : Matrix2))
            (fun x => (hbase i j x : Matrix2)) atTop Kc ∧
          ∀ k, TendstoUniformlyOn (fun n => r' n i j k)
            (fun x => DL (i,j) k (back i x)) atTop Kc) ∧
        ActualStageOverlapLimits V' ψp C g' hbase ∧
        ∃ (Pn : ℕ → E4 → AmbientMatrix (OrbitIndex ν I)) (Nt : ℕ) (ρ : ℝ),
              let V := fun n x => actualPolarComparison (Pn (n + Nt) x) (Pm x)
              let T := fun n x => R x * V n x
              let gNative := fun n i x => (F i x)ᴴ * V n x * Fn (n + Nt) i x
              (∀ n, ContinuousOn (Pn n) Ω) ∧
              (∀ n i x, x ∈ Ω → x ∈ V' i → Pn n x = localProjection ψp (g' n) i x) ∧
              TendstoUniformlyOn Pn Pm atTop K' ∧ 0 ≤ ρ ∧ ρ < 1 ∧
              (∀ n x, x ∈ K' → ‖Pn (n + Nt) x - Pm x‖ ≤ ρ ∧
                ‖actualPolarTest (Pn (n + Nt) x) (Pm x)‖ ≤ ρ) ∧
              TendstoUniformlyOn V Pm atTop K' ∧ TendstoUniformlyOn T R atTop K' ∧
              (∀ n x, x ∈ K' → (V n x)ᴴ * V n x = Pn (n + Nt) x ∧ V n x * (V n x)ᴴ = Pm x ∧
                (T n x)ᴴ * T n x = Pn (n + Nt) x ∧ T n x * (T n x)ᴴ = Qm x ∧ (R x)ᴴ * T n x = V n x) ∧
              (∀ g n x, x ∈ K' → V n (O g x) = B g * V n x * (B g)ᴴ ∧
                T n (O g x) = B g * T n x * (B g)ᴴ) ∧
              (∀ n i x, x ∈ K' → x ∈ V' i →
                let L := actualAveragedHom ψp hbase (g' (n + Nt)) i x
                gNative n i x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                gNative n i x = L * (∑' m : ℕ, inverseRootCoeff m • (Lᴴ * L - 1) ^ m) ∧
                (gNative n i x)ᴴ * gNative n i x = 1 ∧ gNative n i x * (gNative n i x)ᴴ = 1 ∧
                F i x * gNative n i x = V n x * Fn (n + Nt) i x) ∧
              (∀ n i j x, x ∈ K' → x ∈ V' i → x ∈ V' j →
                gNative n i x * (g' (n + Nt) i j x : Matrix2) = (hbase i j x : Matrix2) * gNative n j x) ∧
              (∀ g n i x, x ∈ K' → x ∈ V' i →
                gNative n (p g i) (O g x) * (τ g : Matrix2) = (τ g : Matrix2) * gNative n i x) ∧
              ∀ i, TendstoUniformlyOn (fun n => gNative n i) (fun _ => (1 : Matrix2)) atTop (C i))


open OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
  (the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer)
open OriginalExhaustedStagesSupplyTheirActualCommonHomInput
  (the_original_exhausted_stages_supply_their_same_common_hom_input)
open OriginalStageCocyclesReachTheirActualCommonPolarBundle
  (the_original_stage_cocycles_reach_their_actual_common_polar_bundle)

theorem the_same_actual_stored_stages_reach_their_already_selected_polar_bundle :
    ExpectedActualStoredStagesReachTheirSameSelectedPolarBundle.{u} := by
  intro ν ell _ I _ _ O c r Kphys stageGauge Kex G H DL D hbase η Pm Sm Wp
    U τ p chart back W V' B h Vsmall ψp Ω K' Qm R hKphys hr hId hMul hChart hKex
    hExhausted hCocycle hMaps hBaseCont hBaseRead hEquivar hη hηSmooth hPos
    hOrbitC hWp hOrbitWp hWpΩ hPm hPmProj hPmCont hQmSmooth hQmClose hDeckPolar
  let g := fun n (i j : OrbitIndex ν I) x =>
    orbitCoverGauge O τ (stageGauge n) i (back i x) *
      (orbitCoverGauge O τ (stageGauge n) j (back j x))⁻¹
  let w := fun (d : DeckGroup ν) (_ : OrbitIndex ν I) (_ : E4) => τ d
  obtain ⟨φ, hφ, hPhysical, hDomain⟩ :=
    OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles.the_actual_stored_orbit_charts_give_their_same_measured_homeomorphisms.{u}
      ν I O c r hr
  obtain ⟨hStage, hSpatial, hPhysicalMaps, hStageDeck, hPulledRead⟩ :=
    OriginalStoredCoulombStagesKeepTheirActualPhysicalCocycles.the_actual_stored_physical_stage_cocycles_keep_their_original_deck_and_relative_values.{u}
      ν ell I O c r stageGauge hr hMul
  have hDom : (fun ij : OrbitIndex ν I × OrbitIndex ν I =>
      (φ ij.1) ⁻¹' (V' ij.1 ∩ V' ij.2)) = (fun ij => W ij.1 ij.2) :=
    funext hDomain
  have hPull : (fun (ij : OrbitIndex ν I × OrbitIndex ν I) n x =>
        (g n ij.1 ij.2 (φ ij.1 x) : Matrix2)) = (fun ij n => h n ij.1 ij.2) := by
    funext ij n x
    rw [(hφ ij.1).1]
    exact hPulledRead n ij.1 ij.2 x
  have hRows :
      ExhaustedOverlapRowsOf (fun ij => (φ ij.1) ⁻¹' (V' ij.1 ∩ V' ij.2)) Kex
        (fun ij n x => (g n ij.1 ij.2 (φ ij.1 x) : Matrix2))
        (fun ij n => D n ij.1 ij.2) G H DL := by
    rw [hDom, hPull]
    exact hExhausted
  have hBaseInChart (i j : OrbitIndex ν I) (x : E4)
      (hi : x ∈ V' i) (hj : x ∈ V' j) :
      (hbase i j x : Matrix2) = H (i,j) ((φ i).symm x) := by
    rw [(hφ i).2]
    exact hBaseRead i j x hi hj
  have hLocalExhaustion (ij : OrbitIndex ν I × OrbitIndex ν I) :
      IsActualOverlapCompactExhaustion ((φ ij.1) ⁻¹' (V' ij.1 ∩ V' ij.2)) (Kex ij) := by
    have hWindow : (φ ij.1) ⁻¹' (V' ij.1 ∩ V' ij.2) = W ij.1 ij.2 := congrFun hDom ij
    rw [hWindow]
    exact hKex ij.1 ij.2
  obtain ⟨g', r', hReads, hCoc, hStageEquivar, _, hUniform, hHom⟩ :=
    the_original_exhausted_stages_supply_their_same_common_hom_input.{u,0}
      (OrbitIndex ν I) (DeckGroup ν) V' φ Kex g hbase
      (fun ij n => D n ij.1 ij.2) G H DL (fun d x => O d x) p w
      hPhysical hLocalExhaustion hRows hBaseInChart hStage
      hSpatial hPhysicalMaps (fun _ _ => continuous_const)
      (fun d n i j x _ _ => hStageDeck d n i j x)
  obtain ⟨_, _, hOpenΩ, _, hOrbitCover, hDeckMaps, _, hCutSupport, hCutSmooth, hWeights, _⟩ :=
    the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer.{u}
      ν I O c r Kphys η hKphys hId hMul hηSmooth hη hPos
  have hChartCover (i : OrbitIndex ν I) :
      V' i = orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) i :=
    hChart i
  have hCover : Ω ⊆ ⋃ i, V' i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hOrbitCover hx)
    exact Set.mem_iUnion.mpr ⟨i, (hChartCover i).symm ▸ hi⟩
  have hSupported : SupportedCutoffs V' ψp := by
    intro i
    rw [hChartCover i]
    exact hCutSupport i
  have hKΩ : K' ⊆ Ω := hOrbitWp.trans hWpΩ
  -- The same cutoffs give closed subsets of the same physical windows.
  let C := fun i => K' ∩ tsupport (ψp i)
  have hC (i : OrbitIndex ν I) : IsCompact (C i) ∧ C i ⊆ K' ∩ V' i :=
    ⟨hOrbitC.inter_right (isClosed_tsupport (ψp i)), fun _ hx => ⟨hx.1, (hSupported i).2 hx.2⟩⟩
  have hCCover : K' ⊆ ⋃ i, C i := by
    intro x hx
    obtain ⟨i, hi⟩ := hKΩ hx
    exact Set.mem_iUnion.mpr ⟨i, hx, subset_tsupport _ (ne_of_gt hi)⟩
  have hOverlap := hHom ψp C hSupported (fun i => ⟨(hC i).1, (hC i).2.trans inter_subset_right⟩)
  refine ⟨hOpenΩ, hCover, C, g', r', hC, hCCover, hCoc, ?_, hStageEquivar, ?_,
    hOverlap, ?_⟩
  · intro n i j
    refine ⟨(hReads n i j).1, (hReads n i j).2.1,
      fun k => ⟨((hReads n i j).2.2 k).1, ?_⟩⟩
    change r' n i j k =ᵐ[(volume : Measure E4).restrict (V' i ∩ V' j)]
      (fun x => D n i j k (back i x))
    simpa only [(hφ i).2] using ((hReads n i j).2.2 k).2
  · intro i j C' hC' hC'V
    simpa only [(hφ i).2] using hUniform i j C' hC' hC'V
  · exact the_original_stage_cocycles_reach_their_actual_common_polar_bundle.{u,0}
      (OrbitIndex ν I) (DeckGroup ν) V' Ω K' C ψp g' hbase
      (fun d x => O d x) p w Pm Qm hOpenΩ hCover (fun i => (hPhysical i).1)
      (fun i => (hCutSmooth i).1) hSupported (fun _ hx => hx) hOrbitC hKΩ hC hCCover
      hCoc hCocycle (fun n i j => (hReads n i j).1) hBaseCont hOverlap
      (fun d => ⟨(hDeckMaps d).2, (hDeckMaps d).1⟩) hMaps hWeights
      (fun d n => hStageEquivar d n) hEquivar hPmCont (hQmSmooth.continuousOn.mono hOrbitWp)
      hPm (fun x hx => ⟨hPmProj x (hKΩ hx), hQmClose x (hOrbitWp hx)⟩)
      (fun d x hx => (hDeckPolar d x (hOrbitWp hx)).1)

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesReachTheirAlreadySelectedPolarBundle
