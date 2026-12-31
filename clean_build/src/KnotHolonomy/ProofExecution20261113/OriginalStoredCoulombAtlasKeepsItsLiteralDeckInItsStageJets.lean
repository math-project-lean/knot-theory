import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndItsStagesHaveOneActualNativeBundle
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualPhysicalFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesReachTheirAlreadySelectedPolarBundle
import KnotHolonomy.ProofExecution20261113.OriginalSelectedStageProjectionsKeepTheirActualClassicalConvergence
import KnotHolonomy.ProofExecution20261113.OriginalStagePolarTransportKeepsItsActualUniformFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageJetsKeepTheirActualOperatorNorm
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralDeckInWeakNativeCurvature

noncomputable section
open Set Filter MeasureTheory Matrix TopologicalSpace KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000
set_option Elab.async false
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralDeckInItsStageJets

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
open OriginalAxisCoulombCoverKeepsItsActualFundamentalDeck (orbitCoverCutoff orbitCoverGauge)
open OriginalStageCocyclesReachTheirActualCommonPolarBundle (ActualStageOverlapLimits actualAveragedHom)
open OriginalAmbientCoulombProjectionHasItsActualInverseRoots (inverseRootCoeff)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (SupportedCutoffs localProjection AmbientMatrix)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison (quaternionicConj)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (IsNativeProjection actualSignProjection actualPolarComparison)

open ASDSectors (NativeSU2Bundle)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (FrameColumn actualWeight actualColumn)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (NativeProjectionFrame actualNormalizedProjectedFrame)
open OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
  (NativeRealizationOfProjectionFrames)

open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap (actualPolarTest)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (strongSixOnWindow)
local notation "Dₓ" => OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore.D

open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (SmoothFirstApproximation SmoothSecondApproximation WeakFirstJet WeakSecondJet
    derivativeRow chainFirst chainSecond)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature
  (polarGaugeValue polarGaugeFirst polarGaugeSecond nativeWeakGaugeValue nativeWeakGaugeJet
    nativeMatrixCurvature)

open private actualWeakPolarTailWithNativeCurvature from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualPhysicalFirstJets

def ExpectedActualStoredCoulombAtlasAndItsStagesHaveOneSameActualNativeBundleWithLiteralDeck : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (S K W₀ P Kphys : Set E4) (x₀ : E4) (z : ℕ → E4) (ρ : ℕ → ℝ)
    (A : ℕ → Fin 4 → E4 → V) (c : I → E4) (r : I → ℝ)
    (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (stage : I → ℕ → NativeCoulombStage X) (v : ℕ → I → GaugeSecondJet)
    (Ain : ℕ → I → Fin 4 → E4 → V)
    (E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β : ℝ) (χ : E4 → ℝ)
    (energy : ℕ → ℝ) (t : ℕ → ℕ),
    let U := Metric.ball (0 : E4) (1 / 8)
    let μU : Measure E4 := volume.restrict U
    let Lchart := fun i (x : E4) => c i + r i • x
    let ψ := fun n (x : E4) => z n + ρ n • x
    let centered := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
    let Aphys := fun n i k x => r i • axisNativeStage z ρ A n k (Lchart i x)
    let u := fun n i => (stage i n).aGauge
    let a := fun n i => actualStageNativeValue (stage i) n
    let J := fun n i l k x => ((stage i n).a k).val.2 l x
    IsCompact K → IsOpen W₀ → U ⊆ W₀ → W₀ ⊆ K → K ⊆ innerBall →
    IsCompact P → P ⊆ W₀ →
    IsCompact Kphys → Kphys ⊆ ⋃ i, Metric.ball (c i) (r i / 8) → actualTraceGraph X tr →
    0 ≤ E → 0 ≤ Z → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ Csec → 0 ≤ A₄ → 0 ≤ M₀ →
    (∀ i, NativeCoulombStageBounds basis K E Z Q C₃ C₆ Csec A₄ M₀ (stage i)) →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ W₀ →
    (∀ x ∈ P, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) →
    IsOpen S → x₀ ∈ S → Tendsto z atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) →
    (∀ n, 0 < ρ n ∧ ASDGeometry.normalProjection (z n - x₀) = 0) →
    (∀ i, 0 < r i) →
    (∀ n (k : ℤ) (i : Fin 4), A n i =ᵐ[(volume : Measure E4).restrict S] fun x =>
      ∑ j : Fin 4, integerRotationEntry ν k j i • actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
    (∀ n i, weakMatrixSecond (v n i) ∧
      ((fun x : E4 => (v n i).1 x) =ᵐ[μ] (fun x => (u n i x : Matrix2))) ∧
      (∀ k, Ain n i k =ᵐ[μ] Aphys n i k) ∧
      (∀ᵐ x ∂μ, ∀ k, (v n i).2.1 k x =
        (u n i x : Matrix2) * matrixRead (Ain n i k x) - matrixRead (a n i k x) * (u n i x : Matrix2)) ∧
      OriginalNativeAffineWeakRows U U (a n i) (J n i)) →
    0 ≤ Amax → 0 ≤ Jmax →
    (∀ n i k, ∀ᵐ x ∂μU, ‖a n i k x‖ ≤ Amax) →
    (∀ n i l k, MemLp (J n i l k) 6 μU ∧ lpNorm (J n i l k) 6 μU ≤ Jmax) →
    StrictMono t → 0 < β → Tendsto (energy ∘ t) atTop (𝓝 β) →
    ∃ (q : ℕ → ℕ) (L : I → NativeCoulombLimit K m) (ε : ℝ) (N : ℕ)
      (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
      (s : ℕ → ℕ) (Kex : OrbitIndex ν I × OrbitIndex ν I → ℕ → Set E4)
      (G : (p : OrbitIndex ν I × OrbitIndex ν I) → (n : ℕ) → OverlapWindowLimit (Kex p n))
      (H : OrbitIndex ν I × OrbitIndex ν I → E4 → Matrix2)
      (DL : OrbitIndex ν I × OrbitIndex ν I → Fin 4 → E4 → Matrix2)
      (hbase : OrbitIndex ν I → OrbitIndex ν I → E4 → SU2),
      let M := Metric.ball x₀ ε
      let t₀ := t ∘ q
      let τ := actualFiniteDeckLift ν ell
      let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
      let chart := orbitStageChart O c r
      let back := orbitStageBack O c r
      let T := fun i j => back j ∘ chart i
      let W := orbitStageOverlap O c r
      let V' := fun i => chart i '' U
      let B := fun g : DeckGroup ν => deckBlocks (p g) (fun _ (_ : E4) => τ g) (0 : E4)
      let t' := t₀ ∘ fun n : ℕ => n + N
      let σ := fun n => s n + N
      let ar := fun n (i : OrbitIndex ν I) =>
        rotatedNativeForm 0 (O i.1).symm (τ i.1) (a (t₀ (σ n)) i.2)
      let Jr := fun n (i : OrbitIndex ν I) =>
        rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (J (t₀ (σ n)) i.2)
      let h := fun n => orbitStageRelativeValue O τ c r (u (t₀ (σ n)))
      let br := fun n (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • ar n j k (T i j x)
      let Kr := fun n (i j : OrbitIndex ν I) l k x => (r i.2 / r j.2)^2 • Jr n j l k (T i j x)
      let D := fun n i j => overlapRelativeRow (h n i j) (ar n i) (br n i j)
      let Astar := fun i : OrbitIndex ν I =>
        rotatedNativeForm 0 (O i.1).symm (τ i.1) (nativeLimitValue basis (L i.2))
      let Jstar := fun i : OrbitIndex ν I =>
        rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (nativeLimitOrderedJet basis (L i.2))
      let Bstar := fun (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • Astar j k (T i j x)
      let JBstar := fun (i j : OrbitIndex ν I) l k x => (r i.2 / r j.2)^2 • Jstar j l k (T i j x)
      let Alim := fun (i : OrbitIndex ν I) k x => (r i.2)⁻¹ • Astar i k (back i x)
      let Jlim := fun (i : OrbitIndex ν I) l k x => ((r i.2)⁻¹)^2 • Jstar i l k (back i x)
      StrictMono q ∧ (∀ i, NativeCoulombLimitOf W₀ P basis (stage i ∘ t₀) (L i)) ∧
      0 < ε ∧ M ⊆ S ∧ StrictMono t' ∧ StrictMono σ ∧ StrictMono (t₀ ∘ σ) ∧
      Tendsto (energy ∘ t₀ ∘ σ) atTop (𝓝 β) ∧
      (∀ n i, ψ (t' n) '' V' i ⊆ M) ∧
      (∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
      (∀ k : ℤ, τ (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
      (∀ x, O 1 x = x) ∧ (∀ g d x, O (g * d) x = O g (O d x)) ∧
      (∀ i, V' i = orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) i) ∧
      (∀ n i j, overlapRelativeW26 (W i j) (h n i j) (ar n i) (br n i j) (Jr n i) (Kr n i j)) ∧
      (∀ i j, IsActualOverlapCompactExhaustion (W i j) (Kex (i,j))) ∧
      ExhaustedOverlapRowsOf (fun q => W q.1 q.2) Kex
        (fun q n => h n q.1 q.2) (fun q n => D n q.1 q.2) G H DL ∧
      ActualCocycle V' hbase ∧ NativeDeckLaw (fun g x => O g x) B ∧
      (∀ g i, MapsTo (O g) (V' i) (V' (p g i))) ∧
      (∀ i j, ContinuousOn (fun x => (hbase i j x : Matrix2)) (V' i ∩ V' j)) ∧
      (∀ i j x, x ∈ V' i → x ∈ V' j → (hbase i j x : Matrix2) = H (i,j) (back i x)) ∧
      (∀ g i j x, x ∈ V' i → x ∈ V' j → hbase (p g i) (p g j) (O g x) = τ g * hbase i j x * (τ g)⁻¹) ∧
      (∀ i j : OrbitIndex ν I,
        let Hb := fun x => (hbase i j x : Matrix2)
        let Db := fun k x => (r i.2)⁻¹ • DL (i,j) k (back i x)
        let Qb := fun l k x => ((r i.2)⁻¹)^2 •
          overlapRelativeSecondRow (H (i,j)) (Astar i) (Bstar i j) (Jstar i) (JBstar i j) l k (back i x)
        (∀ k, ContinuousOn (Alim i k) (V' i ∩ V' j) ∧ ContinuousOn (Alim j k) (V' i ∩ V' j)) ∧
        (∀ k x, x ∈ V' i ∩ V' j → Db k x = overlapRelativeRow Hb (Alim i) (Alim j) k x) ∧
        MatrixOverlapJet (V' i ∩ V' j) Hb Db Qb ∧
        overlapRelativeW26 (V' i ∩ V' j) Hb (Alim i) (Alim j) (Jlim i) (Jlim j)) ∧
      ∃ (η : I → E4 → ℝ) (Pm Sm : E4 → AmbientMatrix (DeckGroup ν × I)) (Wp : Set E4),
        let Vsmall := fun i => Metric.ball (c i) (r i / 8)
        let ψp := orbitCoverCutoff O η
        let Ω := {x : E4 | ∃ q, 0 < ψp q x}
        let K' := orbitSaturation O Kphys
        let Qm := fun x => actualSignProjection (Sm x)
        let R := fun x => actualPolarComparison (Pm x) (Qm x)
        SupportedCutoffs Vsmall η ∧ (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) ∧
        (∀ x ∈ Kphys, ∃ i, 0 < η i x) ∧ IsCompact K' ∧ Kphys ⊆ K' ∧
        IsOpen Wp ∧ K' ⊆ Wp ∧ Wp ⊆ Ω ∧ (∀ g, MapsTo (O g) Wp Wp) ∧
        (∀ i x, x ∈ Ω → x ∈ V' i → Pm x = localProjection ψp hbase i x) ∧
        (∀ x ∈ Ω, IsNativeProjection (Pm x)) ∧ ContinuousOn Pm Ω ∧ ContDiff ℝ ∞ Sm ∧
        ContDiffOn ℝ ∞ Qm Wp ∧ (∀ x ∈ Wp, IsNativeProjection (Qm x) ∧ (Matrix.instL2OpNormedAddCommGroup).norm (Qm x - Pm x) < 1) ∧
        (∀ x ∈ K', (Matrix.instL2OpNormedAddCommGroup).norm (Qm x - Pm x) < (1 / 4 : ℝ)) ∧ ContinuousOn R Wp ∧
        (∀ g x, x ∈ Wp → Qm (O g x) = B g * Qm x * (B g)ᴴ ∧ R (O g x) = B g * R x * (B g)ᴴ) ∧
        (∀ x ∈ Wp, (R x)ᴴ * R x = Pm x ∧ R x * (R x)ᴴ = Qm x ∧
          Qm x * R x = R x ∧ R x * Pm x = R x ∧ quaternionicConj (R x) = R x) ∧
        (open scoped Matrix.Norms.L2Operator in
          ∃ (n : ℕ) (z₀ : Fin n → K') (j₀ : Fin n → OrbitIndex ν I)
            (U₀ : Fin n → Set E4) (Ωn : Opens E4),
            let Jn := DeckGroup ν × Fin n
            let Oₙ := fun i : Jn => O i.1 '' U₀ i.2
            let F₀ := fun i x => actualNormalizedProjectedFrame (Qm x)
              (actualColumn ψp hbase (j₀ i) (z₀ i))
            let Fₙ := fun (i : Jn) x => B i.1 * F₀ i.2 ((O i.1⁻¹) x)
            let deckIndex := fun (g : DeckGroup ν) (i : Jn) => (g * i.1, i.2)
            (↑Ωn : Set E4) = ⋃ i, Oₙ i ∧ K' ⊆ (↑Ωn : Set E4) ∧ (↑Ωn : Set E4) ⊆ Wp ∧
            (∀ i, (z₀ i : E4) ∈ U₀ i ∧ (z₀ i : E4) ∈ V' (j₀ i) ∧
              IsOpen (U₀ i) ∧ U₀ i ⊆ Wp ∧ ContDiffOn ℝ ∞ (F₀ i) (U₀ i) ∧
              ∀ x ∈ U₀ i, NativeProjectionFrame (Qm x) (F₀ i x)) ∧
            (∀ i, IsOpen (Oₙ i) ∧ ContDiffOn ℝ ∞ (Fₙ i) (Oₙ i) ∧
              ∀ x ∈ Oₙ i, NativeProjectionFrame (Qm x) (Fₙ i x)) ∧
            (∀ g, MapsTo (O g) (↑Ωn : Set E4) ↑Ωn) ∧
            (∀ g i, MapsTo (O g) (Oₙ i) (Oₙ (deckIndex g i))) ∧
            (∀ g i x, Fₙ (deckIndex g i) (O g x) = B g * Fₙ i x) ∧
            ∃ (h' : Jn → Jn → E4 → SU2) (indexAt : Ωn → Jn) (Nn : NativeSU2Bundle.{0} Ωn),
              ActualCocycle Oₙ h' ∧
              (∀ i j, ContDiffOn ℝ ∞ (fun x => (h' i j x : Matrix2)) (Oₙ i ∩ Oₙ j)) ∧
              (∀ i j x, x ∈ Oₙ i → x ∈ Oₙ j → (h' i j x : Matrix2) = (Fₙ i x)ᴴ * Fₙ j x) ∧
              (∀ g i j x, x ∈ Oₙ i → x ∈ Oₙ j →
                h' (deckIndex g i) (deckIndex g j) (O g x) = h' i j x) ∧
              NativeRealizationOfProjectionFrames Ωn Oₙ Qm Fₙ h' indexAt Nn ∧
              (open scoped Matrix.Norms.Elementwise in
                ∀ (i : OrbitIndex ν I) (j : Jn) (Kc Wc : Set E4),
                  let weight := actualWeight ψp
                  let Hb := fun q x => (hbase q i x : Matrix2)
                  let Db := fun (q : OrbitIndex ν I) k x => (r q.2)⁻¹ • DL (q,i) k (back q x)
                  let Qb := fun (q : OrbitIndex ν I) l k x => ((r q.2)⁻¹)^2 •
                    overlapRelativeSecondRow (H (q,i)) (Astar q) (Bstar q i) (Jstar q) (JBstar q i) l k (back q x)
                  let F := actualColumn ψp hbase i
                  let DF : Fin 4 → E4 → FrameColumn (OrbitIndex ν I) := fun k x p b =>
                    Dₓ (weight p.1) k x • Hb p.1 x p.2 b + weight p.1 x • Db p.1 k x p.2 b
                  let JF : Fin 4 → Fin 4 → E4 → FrameColumn (OrbitIndex ν I) := fun l k x p b =>
                    Dₓ (Dₓ (weight p.1) k) l x • Hb p.1 x p.2 b +
                      Dₓ (weight p.1) k x • Db p.1 l x p.2 b +
                      Dₓ (weight p.1) l x • Db p.1 k x p.2 b +
                      weight p.1 x • Qb p.1 l k x p.2 b
                  IsCompact Kc → Kc ⊆ V' i ∩ Oₙ j → IsOpen Wc → Wc ⊆ Kc →
                  ∃ f : ℕ → E4 → FrameColumn (OrbitIndex ν I),
                    (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
                    ContinuousOn F Kc ∧ (∀ k, ContinuousOn (DF k) Kc) ∧
                    TendstoUniformlyOn f F atTop Kc ∧
                    (∀ k, TendstoUniformlyOn (fun n => Dₓ (f n) k) (DF k) atTop Kc) ∧
                    strongSixOnWindow Wc f F ∧
                    (∀ k, strongSixOnWindow Wc (fun n => Dₓ (f n) k) (DF k)) ∧
                    (∀ l k, strongSixOnWindow Wc (fun n => Dₓ (Dₓ (f n) k) l) (JF l k)) ∧
                    (∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ n x, x ∈ Kc →
                      ‖f n x‖ ≤ Mc ∧ ‖F x‖ ≤ Mc ∧ ∀ k, ‖Dₓ (f n) k x‖ ≤ Mc ∧ ‖DF k x‖ ≤ Mc) ∧
                    actualWeakPolarTailWithNativeCurvature Kc Wc f F DF JF Pm Qm (Fₙ j) (Alim i) (Jlim i)) ∧
              IsOpen Ω ∧ Ω ⊆ ⋃ i, V' i ∧
              ∃ (C : OrbitIndex ν I → Set E4)
                (g' : ℕ → OrbitIndex ν I → OrbitIndex ν I → E4 → SU2)
                (r' : ℕ → OrbitIndex ν I → OrbitIndex ν I → Fin 4 → E4 → Matrix2),
                let ζ := fun n (i : OrbitIndex ν I) x =>
                  orbitCoverGauge O τ (u (t₀ (σ n))) i (back i x)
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

def ExpectedActualStoredCoulombAtlasAndStagesKeepTheirSamePhysicalFirstJetsWithLiteralDeck : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (S K W₀ P Kphys : Set E4) (x₀ : E4) (z : ℕ → E4) (ρ : ℕ → ℝ)
    (A : ℕ → Fin 4 → E4 → V) (c : I → E4) (r : I → ℝ)
    (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
    (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
    (stage : I → ℕ → NativeCoulombStage X) (v : ℕ → I → GaugeSecondJet)
    (Ain : ℕ → I → Fin 4 → E4 → V)
    (E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β : ℝ) (χ : E4 → ℝ)
    (energy : ℕ → ℝ) (t : ℕ → ℕ),
    let U := Metric.ball (0 : E4) (1 / 8)
    let μU : Measure E4 := volume.restrict U
    let Lchart := fun i (x : E4) => c i + r i • x
    let ψ := fun n (x : E4) => z n + ρ n • x
    let centered := fun k (x : E4) => x₀ + integerDeck ν k (x - x₀)
    let Aphys := fun n i k x => r i • axisNativeStage z ρ A n k (Lchart i x)
    let u := fun n i => (stage i n).aGauge
    let a := fun n i => actualStageNativeValue (stage i) n
    let J := fun n i l k x => ((stage i n).a k).val.2 l x
    IsCompact K → IsOpen W₀ → U ⊆ W₀ → W₀ ⊆ K → K ⊆ innerBall →
    IsCompact P → P ⊆ W₀ →
    IsCompact Kphys → Kphys ⊆ ⋃ i, Metric.ball (c i) (r i / 8) → actualTraceGraph X tr →
    0 ≤ E → 0 ≤ Z → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ → 0 ≤ Csec → 0 ≤ A₄ → 0 ≤ M₀ →
    (∀ i, NativeCoulombStageBounds basis K E Z Q C₃ C₆ Csec A₄ M₀ (stage i)) →
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ W₀ →
    (∀ x ∈ P, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) →
    IsOpen S → x₀ ∈ S → Tendsto z atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) →
    (∀ n, 0 < ρ n ∧ ASDGeometry.normalProjection (z n - x₀) = 0) →
    (∀ i, 0 < r i) →
    (∀ n (k : ℤ) (i : Fin 4), A n i =ᵐ[(volume : Measure E4).restrict S] fun x =>
      ∑ j : Fin 4, integerRotationEntry ν k j i • actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
    (∀ n i, weakMatrixSecond (v n i) ∧
      ((fun x : E4 => (v n i).1 x) =ᵐ[μ] (fun x => (u n i x : Matrix2))) ∧
      (∀ k, Ain n i k =ᵐ[μ] Aphys n i k) ∧
      (∀ᵐ x ∂μ, ∀ k, (v n i).2.1 k x =
        (u n i x : Matrix2) * matrixRead (Ain n i k x) - matrixRead (a n i k x) * (u n i x : Matrix2)) ∧
      OriginalNativeAffineWeakRows U U (a n i) (J n i)) →
    0 ≤ Amax → 0 ≤ Jmax →
    (∀ n i k, ∀ᵐ x ∂μU, ‖a n i k x‖ ≤ Amax) →
    (∀ n i l k, MemLp (J n i l k) 6 μU ∧ lpNorm (J n i l k) 6 μU ≤ Jmax) →
    StrictMono t → 0 < β → Tendsto (energy ∘ t) atTop (𝓝 β) →
    ∃ (q : ℕ → ℕ) (L : I → NativeCoulombLimit K m) (ε : ℝ) (N : ℕ)
      (O : DeckGroup ν → E4 ≃ₗᵢ[ℝ] E4)
      (s : ℕ → ℕ) (Kex : OrbitIndex ν I × OrbitIndex ν I → ℕ → Set E4)
      (G : (p : OrbitIndex ν I × OrbitIndex ν I) → (n : ℕ) → OverlapWindowLimit (Kex p n))
      (H : OrbitIndex ν I × OrbitIndex ν I → E4 → Matrix2)
      (DL : OrbitIndex ν I × OrbitIndex ν I → Fin 4 → E4 → Matrix2)
      (hbase : OrbitIndex ν I → OrbitIndex ν I → E4 → SU2),
      let M := Metric.ball x₀ ε
      let t₀ := t ∘ q
      let τ := actualFiniteDeckLift ν ell
      let p := fun g : DeckGroup ν => orbitCoverPerm (I := I) g
      let chart := orbitStageChart O c r
      let back := orbitStageBack O c r
      let T := fun i j => back j ∘ chart i
      let W := orbitStageOverlap O c r
      let V' := fun i => chart i '' U
      let B := fun g : DeckGroup ν => deckBlocks (p g) (fun _ (_ : E4) => τ g) (0 : E4)
      let t' := t₀ ∘ fun n : ℕ => n + N
      let σ := fun n => s n + N
      let ar := fun n (i : OrbitIndex ν I) =>
        rotatedNativeForm 0 (O i.1).symm (τ i.1) (a (t₀ (σ n)) i.2)
      let Jr := fun n (i : OrbitIndex ν I) =>
        rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (J (t₀ (σ n)) i.2)
      let h := fun n => orbitStageRelativeValue O τ c r (u (t₀ (σ n)))
      let br := fun n (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • ar n j k (T i j x)
      let Kr := fun n (i j : OrbitIndex ν I) l k x => (r i.2 / r j.2)^2 • Jr n j l k (T i j x)
      let D := fun n i j => overlapRelativeRow (h n i j) (ar n i) (br n i j)
      let Astar := fun i : OrbitIndex ν I =>
        rotatedNativeForm 0 (O i.1).symm (τ i.1) (nativeLimitValue basis (L i.2))
      let Jstar := fun i : OrbitIndex ν I =>
        rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (nativeLimitOrderedJet basis (L i.2))
      let Bstar := fun (i j : OrbitIndex ν I) k x => (r i.2 / r j.2) • Astar j k (T i j x)
      let JBstar := fun (i j : OrbitIndex ν I) l k x => (r i.2 / r j.2)^2 • Jstar j l k (T i j x)
      let Alim := fun (i : OrbitIndex ν I) k x => (r i.2)⁻¹ • Astar i k (back i x)
      let Jlim := fun (i : OrbitIndex ν I) l k x => ((r i.2)⁻¹)^2 • Jstar i l k (back i x)
      StrictMono q ∧ (∀ i, NativeCoulombLimitOf W₀ P basis (stage i ∘ t₀) (L i)) ∧
      0 < ε ∧ M ⊆ S ∧ StrictMono t' ∧ StrictMono σ ∧ StrictMono (t₀ ∘ σ) ∧
      Tendsto (energy ∘ t₀ ∘ σ) atTop (𝓝 β) ∧
      (∀ n i, ψ (t' n) '' V' i ⊆ M) ∧
      (∀ (k : ℤ) x, O (Multiplicative.ofAdd (k : ZMod ν)) x = integerDeck ν k x) ∧
      (∀ k : ℤ, τ (Multiplicative.ofAdd (k : ZMod ν)) = integerLift ν ell k) ∧
      (∀ x, O 1 x = x) ∧ (∀ g d x, O (g * d) x = O g (O d x)) ∧
      (∀ i, V' i = orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) i) ∧
      (∀ n i j, overlapRelativeW26 (W i j) (h n i j) (ar n i) (br n i j) (Jr n i) (Kr n i j)) ∧
      (∀ i j, IsActualOverlapCompactExhaustion (W i j) (Kex (i,j))) ∧
      ExhaustedOverlapRowsOf (fun q => W q.1 q.2) Kex
        (fun q n => h n q.1 q.2) (fun q n => D n q.1 q.2) G H DL ∧
      ActualCocycle V' hbase ∧ NativeDeckLaw (fun g x => O g x) B ∧
      (∀ g i, MapsTo (O g) (V' i) (V' (p g i))) ∧
      (∀ i j, ContinuousOn (fun x => (hbase i j x : Matrix2)) (V' i ∩ V' j)) ∧
      (∀ i j x, x ∈ V' i → x ∈ V' j → (hbase i j x : Matrix2) = H (i,j) (back i x)) ∧
      (∀ g i j x, x ∈ V' i → x ∈ V' j → hbase (p g i) (p g j) (O g x) = τ g * hbase i j x * (τ g)⁻¹) ∧
      (∀ i j : OrbitIndex ν I,
        let Hb := fun x => (hbase i j x : Matrix2)
        let Db := fun k x => (r i.2)⁻¹ • DL (i,j) k (back i x)
        let Qb := fun l k x => ((r i.2)⁻¹)^2 •
          overlapRelativeSecondRow (H (i,j)) (Astar i) (Bstar i j) (Jstar i) (JBstar i j) l k (back i x)
        (∀ k, ContinuousOn (Alim i k) (V' i ∩ V' j) ∧ ContinuousOn (Alim j k) (V' i ∩ V' j)) ∧
        (∀ k x, x ∈ V' i ∩ V' j → Db k x = overlapRelativeRow Hb (Alim i) (Alim j) k x) ∧
        MatrixOverlapJet (V' i ∩ V' j) Hb Db Qb ∧
        overlapRelativeW26 (V' i ∩ V' j) Hb (Alim i) (Alim j) (Jlim i) (Jlim j)) ∧
      ∃ (η : I → E4 → ℝ) (Pm Sm : E4 → AmbientMatrix (DeckGroup ν × I)) (Wp : Set E4),
        let Vsmall := fun i => Metric.ball (c i) (r i / 8)
        let ψp := orbitCoverCutoff O η
        let Ω := {x : E4 | ∃ q, 0 < ψp q x}
        let K' := orbitSaturation O Kphys
        let Qm := fun x => actualSignProjection (Sm x)
        let R := fun x => actualPolarComparison (Pm x) (Qm x)
        SupportedCutoffs Vsmall η ∧ (∀ i, ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i)) ∧
        (∀ x ∈ Kphys, ∃ i, 0 < η i x) ∧ IsCompact K' ∧ Kphys ⊆ K' ∧
        IsOpen Wp ∧ K' ⊆ Wp ∧ Wp ⊆ Ω ∧ (∀ g, MapsTo (O g) Wp Wp) ∧
        (∀ i x, x ∈ Ω → x ∈ V' i → Pm x = localProjection ψp hbase i x) ∧
        (∀ x ∈ Ω, IsNativeProjection (Pm x)) ∧ ContinuousOn Pm Ω ∧ ContDiff ℝ ∞ Sm ∧
        ContDiffOn ℝ ∞ Qm Wp ∧ (∀ x ∈ Wp, IsNativeProjection (Qm x) ∧ (Matrix.instL2OpNormedAddCommGroup).norm (Qm x - Pm x) < 1) ∧
        (∀ x ∈ K', (Matrix.instL2OpNormedAddCommGroup).norm (Qm x - Pm x) < (1 / 4 : ℝ)) ∧ ContinuousOn R Wp ∧
        (∀ g x, x ∈ Wp → Qm (O g x) = B g * Qm x * (B g)ᴴ ∧ R (O g x) = B g * R x * (B g)ᴴ) ∧
        (∀ x ∈ Wp, (R x)ᴴ * R x = Pm x ∧ R x * (R x)ᴴ = Qm x ∧
          Qm x * R x = R x ∧ R x * Pm x = R x ∧ quaternionicConj (R x) = R x) ∧
        (open scoped Matrix.Norms.L2Operator in
          ∃ (n : ℕ) (z₀ : Fin n → K') (j₀ : Fin n → OrbitIndex ν I)
            (U₀ : Fin n → Set E4) (Ωn : Opens E4),
            let Jn := DeckGroup ν × Fin n
            let Oₙ := fun i : Jn => O i.1 '' U₀ i.2
            let F₀ := fun i x => actualNormalizedProjectedFrame (Qm x)
              (actualColumn ψp hbase (j₀ i) (z₀ i))
            let Fₙ := fun (i : Jn) x => B i.1 * F₀ i.2 ((O i.1⁻¹) x)
            let deckIndex := fun (g : DeckGroup ν) (i : Jn) => (g * i.1, i.2)
            (↑Ωn : Set E4) = ⋃ i, Oₙ i ∧ K' ⊆ (↑Ωn : Set E4) ∧ (↑Ωn : Set E4) ⊆ Wp ∧
            (∀ i, (z₀ i : E4) ∈ U₀ i ∧ (z₀ i : E4) ∈ V' (j₀ i) ∧
              IsOpen (U₀ i) ∧ U₀ i ⊆ Wp ∧ ContDiffOn ℝ ∞ (F₀ i) (U₀ i) ∧
              ∀ x ∈ U₀ i, NativeProjectionFrame (Qm x) (F₀ i x)) ∧
            (∀ i, IsOpen (Oₙ i) ∧ ContDiffOn ℝ ∞ (Fₙ i) (Oₙ i) ∧
              ∀ x ∈ Oₙ i, NativeProjectionFrame (Qm x) (Fₙ i x)) ∧
            (∀ g, MapsTo (O g) (↑Ωn : Set E4) ↑Ωn) ∧
            (∀ g i, MapsTo (O g) (Oₙ i) (Oₙ (deckIndex g i))) ∧
            (∀ g i x, Fₙ (deckIndex g i) (O g x) = B g * Fₙ i x) ∧
            ∃ (h' : Jn → Jn → E4 → SU2) (indexAt : Ωn → Jn) (Nn : NativeSU2Bundle.{0} Ωn),
              ActualCocycle Oₙ h' ∧
              (∀ i j, ContDiffOn ℝ ∞ (fun x => (h' i j x : Matrix2)) (Oₙ i ∩ Oₙ j)) ∧
              (∀ i j x, x ∈ Oₙ i → x ∈ Oₙ j → (h' i j x : Matrix2) = (Fₙ i x)ᴴ * Fₙ j x) ∧
              (∀ g i j x, x ∈ Oₙ i → x ∈ Oₙ j →
                h' (deckIndex g i) (deckIndex g j) (O g x) = h' i j x) ∧
              NativeRealizationOfProjectionFrames Ωn Oₙ Qm Fₙ h' indexAt Nn ∧
              (open scoped Matrix.Norms.Elementwise in
                ∀ (i : OrbitIndex ν I) (j : Jn) (Kc Wc : Set E4),
                  let weight := actualWeight ψp
                  let Hb := fun q x => (hbase q i x : Matrix2)
                  let Db := fun (q : OrbitIndex ν I) k x => (r q.2)⁻¹ • DL (q,i) k (back q x)
                  let Qb := fun (q : OrbitIndex ν I) l k x => ((r q.2)⁻¹)^2 •
                    overlapRelativeSecondRow (H (q,i)) (Astar q) (Bstar q i) (Jstar q) (JBstar q i) l k (back q x)
                  let F := actualColumn ψp hbase i
                  let DF : Fin 4 → E4 → FrameColumn (OrbitIndex ν I) := fun k x p b =>
                    Dₓ (weight p.1) k x • Hb p.1 x p.2 b + weight p.1 x • Db p.1 k x p.2 b
                  let JF : Fin 4 → Fin 4 → E4 → FrameColumn (OrbitIndex ν I) := fun l k x p b =>
                    Dₓ (Dₓ (weight p.1) k) l x • Hb p.1 x p.2 b +
                      Dₓ (weight p.1) k x • Db p.1 l x p.2 b +
                      Dₓ (weight p.1) l x • Db p.1 k x p.2 b +
                      weight p.1 x • Qb p.1 l k x p.2 b
                  IsCompact Kc → Kc ⊆ V' i ∩ Oₙ j → IsOpen Wc → Wc ⊆ Kc →
                  ∃ f : ℕ → E4 → FrameColumn (OrbitIndex ν I),
                    (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
                    ContinuousOn F Kc ∧ (∀ k, ContinuousOn (DF k) Kc) ∧
                    TendstoUniformlyOn f F atTop Kc ∧
                    (∀ k, TendstoUniformlyOn (fun n => Dₓ (f n) k) (DF k) atTop Kc) ∧
                    strongSixOnWindow Wc f F ∧
                    (∀ k, strongSixOnWindow Wc (fun n => Dₓ (f n) k) (DF k)) ∧
                    (∀ l k, strongSixOnWindow Wc (fun n => Dₓ (Dₓ (f n) k) l) (JF l k)) ∧
                    (∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ n x, x ∈ Kc →
                      ‖f n x‖ ≤ Mc ∧ ‖F x‖ ≤ Mc ∧ ∀ k, ‖Dₓ (f n) k x‖ ≤ Mc ∧ ‖DF k x‖ ≤ Mc) ∧
                    actualWeakPolarTailWithNativeCurvature Kc Wc f F DF JF Pm Qm (Fₙ j) (Alim i) (Jlim i)) ∧
              IsOpen Ω ∧ Ω ⊆ ⋃ i, V' i ∧
              ∃ (C : OrbitIndex ν I → Set E4)
                (g' : ℕ → OrbitIndex ν I → OrbitIndex ν I → E4 → SU2)
                (r' : ℕ → OrbitIndex ν I → OrbitIndex ν I → Fin 4 → E4 → Matrix2),
                let ζ := fun n (i : OrbitIndex ν I) x =>
                  orbitCoverGauge O τ (u (t₀ (σ n))) i (back i x)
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
                      (∀ i, TendstoUniformlyOn (fun n => gNative n i) (fun _ => (1 : Matrix2)) atTop (C i)) ∧
                      ∀ (i : OrbitIndex ν I) (j : Jn) (Kc : Set E4),
                        let Uc := Wp ∩ V' i ∩ Oₙ j
                        let k := fun x => (Fₙ j x)ᴴ * (R x * F i x)
                        let kn := fun n x => (Fₙ j x)ᴴ * (T n x * Fn (n + Nt) i x)
                        IsCompact Kc → Kc ⊆ K' ∩ (V' i ∩ Oₙ j) →
                        IsOpen Uc ∧
                        (∀ x ∈ Kc, ContDiffAt ℝ 1 R x ∧
                          ∀ n, ContDiffAt ℝ 1 (V n) x ∧ ContDiffAt ℝ 1 (T n) x) ∧
                        TendstoUniformlyOn V Pm atTop Kc ∧
                        TendstoUniformlyOn (fun n x => fderiv ℝ (V n) x)
                          (fun x => fderiv ℝ Pm x) atTop Kc ∧
                        TendstoUniformlyOn T R atTop Kc ∧
                        TendstoUniformlyOn (fun n x => fderiv ℝ (T n) x)
                          (fun x => fderiv ℝ R x) atTop Kc ∧
                        (∀ x ∈ Kc, k x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                          ∀ n, kn n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
                            kn n x = k x * gNative n i x) ∧
                        TendstoUniformlyOn kn k atTop Kc ∧
                        TendstoUniformlyOn (fun n x => fderiv ℝ (kn n) x)
                          (fun x => fderiv ℝ k x) atTop Kc)


open KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralDeckInWeakNativeCurvature
  (the_same_actual_stored_coulomb_atlas_has_its_actual_weak_native_curvature_with_literal_deck)
open OriginalStoredCoulombStagesReachTheirAlreadySelectedPolarBundle
  (the_same_actual_stored_stages_reach_their_already_selected_polar_bundle)

open scoped Matrix.Norms.L2Operator in
set_option Elab.async false in
theorem the_same_actual_stored_coulomb_atlas_and_its_stages_have_one_actual_native_bundle_with_literal_deck :
    ExpectedActualStoredCoulombAtlasAndItsStagesHaveOneSameActualNativeBundleWithLiteralDeck.{u} := by
  intro ν ell _ I _ _ S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
    E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t U μU Lchart ψ centered Aphys u a J
    hK hW₀ hU hW₀K hKinner hP hPW₀ hKphys hPhysCover hTrace
    hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStages hχ hχC hχW₀ hχP
    hS hx₀ hz hρ hNormal hr hDeck hGauge hAmax hJmax hA hJ ht hβ hEnergy
  obtain ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hq, hL, hε, hMS, ht',
    hσ, hNativeSeq, hEnergy', hImage, hSpatial, hLift, hId, hMul, hChart, hRelative, hKex,
    hExhausted, hCocycle, hNativeDeck, hMaps, hBaseCont, hBaseRead, hEquivar, hBaseJet,
    η, Pm, Sm, Wp, hη, hηSmooth, hPos, hOrbitC, hOrbitSub, hWp, hOrbitWp,
    hWpΩ, hWpInv, hPm, hPmProj, hPmCont, hSm, hQmSmooth, hQmClose, hSmall,
    hRCont, hDeckPolar, hPolar, n, z₀, j₀, U₀, Ωn, hOnUnion, hKn, hOnWp,
    hSeed, hNativeFrames, hDeckOpen, hDeckMoved, hDeckFrame, h', indexAt, Nn,
    hNativeCocycle, hNativeSmooth, hNativeRead, hNativeEquivar, hRealization, hWindows⟩ :=
    the_same_actual_stored_coulomb_atlas_has_its_actual_weak_native_curvature_with_literal_deck.{u}
      ν ell I S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
      E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t
      hK hW₀ hU hW₀K hKinner hP hPW₀ hKphys hPhysCover hTrace
      hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStages hχ hχC hχW₀ hχP
      hS hx₀ hz hρ hNormal hr hDeck hGauge hAmax hJmax hA hJ ht hβ hEnergy
  refine ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hq, hL, hε, hMS, ht',
    hσ, hNativeSeq, hEnergy', hImage, hSpatial, hLift, hId, hMul, hChart, hRelative, hKex,
    hExhausted, hCocycle, hNativeDeck, hMaps, hBaseCont, hBaseRead, hEquivar, hBaseJet,
    η, Pm, Sm, Wp, hη, hηSmooth, hPos, hOrbitC, hOrbitSub, hWp, hOrbitWp,
    hWpΩ, hWpInv, hPm, hPmProj, hPmCont, hSm, hQmSmooth, hQmClose, hSmall,
    hRCont, hDeckPolar, hPolar, n, z₀, j₀, U₀, Ωn, hOnUnion, hKn, hOnWp,
    hSeed, hNativeFrames, hDeckOpen, hDeckMoved, hDeckFrame, h', indexAt, Nn,
    hNativeCocycle, hNativeSmooth, hNativeRead, hNativeEquivar, hRealization, hWindows, ?_⟩
  let τ := actualFiniteDeckLift ν ell
  let tStage : ℕ → ℕ := fun n => (t ∘ q) (s n + N)
  let stageGauge := fun n => u (tStage n)
  let back := orbitStageBack O c r
  let chart := orbitStageChart O c r
  let ar := fun n (i : OrbitIndex ν I) =>
    rotatedNativeForm 0 (O i.1).symm (τ i.1) (a (tStage n) i.2)
  let D := fun n (i j : OrbitIndex ν I) =>
    overlapRelativeRow (orbitStageRelativeValue O τ c r (stageGauge n) i j) (ar n i)
      (fun k x => (r i.2 / r j.2) • ar n j k (back j (chart i x)))
  exact the_same_actual_stored_stages_reach_their_already_selected_polar_bundle.{u}
    ν ell I O c r Kphys stageGauge Kex G H DL D hbase η Pm Sm Wp
    hKphys hr hId hMul hChart hKex hExhausted hCocycle hMaps hBaseCont hBaseRead hEquivar
    hη hηSmooth hPos hOrbitC hWp hOrbitWp hWpΩ hPm hPmProj hPmCont hQmSmooth hQmClose hDeckPolar

open OriginalSelectedStageProjectionsKeepTheirActualClassicalConvergence
  (the_same_actual_selected_stage_projections_keep_their_physical_classical_first_jets)
open OriginalPhysicalStageJetsKeepTheirActualOperatorNorm
  (the_actual_physical_matrix_jets_read_the_same_operator_norm
    the_actual_stage_projection_read_keeps_its_same_native_operator_bound)
open OriginalStagePolarTransportKeepsItsActualUniformFirstJets
  (the_actual_stage_polars_keep_their_same_first_jets_in_the_fixed_target
    the_actual_stage_target_frame_matrix_keeps_its_same_uniform_first_jets)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet)
open OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
  (the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer)
open OriginalColumnApproximantsReachTheirActualWeakPolarFrames
  (the_actual_native_projection_defect_controls_its_polar_test)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (the_actual_finite_frame_is_its_block_column)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (the_actual_weighted_cutoff_columns_keep_the_quaternionic_action)
open private continuous_actual_overlap_row restrict_entrywise_first_jets
  same_smooth_target_in_operator_norm EntrywiseFrameColumn same_rectangular_frame_column_jet
  native_projection_operator_bound same_polar_frame_transition_is_special same_stage_frame_transition from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualPhysicalFirstJets

open scoped Matrix.Norms.L2Operator in
theorem the_same_actual_stored_coulomb_atlas_and_stages_keep_their_physical_first_jets_with_literal_deck :
    ExpectedActualStoredCoulombAtlasAndStagesKeepTheirSamePhysicalFirstJetsWithLiteralDeck.{u} := by
  intro ν ell _ I _ _ S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
    E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t U μU Lchart ψ centered Aphys u a J
    hK hW₀ hU hW₀K hKinner hP hPW₀ hKphys hPhysCover hTrace
    hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStages hχ hχC hχW₀ hχP
    hS hx₀ hz hρ hNormal hr hDeck hGauge hAmax hJmax hA hJ ht hβ hEnergy
  have hOriginal :=
    the_same_actual_stored_coulomb_atlas_and_its_stages_have_one_actual_native_bundle_with_literal_deck.{u}
      ν ell I S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
      E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t
      hK hW₀ hU hW₀K hKinner hP hPW₀ hKphys hPhysCover hTrace
      hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStages hχ hχC hχW₀ hχP
      hS hx₀ hz hρ hNormal hr hDeck hGauge hAmax hJmax hA hJ ht hβ hEnergy
  rcases hOriginal with ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hAtlas⟩
  rcases hAtlas with ⟨hq, hL, hε, hMS, ht',
    hσ, hNativeSeq, hEnergy', hImage, hSpatial, hLift, hId, hMul, hChart, hRelative, hKex,
    hExhausted, hCocycle, hNativeDeck, hMaps, hBaseCont, hBaseRead, hEquivar, hBaseJet, hCutoff⟩
  rcases hCutoff with ⟨η, Pm, Sm, Wp, hη, hηSmooth, hPos, hOrbitC, hOrbitSub, hWp, hOrbitWp,
    hWpΩ, hWpInv, hPm, hPmProj, hPmCont, hSm, hQmSmooth, hQmClose, hSmall,
    hRCont, hDeckPolar, hPolar, hOriginFrames⟩
  rcases hOriginFrames with ⟨n, z₀, j₀, U₀, Ωn, hOnUnion, hKn, hOnWp,
    hSeed, hNativeFrames, hDeckOpen, hDeckMoved, hDeckFrame, h', indexAt, Nn,
    hNativeCocycle, hNativeSmooth, hNativeRead, hNativeEquivar, hRealization, hWindows, hOriginStage⟩
  rcases hOriginStage with ⟨hΩ, hCover, C, g', r', hC, hCCover, hCoc, hReads, hStageDeck, hUniform,
    hOverlap, hOriginPolar⟩
  rcases hOriginPolar with ⟨Pn, Nt, ρt, hPnCont, hPn, hPnUniform, hρt, hρtLt, hStageBound,
    hVUniform, hTUniform, hVTAdj, hVTDeck, hNative, hNativeOverlap, hNativeMoved,
    hNativeUniform⟩
  refine ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hq, hL, hε, hMS, ht',
    hσ, hNativeSeq, hEnergy', hImage, hSpatial, hLift, hId, hMul, hChart, hRelative, hKex,
    hExhausted, hCocycle, hNativeDeck, hMaps, hBaseCont, hBaseRead, hEquivar, hBaseJet,
    η, Pm, Sm, Wp, hη, hηSmooth, hPos, hOrbitC, hOrbitSub, hWp, hOrbitWp,
    hWpΩ, hWpInv, hPm, hPmProj, hPmCont, hSm, hQmSmooth, hQmClose, hSmall,
    hRCont, hDeckPolar, hPolar, n, z₀, j₀, U₀, Ωn, hOnUnion, hKn, hOnWp,
    hSeed, hNativeFrames, hDeckOpen, hDeckMoved, hDeckFrame, h', indexAt, Nn,
    hNativeCocycle, hNativeSmooth, hNativeRead, hNativeEquivar, hRealization, hWindows,
    hΩ, hCover, C, g', r', hC, hCCover, hCoc, hReads, hStageDeck, hUniform,
    hOverlap, Pn, Nt, ρt, hPnCont, hPn, hPnUniform, hρt, hρtLt, hStageBound,
    hVUniform, hTUniform, hVTAdj, hVTDeck, hNative, hNativeOverlap, hNativeMoved,
    hNativeUniform, ?_⟩
  let τ := actualFiniteDeckLift ν ell
  let chart := orbitStageChart O c r
  let back := orbitStageBack O c r
  let W := orbitStageOverlap O c r
  let V' := fun i => chart i '' U
  let tStage := fun n => (t ∘ q) (s n + N)
  let stageGauge := fun n => u (tStage n)
  let ar := fun n (i : OrbitIndex ν I) =>
    rotatedNativeForm 0 (O i.1).symm (τ i.1) (a (tStage n) i.2)
  let Jr := fun n (i : OrbitIndex ν I) =>
    rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (J (tStage n) i.2)
  let h := fun n => orbitStageRelativeValue O τ c r (stageGauge n)
  let br := fun n (i j : OrbitIndex ν I) k x =>
    (r i.2 / r j.2) • ar n j k (back j (chart i x))
  let Kr := fun n (i j : OrbitIndex ν I) l k x =>
    (r i.2 / r j.2)^2 • Jr n j l k (back j (chart i x))
  let D := fun n i j => overlapRelativeRow (h n i j) (ar n i) (br n i j)
  let Qstage := fun n i j => overlapRelativeSecondRow (h n i j) (ar n i) (br n i j) (Jr n i) (Kr n i j)
  let Astar := fun i : OrbitIndex ν I =>
    rotatedNativeForm 0 (O i.1).symm (τ i.1) (nativeLimitValue basis (L i.2))
  let Jstar := fun i : OrbitIndex ν I =>
    rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (nativeLimitOrderedJet basis (L i.2))
  let Bstar := fun (i j : OrbitIndex ν I) k x =>
    (r i.2 / r j.2) • Astar j k (back j (chart i x))
  let JBstar := fun (i j : OrbitIndex ν I) l k x =>
    (r i.2 / r j.2)^2 • Jstar j l k (back j (chart i x))
  let Alim := fun (i : OrbitIndex ν I) k x => (r i.2)⁻¹ • Astar i k (back i x)
  let Hb := fun i j x => (hbase i j x : Matrix2)
  let Db := fun (i j : OrbitIndex ν I) k x => (r i.2)⁻¹ • DL (i,j) k (back i x)
  let Qb := fun (i j : OrbitIndex ν I) l k x => ((r i.2)⁻¹)^2 •
    overlapRelativeSecondRow (H (i,j)) (Astar i) (Bstar i j) (Jstar i) (JBstar i j) l k (back i x)
  let ψp := orbitCoverCutoff O η
  let Ω := {x : E4 | ∃ i, 0 < ψp i x}
  let K' := orbitSaturation O Kphys
  let Qm := fun x => actualSignProjection (Sm x)
  let R := fun x => actualPolarComparison (Pm x) (Qm x)
  let V := fun n x => actualPolarComparison (Pn (n + Nt) x) (Pm x)
  let T := fun n x => R x * V n x
  let F := actualColumn ψp hbase
  let Fn := fun n => actualColumn ψp (g' n)
  let Oₙ := fun i : DeckGroup ν × Fin n => O i.1 '' U₀ i.2
  let hB := fun g : DeckGroup ν => deckBlocks (orbitCoverPerm (I := I) g) (fun _ (_ : E4) => τ g) (0 : E4)
  let F₀ := fun i x => actualNormalizedProjectedFrame (Qm x)
    (actualColumn ψp hbase (j₀ i) (z₀ i))
  let Fₙ := fun (i : DeckGroup ν × Fin n) x => hB i.1 * F₀ i.2 ((O i.1⁻¹) x)
  let gNative := fun n i x => (F i x)ᴴ * V n x * Fn (n + Nt) i x
  obtain ⟨_, _, _, _, _, _, _, hCutSupport, hCutSmooth, _, hWeight⟩ :=
    the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer.{u}
      ν I O c r Kphys η hKphys hId hMul hηSmooth hη hPos
  have hChartHere (i : OrbitIndex ν I) :
      V' i = orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) i :=
    hChart i
  have hSupported : SupportedCutoffs V' ψp := by
    intro i
    rw [hChartHere i]
    exact hCutSupport i
  have hOpenChart (i : OrbitIndex ν I) : IsOpen (V' i) := by
    rw [hChartHere i]
    exact (O i.1).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  have hNormalized (n : ℕ) (i j : OrbitIndex ν I) :
      MatrixOverlapJet (W i j) (h n i j) (D n i j) (Qstage n i j) :=
    the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet
      (W i j) (h n i j) (ar n i) (br n i j) (Jr n i) (Kr n i j) (hRelative n i j)
  have hLimit (i j : OrbitIndex ν I) :
      ContinuousOn (Hb i j) (V' i ∩ V' j) ∧
      (∀ k, ContinuousOn (Db i j k) (V' i ∩ V' j)) ∧
      MatrixOverlapJet (V' i ∩ V' j) (Hb i j) (Db i j) (Qb i j) := by
    obtain ⟨hAlim, hRow, hJet, _⟩ := hBaseJet i j
    refine ⟨hBaseCont i j, ?_, hJet⟩
    intro k
    exact (continuous_actual_overlap_row k (hBaseCont i j) (hAlim k).1 (hAlim k).2).congr (hRow k)
  obtain ⟨_, hClassical⟩ :=
    the_same_actual_selected_stage_projections_keep_their_physical_classical_first_jets
      ν ell I O c r η stageGauge g' r' hbase D Qstage DL Qb Pn Pm
      hr hΩ hSupported (fun i => (hCutSmooth i).1) hNormalized hReads hLimit hUniform hPn hPm
  have hStageProjection := the_actual_stage_projection_read_keeps_its_same_native_operator_bound
    (OrbitIndex ν I) Ω V' ψp g' Pn hΩ hCover hOpenChart (fun i => (hCutSmooth i).1)
    hSupported (fun _ hx => hx) hCoc (fun n i j => (hReads n i j).1) hPn
  have hSmoothQm := same_smooth_target_in_operator_norm Wp Qm hWp hQmSmooth
  intro i j Kc Uc k kn hKc hSub
  have hOpenUc : IsOpen Uc := (hWp.inter (hOpenChart i)).inter (hNativeFrames j).1
  have hKUc : Kc ⊆ Uc := by
    intro x hx
    obtain ⟨hxK', hxi, hxj⟩ := hSub hx
    exact ⟨⟨hOrbitWp hxK', hxi⟩, hxj⟩
  have hUcΩV : Uc ⊆ Ω ∩ V' i := fun _ hx => ⟨hWpΩ hx.1.1, hx.1.2⟩
  obtain ⟨hFc, hFnc, hPmc, hPnc, _, hStageUniform⟩ := hClassical i
  obtain ⟨hFu, hFDu, hPu, hPDu⟩ := hStageUniform Kc hKc (hKUc.trans hUcΩV)
  obtain ⟨⟨hPmOp, hPnOp, hPuOp, hPDuOp⟩, _⟩ :=
    the_actual_physical_matrix_jets_read_the_same_operator_norm
      (OrbitIndex ν I × Fin 2) (OrbitIndex ν I × Fin 2) Uc Kc Pn Pm hOpenUc hKUc
      ⟨restrict_entrywise_first_jets hPmc hUcΩV,
        fun n => restrict_entrywise_first_jets (hPnc n) hUcΩV, hPu, hPDu⟩
  let Fentry : E4 → EntrywiseFrameColumn (OrbitIndex ν I) := F i
  let Fnentry : ℕ → E4 → EntrywiseFrameColumn (OrbitIndex ν I) := fun n => Fn n i
  change ContDiffOn ℝ 1 Fentry (Ω ∩ V' i) at hFc
  change (∀ n, ContDiffOn ℝ 1 (Fnentry n) (Ω ∩ V' i)) at hFnc
  obtain ⟨hFOp, hFnOp, hFuOp, hFDuOp⟩ :=
    same_rectangular_frame_column_jet hOpenUc hKUc Fnentry Fentry
      (hFc.mono hUcΩV) (fun n => (hFnc n).mono hUcΩV) hFu hFDu
  obtain ⟨hDiff, hDR, hVVal, hVDeriv, hTVal, hTDeriv⟩ :=
    the_actual_stage_polars_keep_their_same_first_jets_in_the_fixed_target
      (OrbitIndex ν I) Uc Kc Pn Pm Qm Nt ρt hOpenUc hKc hKUc hρt hρtLt
      hPnOp hPmOp (hSmoothQm.mono fun _ hx => hx.1.1)
      (fun x hx => ⟨hPmProj x (hUcΩV hx).1, (hPolar x hx.1.1).2.2.2.1⟩)
      (fun x hx => by
        have hNativePm := hPmProj x (hUcΩV (hKUc hx)).1
        exact ⟨native_projection_operator_bound (Pm x) hNativePm,
          ((the_actual_native_projection_defect_controls_its_polar_test
            (OrbitIndex ν I) (Pm x) (Qm x) hNativePm).2).trans_lt
            (hQmClose x (hKUc hx).1.1).2⟩)
      (fun n x hx => ⟨(hStageProjection (n + Nt) x (hUcΩV (hKUc hx)).1).2,
        (hStageBound n x (hSub hx).1).2⟩)
      hPuOp hPDuOp
  have hTargetFrame : ContDiffOn ℝ 1 (Fₙ j) Uc :=
    ((hNativeFrames j).2.1.of_le (by simp)).mono (fun _ hx => hx.2)
  obtain ⟨hkVal, hkDeriv⟩ :=
    the_actual_stage_target_frame_matrix_keeps_its_same_uniform_first_jets
      (OrbitIndex ν I) Uc Kc (fun n => Fn n i) (F i) (Fₙ j) T R Nt
      hOpenUc hKc hKUc hFOp hTargetFrame hFnOp
      (fun x hx => ⟨(hDiff x hx).1.differentiableAt (by simp),
        fun n => ((hDiff x hx).2 n).2.differentiableAt (by simp)⟩)
      hDR hFuOp hFDuOp hTVal hTDeriv
  refine ⟨hOpenUc, hDiff, hVVal, hVDeriv, hTVal, hTDeriv, ?_, hkVal, hkDeriv⟩
  intro x hx
  have hxWp : x ∈ Wp := (hKUc hx).1.1
  have hxVi : x ∈ V' i := (hKUc hx).1.2
  have hxΩ : x ∈ Ω := hWpΩ hxWp
  have hF : NativeProjectionFrame (Pm x) (F i x) :=
    ⟨the_actual_finite_frame_is_its_block_column (OrbitIndex ν I) ψp hbase i x (hWeight x hxΩ),
      (hPm i x hxΩ hxVi).symm,
      the_actual_weighted_cutoff_columns_keep_the_quaternionic_action
        (OrbitIndex ν I) ψp hbase i x⟩
  have hSpecial : k x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    same_polar_frame_transition_is_special hF ((hNativeFrames j).2.2 x (hKUc hx).2)
      (hPmProj x hxΩ) (hQmClose x hxWp).1 (hQmClose x hxWp).2
  refine ⟨hSpecial, fun n => ?_⟩
  have hg := hNative n i x (hSub hx).1 hxVi
  have hRead : kn n x = k x * gNative n i x :=
    same_stage_frame_transition hg.2.2.2.2
  exact ⟨hRead.symm ▸ (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem hSpecial hg.1, hRead⟩

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralDeckInItsStageJets
