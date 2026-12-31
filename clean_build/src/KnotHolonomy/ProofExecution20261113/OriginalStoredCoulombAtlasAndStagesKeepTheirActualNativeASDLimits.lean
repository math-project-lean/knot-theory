import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualNativeLimits
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalContinuousValues
import KnotHolonomy.ProofExecution20261113.OriginalStageGaugeCarriesItsActualNativeConnectionAndCurvatureLimits
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows
import KnotHolonomy.ProofExecution20261113.OriginalDeckOrbitCurvatureKeepsItsActualEuclideanASD
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralDeckInItsStageJets

noncomputable section
open Set Filter MeasureTheory Matrix TopologicalSpace KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualNativeASDLimits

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

open KnotHolonomy.FullContracts20261013.ASDSectors (NativeSU2Bundle)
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

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (actualOrthogonalAffine)

section
open scoped Matrix.Norms.Elementwise

open private actualWeakPolarTailWithNativeCurvature from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualNativeLimits

def ExpectedActualStoredCoulombAtlasAndStagesKeepTheirSameNativeASDLimits : Prop :=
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
                          (fun x => fderiv ℝ k x) atTop Kc ∧
                        ∀ (Wc : Set E4), IsOpen Wc → Wc ⊆ Kc →
                          let π := fun n => σ (n + Nt)
                          let μc := (volume : Measure E4).restrict Wc
                          let nativeCoordinate := fun x => actualOrthogonalAffine 0 (O i.1).symm (back i x)
                          let arep := fun (n : ℕ) (l : Fin 4) (x : E4) =>
                            recoverNativeColorValue basis (fun q y =>
                              @dite ℝ (y ∈ K) (Classical.propDecidable (y ∈ K))
                                (fun hy => (L i.2).reps (π n) q l ⟨y, hy⟩) (fun _ => 0)) x
                          let Ac := fun n l x => matrixRead ((r i.2)⁻¹ •
                            rotatedNativeForm 0 (O i.1).symm (τ i.1) (arep n) l (back i x))
                          let Araw := fun n l x => matrixRead ((r i.2)⁻¹ •
                            rotatedNativeForm 0 (O i.1).symm (τ i.1) (a (t₀ (π n)) i.2) l (back i x))
                          let Aₘ := fun l x => matrixRead (Alim i l x)
                          let Jₘ := fun l k x => matrixRead (Jlim i l k x)
                          let Bn := fun n => nativeWeakGaugeValue (kn n) (Ac n) (derivativeRow (kn n))
                          let Bl := nativeWeakGaugeValue k Aₘ (derivativeRow k)
                          let Fraw := fun n l k x => matrixRead (((r i.2)⁻¹)^2 •
                            rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1)
                              (fun p q y => stageCurvature (stage i.2 (t₀ (π n))) y p q)
                              l k (back i x))
                          let Fc := fun n l a x => kn n x * Fraw n l a x * (kn n x)ᴴ
                          (∀ n l, Ac n l =ᵐ[μc] Araw n l) ∧
                          (∀ l, ContinuousOn (Bl l) Kc ∧
                            TendstoUniformlyOn (fun n => Bn n l) (Bl l) atTop Kc) ∧
                          ∃ Jc : Fin 4 → Fin 4 → E4 → Matrix2,
                            (∀ l, WeakFirstJet Wc (Bl l) (fun a => Jc a l)) ∧
                            (∀ᵐ x ∂μc, ∀ l a, nativeMatrixCurvature Bl Jc l a x =
                              k x * nativeMatrixCurvature Aₘ Jₘ l a x * (k x)ᴴ) ∧
                            (∀ᵐ x ∂μc, ∀ p,
                              nativeMatrixCurvature Bl Jc (ASDGeometry.pairFirst p) (ASDGeometry.pairSecond p) x +
                                nativeMatrixCurvature Bl Jc
                                  (ASDGeometry.pairFirst (ASDGeometry.complementaryPair p))
                                  (ASDGeometry.pairSecond (ASDGeometry.complementaryPair p)) x = 0) ∧
                            (MapsTo nativeCoordinate Wc P →
                              (∀ n l a, MemLp (Fc n l a) 2 μc) ∧
                              (∀ l a, MemLp (nativeMatrixCurvature Bl Jc l a) 2 μc) ∧
                              ∀ l a, Tendsto (fun n => eLpNorm
                                (fun x => Fc n l a x - nativeMatrixCurvature Bl Jc l a x) 2 μc)
                                atTop (𝓝 0)))

end

open OriginalStoredCoulombStagesKeepTheirActualPhysicalContinuousValues
  (the_actual_stored_orbit_stage_reps_keep_their_original_physical_rows)
open OriginalStageGaugeCarriesItsActualNativeConnectionAndCurvatureLimits
  (the_actual_stage_native_gauge_values_keep_their_same_physical_uniform_limit
    the_actual_stage_native_curvature_conjugates_keep_their_same_strong_two_limit)
open OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
  (the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (the_actual_finite_cutoffs_normalize_on_their_same_cover)
open private matrixReadLinear from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows
open private same_window_weak_gauge continuous_on_actual_stage_column continuous_on_matrix_mul
  exact_physical_curvature_limit same_curvature_rows_in_entrywise_norm from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualNativeLimits
open scoped Matrix.Norms.L2Operator

set_option Elab.async false
set_option maxRecDepth 4096

open OriginalDeckOrbitCurvatureKeepsItsActualEuclideanASD (the_actual_physical_native_conjugacy_keeps_its_same_euclidean_asd_rows)
open OriginalStoredCoulombAtlasKeepsItsLiteralDeckInItsStageJets (the_same_actual_stored_coulomb_atlas_and_stages_keep_their_physical_first_jets_with_literal_deck)

theorem the_same_actual_stored_coulomb_atlas_and_stages_keep_their_actual_native_asd_limits :
    ExpectedActualStoredCoulombAtlasAndStagesKeepTheirSameNativeASDLimits.{u} := by
  intro ν ell _ I _ _ S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
    E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t U μU Lchart ψ centered Aphys u a J
    hK hW₀ hU hW₀K hKinner hP hPW₀ hKphys hPhysCover hTrace
    hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStages hχ hχC hχW₀ hχP
    hS hx₀ hz hρ hNormal hr hDeck hGauge hAmax hJmax hA hJ ht hβ hEnergy
  have hOriginal :=
    the_same_actual_stored_coulomb_atlas_and_stages_keep_their_physical_first_jets_with_literal_deck.{u}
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
    hNativeUniform, hFirstJets⟩
  refine ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, ?_⟩
  refine ⟨hq, hL, hε, hMS, ht', hσ, hNativeSeq, hEnergy', hImage, hSpatial, hLift, hId, hMul, hChart,
    hRelative, hKex, hExhausted, hCocycle, hNativeDeck, hMaps, hBaseCont, hBaseRead,
    hEquivar, hBaseJet, ?_⟩
  refine ⟨η, Pm, Sm, Wp, hη, hηSmooth, hPos, hOrbitC, hOrbitSub, hWp, hOrbitWp,
    hWpΩ, hWpInv, hPm, hPmProj, hPmCont, hSm, hQmSmooth, hQmClose, hSmall,
    hRCont, hDeckPolar, hPolar, ?_⟩
  refine ⟨n, z₀, j₀, U₀, Ωn, hOnUnion, hKn, hOnWp, hSeed, hNativeFrames, hDeckOpen,
    hDeckMoved, hDeckFrame, h', indexAt, Nn, hNativeCocycle, hNativeSmooth, hNativeRead,
    hNativeEquivar, hRealization, hWindows, ?_⟩
  refine ⟨hΩ, hCover, C, g', r', hC, hCCover, hCoc, hReads, hStageDeck, hUniform,
    hOverlap, ?_⟩
  refine ⟨Pn, Nt, ρt, hPnCont, hPn, hPnUniform, hρt, hρtLt, hStageBound,
    hVUniform, hTUniform, hVTAdj, hVTDeck, hNative, hNativeOverlap, hNativeMoved,
    hNativeUniform, ?_⟩
  let t₀ := t ∘ q
  let σ := fun n => s n + N
  let τ := actualFiniteDeckLift ν ell
  let chart := orbitStageChart O c r
  let back := orbitStageBack O c r
  let V' := fun i => chart i '' U
  let Astar := fun i : OrbitIndex ν I =>
    rotatedNativeForm 0 (O i.1).symm (τ i.1) (nativeLimitValue basis (L i.2))
  let Jstar := fun i : OrbitIndex ν I =>
    rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (nativeLimitOrderedJet basis (L i.2))
  let Alim := fun (i : OrbitIndex ν I) k x => (r i.2)⁻¹ • Astar i k (back i x)
  let Jlim := fun (i : OrbitIndex ν I) l k x => ((r i.2)⁻¹)^2 • Jstar i l k (back i x)
  let ψp := orbitCoverCutoff O η
  let Ω := {x : E4 | ∃ i, 0 < ψp i x}
  let K' := orbitSaturation O Kphys
  let Qm := fun x => actualSignProjection (Sm x)
  let R := fun x => actualPolarComparison (Pm x) (Qm x)
  let Vp := fun n x => actualPolarComparison (Pn (n + Nt) x) (Pm x)
  let T := fun n x => R x * Vp n x
  let F := actualColumn ψp hbase
  let Fn := fun n => actualColumn ψp (g' n)
  let Oₙ := fun i : DeckGroup ν × Fin n => O i.1 '' U₀ i.2
  let B := fun g : DeckGroup ν => deckBlocks (orbitCoverPerm (I := I) g)
    (fun _ (_ : E4) => τ g) (0 : E4)
  let F₀ := fun i x => actualNormalizedProjectedFrame (Qm x)
    (actualColumn ψp hbase (j₀ i) (z₀ i))
  let Fₙ := fun (i : DeckGroup ν × Fin n) x => B i.1 * F₀ i.2 ((O i.1⁻¹) x)
  obtain ⟨_, _, _, _, _, _, _, hCutSupport, hCutSmooth, _, _⟩ :=
    the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer.{u}
      ν I O c r Kphys η hKphys hId hMul hηSmooth hη hPos
  have hSupported : SupportedCutoffs V' ψp := by
    intro i
    rw [show V' i = orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) i from hChart i]
    exact hCutSupport i
  have hOpenChart (i : OrbitIndex ν I) : IsOpen (V' i) := by
    rw [show V' i = orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) i from hChart i]
    exact (O i.1).toHomeomorph.isOpenMap _ Metric.isOpen_ball
  obtain ⟨_, _, _, _, hWeightSupport, hWeightSmooth⟩ :=
    the_actual_finite_cutoffs_normalize_on_their_same_cover (OrbitIndex ν I) V' Ω ψp
      hSupported (fun _ hx => hx)
  intro i j Kc Uc k kn hKc hSub
  obtain ⟨hOpenUc, hDiff, hVpVal, hVpDeriv, hTVal, hTDeriv, hSpecial, hkVal, hkDeriv⟩ :=
    hFirstJets i j Kc hKc hSub
  refine ⟨hOpenUc, ?_⟩
  refine ⟨hDiff, ?_⟩
  refine ⟨hVpVal, ?_⟩
  refine ⟨hVpDeriv, ?_⟩
  refine ⟨hTVal, ?_⟩
  refine ⟨hTDeriv, ?_⟩
  refine ⟨hSpecial, ?_⟩
  refine ⟨hkVal, ?_⟩
  refine ⟨hkDeriv, ?_⟩
  have hKcWp : Kc ⊆ Wp := by
    intro x hx
    apply hOnWp
    rw [hOnUnion]
    exact mem_iUnion.mpr ⟨j, (hSub hx).2.2⟩
  have hKcΩChart : Kc ⊆ Ω ∩ V' i := fun x hx => ⟨hWpΩ (hKcWp hx), (hSub hx).2.1⟩
  have hKnCont (n : ℕ) : ContinuousOn (kn n) Kc := by
    have hTarget : ContinuousOn (Fₙ j) Kc :=
      (hNativeFrames j).2.1.continuousOn.mono (fun _ hx => (hSub hx).2.2)
    have hTransport : ContinuousOn (T n) Kc :=
      fun x hx => ((hDiff x hx).2 n).2.continuousAt.continuousWithinAt
    have hStage : ContinuousOn (Fn (n + Nt) i) Kc :=
      (continuous_on_actual_stage_column V' ψp (g' (n + Nt)) Ω i hOpenChart
        hWeightSupport (fun p => (hWeightSmooth (fun q => (hCutSmooth q).1) p).continuousOn)
        (fun p => (hReads (n + Nt) p i).1)).mono hKcΩChart
    have hTransportStage : ContinuousOn (fun x => T n x * Fn (n + Nt) i x) Kc :=
      continuous_on_matrix_mul hTransport hStage
    have hTargetAdj : ContinuousOn (fun x => (Fₙ j x)ᴴ) Kc :=
      continuous_id.matrix_conjTranspose.comp_continuousOn hTarget
    exact continuous_on_matrix_mul hTargetAdj hTransportStage
  have hWindow (K₁ W₁ : Set E4) (hK₁ : IsCompact K₁) (hK₁sub : K₁ ⊆ V' i ∩ Oₙ j)
      (hW₁ : IsOpen W₁) (hW₁sub : W₁ ⊆ K₁) :
      ContDiffOn ℝ 1 k W₁ ∧ ∃ Jc : Fin 4 → Fin 4 → E4 → Matrix2,
        (∀ l, WeakFirstJet W₁
          (nativeWeakGaugeValue k (fun l x => matrixRead (Alim i l x)) (derivativeRow k) l)
          (fun a => Jc a l)) ∧
        ∀ᵐ x ∂((volume : Measure E4).restrict W₁), ∀ l a,
          nativeMatrixCurvature
              (nativeWeakGaugeValue k (fun l x => matrixRead (Alim i l x)) (derivativeRow k)) Jc l a x =
            k x * nativeMatrixCurvature (fun l x => matrixRead (Alim i l x))
                (fun l a x => matrixRead (Jlim i l a x)) l a x * (k x)ᴴ := by
    obtain ⟨f, _, _, _, _, _, _, _, _, _, hTail⟩ := hWindows i j K₁ W₁ hK₁ hK₁sub hW₁ hW₁sub
    exact same_window_weak_gauge hW₁ hTail
  have hkSmooth (x : E4) (hx : x ∈ Kc) : ContDiffAt ℝ 1 k x := by
    have hOpen : IsOpen (V' i ∩ Oₙ j) := (hOpenChart i).inter (hNativeFrames j).1
    obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen x (hSub hx).2
    let B₁ := Metric.ball x (δ / 2)
    let K₁ := Metric.closedBall x (δ / 2)
    have hB₁ : IsOpen B₁ := Metric.isOpen_ball
    have hxB₁ : x ∈ B₁ := Metric.mem_ball_self (half_pos hδ)
    have hK₁sub : K₁ ⊆ V' i ∩ Oₙ j :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hBall
    exact (hWindow K₁ B₁ (isCompact_closedBall _ _) hK₁sub hB₁ Metric.ball_subset_closedBall).1.contDiffAt
      (hB₁.mem_nhds hxB₁)
  have hkCont : ContinuousOn k Kc := fun x hx =>
    (hkSmooth x hx).continuousAt.continuousWithinAt
  have hDerivativeCont (l : Fin 4) : ContinuousOn (derivativeRow k l) Kc := by
    intro x hx
    exact (((ContinuousLinearMap.apply ℝ Matrix2 (S4StereographicMetric.basis l)).continuous.continuousAt).comp
      ((hkSmooth x hx).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  intro Wc hWc hWKc π μc nativeCoordinate arep Ac Araw Aₘ Jₘ Bn Bl Fraw Fc
  have hπ : Tendsto π atTop atTop := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat Nt)
  have hRows := the_actual_stored_orbit_stage_reps_keep_their_original_physical_rows.{u}
    ν ell I K W₀ P m basis X (fun i => stage i ∘ t₀) L π O c r hK (hU.trans hW₀K)
      hL hπ hr i
  have hAcRaw (n : ℕ) (l : Fin 4) : Ac n l =ᵐ[μc] Araw n l := by
    have hAE := ae_mono (Measure.restrict_mono
      (hWKc.trans fun _ hx => (hSub hx).2.1) le_rfl) ((hRows l).2.1 n).2
    exact Filter.Eventually.mono hAE fun x hx => congrArg matrixRead hx
  have hAlimCont (l : Fin 4) : ContinuousOn (Aₘ l) Kc :=
    matrixReadLinear.continuous.comp_continuousOn ((hRows l).1.mono (fun _ hx => (hSub hx).2.1))
  have hAcUniform (l : Fin 4) : TendstoUniformlyOn (fun n => Ac n l) (Aₘ l) atTop Kc :=
    matrixReadLinear.uniformContinuous.comp_tendstoUniformlyOn
      ((hRows l).2.2.mono (fun _ hx => (hSub hx).2.1))
  have hB := the_actual_stage_native_gauge_values_keep_their_same_physical_uniform_limit
    Kc kn k Ac Aₘ hKc hkCont (fun l => ⟨hAlimCont l, hDerivativeCont l⟩) hkVal hkDeriv hAcUniform
  obtain ⟨_, Jc, hJet, hCovariance⟩ := hWindow Kc Wc hKc (fun _ hx => (hSub hx).2) hWc hWKc
  have hBackMaps : MapsTo (back i) (V' i) U := by
    rintro _ ⟨y, hy, rfl⟩
    change (r i.2)⁻¹ • (O i.1 (c i.2) + r i.2 • y - O i.1 (c i.2)) ∈ U
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hr i.2).ne', one_smul]
    exact hy
  have hRotationBall : MapsTo (actualOrthogonalAffine 0 (O i.1).symm) U U := by
    intro x hx
    simpa only [U, actualOrthogonalAffine, zero_add, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map] using hx
  have hCoordinateK : MapsTo nativeCoordinate Wc K := by
    intro x hx
    exact hW₀K (hU (hRotationBall (hBackMaps (hSub (hWKc hx)).2.1)))
  let d : ℤ := (Multiplicative.toAdd (i.1⁻¹ : DeckGroup ν)).val
  have hd : (d : ZMod ν) = Multiplicative.toAdd (i.1⁻¹ : DeckGroup ν) :=
    (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (Multiplicative.toAdd (i.1⁻¹ : DeckGroup ν)))
  have hRotation (y : E4) : (O i.1).symm y = integerDeck ν d y := by
    calc
      (O i.1).symm y = O i.1⁻¹ y := by
        apply (O i.1).injective
        rw [LinearIsometryEquiv.apply_symm_apply, ← hMul, mul_inv_cancel, hId]
      _ = O (Multiplicative.ofAdd (d : ZMod ν)) y :=
        congrArg (fun e : ZMod ν => O (Multiplicative.ofAdd e) y) hd.symm
      _ = integerDeck ν d y := hSpatial d y
  have hASD := the_actual_physical_native_conjugacy_keeps_its_same_euclidean_asd_rows
    ν d (O i.1 (c i.2)) (r i.2) (O i.1).symm (τ i.1) K Wc
    (nativeLimitValue basis (L i.2)) (nativeLimitOrderedJet basis (L i.2)) k Bl Jc
    (hr i.2) hWc.measurableSet hCoordinateK hRotation (hL i.2).2.2.2.2.2.1 hCovariance
  refine ⟨hAcRaw, hB, Jc, hJet, hCovariance, hASD, ?_⟩
  intro hMapsNative
  obtain ⟨hFraw, hFlim, hStrong⟩ := exact_physical_curvature_limit
    basis (stage i.2 ∘ t₀) (L i.2) π (O i.1 (c i.2)) (r i.2) (O i.1).symm (τ i.1)
    (hL i.2) hπ (hr i.2) hWc hMapsNative
  obtain ⟨hFc, hConj, hConvergence⟩ := the_actual_stage_native_curvature_conjugates_keep_their_same_strong_two_limit
    Kc Wc kn k Fraw (nativeMatrixCurvature Aₘ Jₘ) hKc hWc.measurableSet hWKc hKnCont hkCont hkVal
    hFraw hFlim hStrong
  have hSame (l a : Fin 4) : nativeMatrixCurvature Bl Jc l a =ᵐ[μc]
      fun x => k x * nativeMatrixCurvature Aₘ Jₘ l a x * (k x)ᴴ :=
    hCovariance.mono fun x hx => hx l a
  have hNativeStrong (l a : Fin 4) : Tendsto (fun n => eLpNorm
      (fun x => Fc n l a x - nativeMatrixCurvature Bl Jc l a x) 2 μc) atTop (𝓝 0) := by
    have hNormEq (n : ℕ) : eLpNorm
        (fun x => Fc n l a x - nativeMatrixCurvature Bl Jc l a x) 2 μc =
        eLpNorm (fun x => Fc n l a x - k x * nativeMatrixCurvature Aₘ Jₘ l a x * (k x)ᴴ) 2 μc :=
      eLpNorm_congr_ae ((hSame l a).mono fun x hx => congrArg (fun v => Fc n l a x - v) hx)
    simpa only [hNormEq] using hConvergence l a
  have hEntrywise (l a : Fin 4) := same_curvature_rows_in_entrywise_norm
    (fun n => hFc n l a) ((memLp_congr_ae (hSame l a).symm).mp (hConj l a)) (hNativeStrong l a)
  exact ⟨fun n l a => (hEntrywise l a).1 n, fun l a => (hEntrywise l a).2.1,
    fun l a => (hEntrywise l a).2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualNativeASDLimits
