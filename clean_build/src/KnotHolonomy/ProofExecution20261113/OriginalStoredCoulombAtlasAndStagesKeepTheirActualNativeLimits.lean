import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualPhysicalFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombStagesKeepTheirActualPhysicalContinuousValues
import KnotHolonomy.ProofExecution20261113.OriginalStageGaugeCarriesItsActualNativeConnectionAndCurvatureLimits
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows


noncomputable section
open Set Filter MeasureTheory Matrix TopologicalSpace KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualNativeLimits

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

open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalRelativeGaugeKeepsItsActualOrthogonalJets (actualOrthogonalAffine)

section
open scoped Matrix.Norms.Elementwise

open scoped Matrix.Norms.L2Operator in
private def actualWeakPolarTailWithNativeCurvature {I : Type u} [Fintype I] [DecidableEq I]
    (K W : Set E4) (f : ℕ → E4 → FrameColumn I) (F : E4 → FrameColumn I)
    (DF : Fin 4 → E4 → FrameColumn I) (JF : Fin 4 → Fin 4 → E4 → FrameColumn I)
    (P Q : E4 → AmbientMatrix I) (G₀ : E4 → FrameColumn I)
    (Alim : Fin 4 → E4 → V) (Jlim : Fin 4 → Fin 4 → E4 → V) : Prop :=
  let p := fun n x => f n x * (f n x)ᴴ
  let DP := fun i x => DF i x * (F x)ᴴ + F x * (DF i x)ᴴ
  let JP := fun j i x =>
    JF j i x * (F x)ᴴ + DF i x * (DF j x)ᴴ + DF j x * (DF i x)ᴴ + F x * (JF j i x)ᴴ
  let a := fun x => (P x, Q x)
  let g := fun pq : AmbientMatrix I × AmbientMatrix I => actualPolarComparison pq.1 pq.2
  let V := fun x => actualPolarComparison (P x) (Q x)
  let DV := chainFirst g a (fun i x => (DP i x, derivativeRow Q i x))
  let JV := chainSecond g a (fun i x => (DP i x, derivativeRow Q i x))
    (fun j i x => (JP j i x, derivativeRow (derivativeRow Q i) j x))
  let G := fun x => V x * F x
  let DG := fun i x => DV i x * F x + V x * DF i x
  let JG := fun j i x => JV j i x * F x + DV i x * DF j x + DV j x * DF i x + V x * JF j i x
  (∀ x ∈ K, P x = F x * (F x)ᴴ ∧ (F x)ᴴ * F x = 1 ∧
    IsNativeProjection (P x) ∧ IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1) ∧
  ∃ (N : ℕ) (C : Set (AmbientMatrix I × AmbientMatrix I)),
    IsCompact C ∧ (∀ y ∈ C, ‖actualPolarTest y.1 y.2‖ < 1) ∧
    MapsTo a K C ∧ (∀ n, MapsTo (fun x => (p (n + N) x, Q x)) K C) ∧
    SmoothSecondApproximation W (fun n x => p (n + N) x) P DP JP ∧
    SmoothSecondApproximation W (fun n x => actualPolarComparison (p (n + N) x) (Q x)) V DV JV ∧
    WeakSecondJet W V DV JV ∧
    SmoothSecondApproximation W
      (fun n x => actualPolarComparison (p (n + N) x) (Q x) * f (n + N) x) G DG JG ∧
    WeakSecondJet W G DG JG ∧ ContinuousOn G K ∧
    (∀ n, ContinuousOn
      (fun x => actualPolarComparison (p (n + N) x) (Q x) * f (n + N) x) K) ∧
    (∀ x ∈ W, NativeProjectionFrame (P x) (F x) ∧
      NativeProjectionFrame (Q x) (G₀ x) ∧ NativeProjectionFrame (Q x) (G x)) ∧
    (∀ x ∈ W, (G x)ᴴ * G x = 1 ∧ G x * (G x)ᴴ = Q x ∧ (V x)ᴴ * G x = F x) ∧
    ∃ (a : ℕ → Fin 4 → E4 → Matrix2) (k : E4 → SU2),
      let μW := (volume : Measure E4).restrict W
      let Aₘ := fun i x => matrixRead (Alim i x)
      let Jₘ := fun l i x => matrixRead (Jlim l i x)
      let h := fun x => (k x : Matrix2)
      let G₁ := polarGaugeFirst G₀ G DG
      let G₂ := polarGaugeSecond G₀ G DG JG
      let B := nativeWeakGaugeValue h Aₘ G₁
      let L := nativeWeakGaugeJet h Aₘ G₁ Jₘ G₂
      (∀ n i, ContDiff ℝ ∞ (a n i) ∧ HasCompactSupport (a n i)) ∧
      (∀ i, ContinuousOn (Aₘ i) K ∧ TendstoUniformlyOn (fun n => a n i) (Aₘ i) atTop K ∧
        SmoothFirstApproximation W (fun n => a n i) (Aₘ i) (fun j => Jₘ j i)) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K → ∀ i, ‖a n i x‖ ≤ M ∧ ‖Aₘ i x‖ ≤ M) ∧
      (∀ x ∈ W, h x = polarGaugeValue G₀ G x ∧ G₀ x * h x = G x) ∧
      (∀ i x, x ∈ W → derivativeRow h i x = G₁ i x) ∧ ContDiffOn ℝ 1 h W ∧
      WeakSecondJet W h G₁ G₂ ∧
      (∀ᵐ x ∂μW, ∀ i j, G₂ i j x = G₂ j i x) ∧
      (∀ i, WeakFirstJet W (B i) (fun j => L j i)) ∧
      (∀ i x, x ∈ W → B i x * h x = h x * Aₘ i x - G₁ i x) ∧
      (∀ᵐ x ∂μW, ∀ i j, nativeMatrixCurvature B L i j x =
        h x * nativeMatrixCurvature Aₘ Jₘ i j x * (h x)ᴴ) ∧
      ∀ d : Fin 4 → Fin 4 → E4 → ℝ, ∀ᵐ x ∂μW,
        (∑ i, ∑ j, d i j x • nativeMatrixCurvature B L i j x) =
          h x * (∑ i, ∑ j, d i j x • nativeMatrixCurvature Aₘ Jₘ i j x) * (h x)ᴴ

def ExpectedActualStoredCoulombAtlasAndStagesKeepTheirSameNativeLimits : Prop :=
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
                            (MapsTo nativeCoordinate Wc P →
                              (∀ n l a, MemLp (Fc n l a) 2 μc) ∧
                              (∀ l a, MemLp (nativeMatrixCurvature Bl Jc l a) 2 μc) ∧
                              ∀ l a, Tendsto (fun n => eLpNorm
                                (fun x => Fc n l a x - nativeMatrixCurvature Bl Jc l a x) 2 μc)
                                atTop (𝓝 0)))

end

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (curvatureRow the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalStoredCoulombAtlasAndStagesKeepTheirActualPhysicalFirstJets
  (the_same_actual_stored_coulomb_atlas_and_stages_keep_their_physical_first_jets)
open OriginalStoredCoulombStagesKeepTheirActualPhysicalContinuousValues
  (the_actual_stored_orbit_stage_reps_keep_their_original_physical_rows)
open OriginalStageGaugeCarriesItsActualNativeConnectionAndCurvatureLimits
  (the_actual_stage_native_gauge_values_keep_their_same_physical_uniform_limit
    the_actual_stage_native_curvature_conjugates_keep_their_same_strong_two_limit)
open OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows
  (the_actual_affine_orbit_curvature_uses_its_same_ordered_physical_rows
    the_actual_physical_orbit_curvature_keeps_its_same_strong_two_matrix_rows)
open OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
  (the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (the_actual_finite_cutoffs_normalize_on_their_same_cover)
open private matrixReadLinear from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows
open scoped Matrix.Norms.L2Operator

set_option Elab.async false
set_option maxRecDepth 4096

private theorem weak_first_jet_congr_value {W : Set E4} {a b : E4 → Matrix2}
    {J : Fin 4 → E4 → Matrix2} (hW : MeasurableSet W) (h : EqOn a b W)
    (hJet : WeakFirstJet W a J) : WeakFirstJet W b J := by
  have hEq : a =ᵐ[(volume : Measure E4).restrict W] b := (ae_restrict_mem hW).mono h
  rcases hJet with ⟨hValue, hRows⟩
  refine ⟨(memLp_congr_ae hEq).mp hValue, fun i => ⟨(hRows i).1, ?_⟩⟩
  intro φ hφ hSupport hInside
  have hTest := (hRows i).2 φ hφ hSupport hInside
  have hRead := hEq.mono fun x hx => congrArg (fun v =>
    OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets.direction φ i x • v) hx
  exact ⟨hTest.1, hTest.2.1.congr hRead, hTest.2.2.trans (congrArg Neg.neg (integral_congr_ae hRead))⟩

private theorem same_window_weak_gauge {I : Type u} [Fintype I] [DecidableEq I]
    {K W : Set E4} {f : ℕ → E4 → FrameColumn I} {F : E4 → FrameColumn I}
    {DF : Fin 4 → E4 → FrameColumn I} {JF : Fin 4 → Fin 4 → E4 → FrameColumn I}
    {P Q : E4 → AmbientMatrix I} {G₀ : E4 → FrameColumn I}
    {A : Fin 4 → E4 → V} {J : Fin 4 → Fin 4 → E4 → V} (hW : IsOpen W)
    (hTail : actualWeakPolarTailWithNativeCurvature K W f F DF JF P Q G₀ A J) :
    let κ := fun x => (G₀ x)ᴴ * (actualPolarComparison (P x) (Q x) * F x)
    let Aₘ := fun i x => matrixRead (A i x)
    let Jₘ := fun j i x => matrixRead (J j i x)
    let B := nativeWeakGaugeValue κ Aₘ (derivativeRow κ)
    ContDiffOn ℝ 1 κ W ∧ ∃ Jc : Fin 4 → Fin 4 → E4 → Matrix2,
      (∀ i, WeakFirstJet W (B i) (fun j => Jc j i)) ∧
      ∀ᵐ x ∂((volume : Measure E4).restrict W), ∀ i j,
        nativeMatrixCurvature B Jc i j x = κ x * nativeMatrixCurvature Aₘ Jₘ i j x * (κ x)ᴴ := by
  intro κ Aₘ Jₘ B
  rcases hTail with ⟨_, N, C, hStage⟩
  rcases hStage with ⟨_, _, _, _, _, _, _, _, _, _, _, hFrame, hAdjoint, hGauge⟩
  rcases hGauge with ⟨a, h, _, _, _, hValue, hDeriv, hSmooth, _, _, hJet, _, hCurv, _⟩
  have hEq : EqOn κ (fun x => (h x : Matrix2)) W := fun _ hx => (hValue _ hx).1.symm
  have hEqDeriv (i : Fin 4) (x : E4) (hx : x ∈ W) :
      derivativeRow κ i x = derivativeRow (fun y => (h y : Matrix2)) i x := by
    have hGerm : κ =ᶠ[𝓝 x] (fun y => (h y : Matrix2)) :=
      Filter.Eventually.mono (hW.mem_nhds hx) (fun _ hy => hEq hy)
    exact DFunLike.congr_fun (hGerm.fderiv_eq (𝕜 := ℝ)) (S4StereographicMetric.basis i)
  let D := fun i x => polarGaugeFirst G₀
    (fun y => actualPolarComparison (P y) (Q y) * F y)
    (fun i x =>
      chainFirst (fun pq : AmbientMatrix I × AmbientMatrix I => actualPolarComparison pq.1 pq.2)
        (fun y => (P y, Q y))
        (fun i y => (DF i y * (F y)ᴴ + F y * (DF i y)ᴴ, derivativeRow Q i y)) i x * F x +
      actualPolarComparison (P x) (Q x) * DF i x) i x
  let Bₕ := nativeWeakGaugeValue (fun x => (h x : Matrix2)) Aₘ D
  have hb (i : Fin 4) : EqOn (Bₕ i) (B i) W := by
    intro x hx
    change ((h x : Matrix2) * Aₘ i x - D i x) * (h x : Matrix2)ᴴ =
      (κ x * Aₘ i x - derivativeRow κ i x) * (κ x)ᴴ
    rw [hEq hx, hEqDeriv i x hx, hDeriv i x hx]
  refine ⟨hSmooth.congr (fun x hx => hEq hx), ⟨_, fun i => weak_first_jet_congr_value hW.measurableSet (hb i) (hJet i), ?_⟩⟩
  filter_upwards [ae_restrict_mem hW.measurableSet, hCurv] with x hx h i j
  specialize h i j
  change _ = κ x * nativeMatrixCurvature Aₘ Jₘ i j x * (κ x)ᴴ
  rw [hEq hx, ← h]
  unfold nativeMatrixCurvature
  rw [← hb i hx, ← hb j hx]

private theorem continuous_on_actual_stage_column {I : Type u} [Fintype I]
    (O : I → Set E4) (η : I → E4 → ℝ) (h : I → I → E4 → SU2)
    (Ω : Set E4) (i : I) (hO : ∀ i, IsOpen (O i))
    (hSupport : ∀ p, tsupport (actualWeight η p) ⊆ O p)
    (hWeight : ∀ p, ContinuousOn (actualWeight η p) Ω)
    (hCont : ∀ p, ContinuousOn (fun x => (h p i x : Matrix2)) (O p ∩ O i)) :
    ContinuousOn (actualColumn η h i) (Ω ∩ O i) := by
  apply continuousOn_pi.mpr
  intro p
  apply continuousOn_pi.mpr
  intro j x hx
  by_cases hp : x ∈ O p.1
  · have hLocal := (hCont p.1).continuousAt (((hO p.1).inter (hO i)).mem_nhds ⟨hp, hx.2⟩)
    have hEntry := ((continuous_apply j).comp (continuous_apply p.2)).continuousAt.comp hLocal
    exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hWeight p.1 x hx.1).mono inter_subset_left)).mul hEntry.continuousWithinAt
  · have hxSupport : x ∉ tsupport (actualWeight η p.1) := fun hx => hp (hSupport p.1 hx)
    have hZero : (fun x => actualColumn η h i x p j) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [(isClosed_tsupport (actualWeight η p.1)).isOpen_compl.mem_nhds hxSupport] with y hy
      have hyZero : actualWeight η p.1 y = 0 := by
        by_contra hn
        exact hy (subset_tsupport _ hn)
      simp [actualColumn, hyZero]
    exact (continuousAt_const.congr hZero.symm).continuousWithinAt

private theorem continuous_on_matrix_mul {I J K : Type*} [Fintype J]
    {S : Set E4} {f : E4 → Matrix I J ℂ} {g : E4 → Matrix J K ℂ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => f x * g x) S := by
  let mul : Matrix I J ℂ × Matrix J K ℂ → Matrix I K ℂ := fun p => p.1 * p.2
  have hMul : Continuous mul := continuous_fst.matrix_mul continuous_snd
  exact hMul.comp_continuousOn (hf.prodMk hg)

private theorem exact_physical_curvature_limit {K E P W : Set E4} {m : ℕ}
    (basis : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit K m) (π : ℕ → ℕ)
    (z : E4) (r : ℝ) (R : E4 ≃ₗᵢ[ℝ] E4) (τ : SU2)
    (hLimit : NativeCoulombLimitOf E P basis s L) (hπ : Tendsto π atTop atTop)
    (hr : 0 < r) (hW : IsOpen W) :
    let back := fun x : E4 => r⁻¹ • (x - z)
    let coordinate := actualOrthogonalAffine 0 R ∘ back
    let μW := (volume : Measure E4).restrict W
    let A := nativeLimitValue basis L
    let J := nativeLimitOrderedJet basis L
    let Aₘ := fun i x => matrixRead (r⁻¹ • rotatedNativeForm 0 R τ A i (back x))
    let Jₘ := fun j i x => matrixRead ((r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ J j i (back x))
    let F := fun n i j x => matrixRead ((r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ
      (fun a b y => stageCurvature (s (π n)) y a b) i j (back x))
    MapsTo coordinate W P →
      (∀ n i j, MemLp (F n i j) 2 μW) ∧
      (∀ i j, MemLp (nativeMatrixCurvature Aₘ Jₘ i j) 2 μW) ∧
      ∀ i j, Tendsto (fun n => eLpNorm
        (fun x => F n i j x - nativeMatrixCurvature Aₘ Jₘ i j x) 2 μW) atTop (𝓝 0) := by
  intro back coordinate μW A J Aₘ Jₘ F hMaps
  let G := fun i j x => curvatureRow (fun a => A a x) (fun a b => J a b x) i j
  let μP := (volume : Measure E4).restrict P
  let μimage := (volume : Measure E4).restrict (coordinate '' W)
  have hMeasure : μimage ≤ μP := Measure.restrict_mono (image_subset_iff.mpr hMaps) le_rfl
  obtain ⟨hStage, hG, hConv, _⟩ := hLimit.2.2.2.2.2.2
  have hStage' (n : ℕ) (i j : Fin 4) :
      MemLp (fun x => stageCurvature (s (π n)) x i j) 2 μimage :=
    (hStage (π n) i j).mono_measure hMeasure
  have hG' (i j : Fin 4) : MemLp (G i j) 2 μimage := (hG i j).mono_measure hMeasure
  have hConv' (i j : Fin 4) : Tendsto (fun n => eLpNorm
      (fun x => stageCurvature (s (π n)) x i j - G i j x) 2 μimage) atTop (𝓝 0) := by
    have hLarge : Tendsto (fun n => eLpNorm
      (fun x => stageCurvature (s (π n)) x i j - G i j x) 2 μP) atTop (𝓝 0) :=
      (hConv i j).comp hπ
    exact tendsto_const_nhds.squeeze hLarge (fun _ => bot_le)
      (fun _ => eLpNorm_mono_measure _ hMeasure)
  let Gphysical := fun i j x => matrixRead ((r⁻¹)^2 •
    rotatedNativeOrderedJet 0 R τ G i j (back x))
  have hMatch (i j : Fin 4) : Gphysical i j = nativeMatrixCurvature Aₘ Jₘ i j := by
    funext x
    have hPhysical := the_actual_affine_orbit_curvature_uses_its_same_ordered_physical_rows
      z r R τ A J x i j
    change matrixRead ((r⁻¹)^2 • rotatedNativeOrderedJet 0 R τ G i j (back x)) = _
    rw [← hPhysical]
    obtain ⟨_, hSub, hAdd, hBracket, _⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
    simp only [curvatureRow, nativeMatrixCurvature, Aₘ, Jₘ, back, hAdd, hSub, hBracket]
  obtain ⟨hF, hGphysical, hPhysical⟩ :=
    the_actual_physical_orbit_curvature_keeps_its_same_strong_two_matrix_rows
      z r R τ W (fun n i j x => stageCurvature (s (π n)) x i j) G
      hr hW.measurableSet hStage' hG' hConv'
  refine ⟨hF, fun i j => ?_, fun i j => ?_⟩
  · rw [← hMatch]
    exact hGphysical i j
  · rw [← hMatch]
    exact hPhysical i j

open private EntryMatrix OperatorMatrix matrixNormEquiv from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageJetsKeepTheirActualOperatorNorm

private theorem same_curvature_rows_in_entrywise_norm {μ : Measure E4}
    {f : ℕ → E4 → Matrix2} {g : E4 → Matrix2}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0)) :
    open scoped Matrix.Norms.Elementwise in
    (∀ n, MemLp (f n) 2 μ) ∧ MemLp g 2 μ ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - g x) 2 μ) atTop (𝓝 0) := by
  let C : OperatorMatrix (Fin 2) (Fin 2) →L[ℝ] EntryMatrix (Fin 2) (Fin 2) :=
    (matrixNormEquiv (Fin 2) (Fin 2)).symm.toContinuousLinearMap
  change (∀ n, MemLp (fun x => C (f n x)) 2 μ) ∧ MemLp (fun x => C (g x)) 2 μ ∧
    Tendsto (fun n => eLpNorm (fun x => C (f n x) - C (g x)) 2 μ) atTop (𝓝 0)
  refine ⟨fun n => C.comp_memLp' (hf n), C.comp_memLp' hg, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top : _ ∨ ENNReal.ofReal ‖C‖ ≠ ⊤))
    (fun _ => zero_le) ?_
  intro n
  change eLpNorm (fun x => C (f n x) - C (g x)) 2 μ ≤
    ENNReal.ofReal ‖C‖ * eLpNorm (fun x => f n x - g x) 2 μ
  rw [show (fun x => C (f n x) - C (g x)) = C ∘ (fun x => f n x - g x) by
    funext x
    exact (C.map_sub _ _).symm]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (C.comp_memLp' ((hf n).sub hg)).aestronglyMeasurable
    (Eventually.of_forall fun x => C.le_opNorm (f n x - g x)) 2

theorem the_same_actual_stored_coulomb_atlas_and_stages_keep_their_native_limits :
    ExpectedActualStoredCoulombAtlasAndStagesKeepTheirSameNativeLimits.{u} := by
  intro ν ell _ I _ _ S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
    E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t U μU Lchart ψ centered Aphys u a J
    hK hW₀ hU hW₀K hKinner hP hPW₀ hKphys hPhysCover hTrace
    hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStages hχ hχC hχW₀ hχP
    hS hx₀ hz hρ hNormal hr hDeck hGauge hAmax hJmax hA hJ ht hβ hEnergy
  have hOriginal :=
    the_same_actual_stored_coulomb_atlas_and_stages_keep_their_physical_first_jets.{u}
      ν ell I S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
      E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t
      hK hW₀ hU hW₀K hKinner hP hPW₀ hKphys hPhysCover hTrace
      hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStages hχ hχC hχW₀ hχP
      hS hx₀ hz hρ hNormal hr hDeck hGauge hAmax hJmax hA hJ ht hβ hEnergy
  rcases hOriginal with ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hAtlas⟩
  rcases hAtlas with ⟨hq, hL, hε, hMS, ht',
    hσ, hNativeSeq, hEnergy', hImage, hId, hMul, hChart, hRelative, hKex,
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
  refine ⟨hq, hL, hε, hMS, ht', hσ, hNativeSeq, hEnergy', hImage, hId, hMul, hChart,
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
  refine ⟨hAcRaw, hB, Jc, hJet, hCovariance, ?_⟩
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

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasAndStagesKeepTheirActualNativeLimits
