import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralFundamentalDeck
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOrbitLimitHasItsActualNativeTransitionJet
import KnotHolonomy.ProofExecution20261113.OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualPolarOverlapData
import KnotHolonomy.ProofExecution20261113.OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasBuildsItsActualSmoothNativeBundle

noncomputable section
open Set Filter MeasureTheory Matrix TopologicalSpace KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralPolarBundle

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
open ASDSectors (NativeSU2Bundle)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (FrameColumn actualWeight actualColumn)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (NativeProjectionFrame actualNormalizedProjectedFrame)
open OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
  (NativeRealizationOfProjectionFrames)

def ExpectedActualStoredCoulombAtlasHasItsSamePolarOverlapDataAndLiteralDeck : Prop :=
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
        ∀ x ∈ Wp, (R x)ᴴ * R x = Pm x ∧ R x * (R x)ᴴ = Qm x ∧
          Qm x * R x = R x ∧ R x * Pm x = R x ∧ quaternionicConj (R x) = R x

def ExpectedActualStoredCoulombAtlasBuildsItsSameSmoothNativeBundleWithLiteralDeck : Prop :=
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
              NativeRealizationOfProjectionFrames Ωn Oₙ Qm Fₙ h' indexAt Nn)

open OriginalStoredCoulombAtlasKeepsItsLiteralFundamentalDeck
  (the_actual_stored_coulomb_atlas_has_one_native_orbit_subsequence_with_its_literal_deck)
open OriginalCoulombOrbitLimitHasItsActualNativeTransitionJet
  (the_same_actual_coulomb_orbit_limit_has_its_native_transition_jet)
open OriginalOrbitOverlapLimitsSupplyTheirActualNativeRows
  (the_same_actual_atlas_overlap_limits_supply_both_native_reads_and_ordered_rows)
open OriginalOrbitOverlapWeakJetsReturnToTheirActualBaseGauge
  (the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_relative_formula_scales_its_literal_first_and_second_rows)
open OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
  (the_actual_orbit_cocycle_and_compact_window_give_their_same_smooth_polar_realization)
open private opNorm_smooth_entry opNorm_contDiff_entry from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualPolarOverlapData

theorem the_same_actual_stored_coulomb_atlas_has_its_polar_overlap_data_and_literal_deck :
    ExpectedActualStoredCoulombAtlasHasItsSamePolarOverlapDataAndLiteralDeck.{u} := by
  intro ν ell _ I _ _ S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
    E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t
    U μU Lchart ψ centered Aphys u a J
    hK hOpen hSmall hWK hKI hP hPW hKphys hPhysCover hTrace
    hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStage hχ hχCompact hχSupport hPlateau
    hS hx₀ hz hρ hAxis hr hDeck hStored hAmax hJmax hValueBound hJetBound ht hβ hEnergy
  obtain ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hq, hL,
      hε, hMS, ht', hσ, htσ, hEnergyFinal, hPhysical, hSpatial, hLift, hOne, hMul, hCover,
      hOverlap, hKex, hExhaust, hCocycle, hLaw, hMaps, hContinuous, hRead, hEquivariant⟩ :=
    the_actual_stored_coulomb_atlas_has_one_native_orbit_subsequence_with_its_literal_deck
      ν ell I S K W₀ P x₀ z ρ A c r m basis X tr stage v Ain
      E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t
      hK hOpen hSmall hWK hKI hP hPW hTrace
      hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStage hχ hχCompact hχSupport hPlateau
      hS hx₀ hz hρ hAxis hr hDeck hStored hAmax hJmax hValueBound hJetBound ht hβ hEnergy
  let t₀ := t ∘ q
  let σ := fun n => s n + N
  let stage₀ := fun i => stage i ∘ t₀
  let τ := actualFiniteDeckLift ν ell
  let chart := orbitStageChart O c r
  let back := orbitStageBack O c r
  let W := orbitStageOverlap O c r
  let V' := fun i => chart i '' U
  let Astar := fun i : OrbitIndex ν I =>
    rotatedNativeForm 0 (O i.1).symm (τ i.1) (nativeLimitValue basis (L i.2))
  let Jstar := fun i : OrbitIndex ν I =>
    rotatedNativeOrderedJet 0 (O i.1).symm (τ i.1) (nativeLimitOrderedJet basis (L i.2))
  let Bstar := fun (i j : OrbitIndex ν I) k x =>
    (r i.2 / r j.2) • Astar j k (back j (chart i x))
  let JBstar := fun (i j : OrbitIndex ν I) l k x =>
    (r i.2 / r j.2)^2 • Jstar j l k (back j (chart i x))
  let Alim := fun (i : OrbitIndex ν I) k x => (r i.2)⁻¹ • Astar i k (back i x)
  have hBase := the_same_actual_coulomb_orbit_limit_has_its_native_transition_jet
    ν ell I O c r K W₀ P m basis X stage₀ L σ
    hK hOpen hSmall hWK hL hr hσ hOverlap Kex G H DL hbase hKex hExhaust hRead
  have hNative := the_same_actual_atlas_overlap_limits_supply_both_native_reads_and_ordered_rows
    ν ell I O c r K W₀ P m basis X stage₀ L σ hK hOpen hSmall hWK hL hr hσ
  have hCoverEq : V' = orbitCoverOpen O (fun j => Metric.ball (c j) (r j / 8)) := funext hCover
  have hPolar := the_actual_orbit_cocycle_and_compact_window_give_their_same_smooth_polar_realization
    ν ell I O c r Kphys hbase hKphys hPhysCover hOne hMul hLaw
    (by rw [← hCoverEq]; exact hCocycle)
    (by simpa only [← hCoverEq] using hContinuous)
    (by simpa only [← hCoverEq] using hEquivariant)
  refine ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hq, hL, hε, hMS, ht', hσ,
    htσ, hEnergyFinal, hPhysical, hSpatial, hLift, hOne, hMul, hCover, hOverlap, hKex, hExhaust,
    hCocycle, hLaw, hMaps, hContinuous, hRead, hEquivariant, ?_, ?_⟩
  · intro i j Hb Db Qb
    obtain ⟨_, _, _, hBackImage, _, hRight⟩ :=
      the_actual_orbit_overlap_and_base_domains_are_the_same_affine_windows ν I O c r i j hr
    have hBackMaps : MapsTo (back i) (V' i ∩ V' j) (W i j) := by
      intro x hx
      have hImage : back i '' (V' i ∩ V' j) = W i j := hBackImage
      rw [← hImage]
      exact ⟨x, hx, rfl⟩
    let invRi := (r i.2)⁻¹
    have hRatio : invRi * (r i.2 / r j.2) = (r j.2)⁻¹ := by
      dsimp only [invRi]
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (hr i.2).ne', one_mul]
    have hRightRead (k : Fin 4) (x : E4) : Alim j k x = invRi • Bstar i j k (back i x) := by
      change (r j.2)⁻¹ • Astar j k (back j x) =
        invRi • ((r i.2 / r j.2) • Astar j k (back j (chart i (back i x))))
      have hRightLocal : chart i (back i x) = x := hRight x
      rw [hRightLocal, smul_smul, hRatio]
    have hBackAffine : back i = (fun x => -(invRi • O i.1 (c i.2)) + invRi • x) := by
      funext x
      dsimp only [back, orbitStageBack]
      rw [smul_sub, sub_eq_add_neg, add_comm]
    have hBackContinuous : Continuous (back i) := by
      rw [hBackAffine]
      fun_prop
    refine ⟨?_, ?_, (hBase i j).2.1, (hBase i j).2.2⟩
    · intro k
      have hReadOn := (hNative i j).2.2.1 k
      change ContinuousOn (Alim i k) (V' i ∩ V' j) ∧ ContinuousOn (Alim j k) (V' i ∩ V' j)
      constructor
      · exact (hReadOn.1.comp hBackContinuous.continuousOn hBackMaps).const_smul invRi
      · exact ((hReadOn.2.1.comp hBackContinuous.continuousOn hBackMaps).const_smul invRi).congr
          (fun x _ => hRightRead k x)
    · intro k x hx
      have hScale := (the_actual_relative_formula_scales_its_literal_first_and_second_rows
        (-(invRi • O i.1 (c i.2))) invRi (H (i,j)) (Astar i) (Bstar i j)
        (Jstar i) (JBstar i j)).1
      have hReadHb : Hb x = H (i,j) (back i x) := hRead i j x hx.1 hx.2
      change Db k x = overlapRelativeRow Hb (Alim i) (Alim j) k x
      calc
        Db k x = invRi • overlapRelativeRow (H (i,j)) (Astar i) (Bstar i j) k (back i x) := by
          change invRi • DL (i,j) k (back i x) = _
          exact congrArg (fun M : Matrix2 => invRi • M) ((hBase i j).1 k (back i x) (hBackMaps hx))
        _ = overlapRelativeRow (H (i,j) ∘ back i)
            (fun k y => invRi • Astar i k (back i y))
            (fun k y => invRi • Bstar i j k (back i y)) k x := by
          rw [hBackAffine]
          exact (hScale k x).symm
        _ = _ := by
          change overlapRelativeRow (H (i,j) ∘ back i) (Alim i)
            (fun k y => invRi • Bstar i j k (back i y)) k x = _
          simp only [overlapRelativeRow, Function.comp_apply, hReadHb, hRightRead]
  · obtain ⟨η, Pm, Sm, Wp, hCut, hη, hPositive, hKCompact, hKContains,
        hWpOpen, hKWindow, hWΩ, hWInvariant, hReadPm, hNativePm, hContPm,
        hSmoothSm, hSmoothQm, hBoundWp, hBoundK, hContR, hPolarEquiv, hPolarIds⟩ := hPolar
    refine ⟨η, Pm, Sm, Wp, hCut, hη, hPositive, hKCompact, hKContains, hWpOpen, hKWindow,
      hWΩ, hWInvariant, ?_, hNativePm, hContPm, ?_, ?_, hBoundWp, hBoundK, hContR,
      hPolarEquiv, hPolarIds⟩
    · intro i x hx hVx
      exact hReadPm i x hx ((hCover i) ▸ hVx)
    · exact contDiff_pi.mpr (fun i => contDiff_pi.mpr
        (fun j => opNorm_contDiff_entry hSmoothSm i j))
    · exact contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr
        (fun j => opNorm_smooth_entry hSmoothQm i j))

open OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
  (the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (the_actual_compact_projection_has_its_finite_native_seed_windows
   the_actual_projection_has_its_smooth_frame_with_the_actual_seed
   the_actual_deck_keeps_the_same_smooth_projection_frame
   the_actual_projection_frames_give_their_smooth_triple_cocycle)
open OriginalSmoothProjectionFramesBuildTheirActualNativeBundle
  (the_actual_smooth_projection_frames_give_their_own_native_bundle)
open private projectionSmoothOn leftMulFrameSmoothOn from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasBuildsItsActualSmoothNativeBundle

open scoped Matrix.Norms.L2Operator in
theorem the_same_actual_stored_coulomb_atlas_builds_its_smooth_native_bundle_with_literal_deck :
    ExpectedActualStoredCoulombAtlasBuildsItsSameSmoothNativeBundleWithLiteralDeck.{u} := by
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
    hRCont, hDeckPolar, hPolar⟩ :=
    the_same_actual_stored_coulomb_atlas_has_its_polar_overlap_data_and_literal_deck.{u}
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
    hRCont, hDeckPolar, hPolar, ?_⟩
  let V' := fun j => orbitStageChart O c r j '' U
  let ψp := orbitCoverCutoff O η
  let K' := orbitSaturation O Kphys
  let Qm := fun x => actualSignProjection (Sm x)
  let τ := actualFiniteDeckLift ν ell
  let B := fun g : DeckGroup ν => deckBlocks (orbitCoverPerm (I := I) g)
    (fun _ (_ : E4) => τ g) (0 : E4)
  obtain ⟨_, _, _, hKΩ, hΩCover, _, _, _, _, _, hNorm⟩ :=
    the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer
      ν I O c r Kphys η hKphys hId hMul hηSmooth hη hPos
  let Ω := {x : E4 | ∃ j, 0 < ψp j x}
  have hCover : Ω ⊆ ⋃ i, V' i := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hΩCover hx)
    exact Set.mem_iUnion.mpr ⟨i, Eq.mpr (congrArg (fun W : Set E4 => x ∈ W) (hChart i)) hi⟩
  have hQmOn : ContDiffOn ℝ ∞ Qm Wp := projectionSmoothOn hQmSmooth
  have hQmNative (x : E4) (hx : x ∈ Wp) :
      (Qm x)ᴴ = Qm x ∧ Qm x * Qm x = Qm x ∧ quaternionicConj (Qm x) = Qm x :=
    (hQmClose x hx).1
  obtain ⟨n, z₀, j₀, U₀, hSeedCover, hSeeds⟩ :=
    the_actual_compact_projection_has_its_finite_native_seed_windows.{u}
      (OrbitIndex ν I) K' Wp V' Pm Qm ψp hbase hOrbitC hWp hOrbitWp (hKΩ.trans hCover)
      hQmOn hQmNative
      (fun x hx => ⟨hNorm x (hKΩ hx), (hQmClose x (hOrbitWp hx)).2⟩)
      (fun i x hx hxV => hPm i x (hKΩ hx) hxV)
  let Jn := DeckGroup ν × Fin n
  let Oₙ := fun i : Jn => O i.1 '' U₀ i.2
  let F₀ := fun (i : Fin n) (x : E4) =>
    actualNormalizedProjectedFrame (Qm x) (actualColumn ψp hbase (j₀ i) (z₀ i))
  let Fₙ := fun (i : Jn) (x : E4) => B i.1 * F₀ i.2 (O i.1⁻¹ x)
  let deckIndex := fun (g : DeckGroup ν) (i : Jn) => (g * i.1, i.2)
  have hCancel (g : DeckGroup ν) (x : E4) : O g⁻¹ (O g x) = x := by
    rw [← hMul, inv_mul_cancel, hId]
  have hOpenMoved (i : Jn) : IsOpen (Oₙ i) :=
    (O i.1).toHomeomorph.isOpenMap _ (hSeeds i.2).2.2.1
  have hSmoothMoved (i : Jn) : ContDiffOn ℝ ∞ (Fₙ i) (Oₙ i) := by
    have hBack : MapsTo (O i.1⁻¹) (Oₙ i) (U₀ i.2) := by
      rintro x ⟨y, hy, rfl⟩
      simpa only [hCancel] using hy
    have hBaseSmooth : ContDiffOn ℝ ∞ (F₀ i.2) (U₀ i.2) :=
      (hSeeds i.2).2.2.2.2.1
    have hInverseSmooth : ContDiff ℝ ∞ (fun x => O i.1⁻¹ x) := hNativeDeck.1 i.1⁻¹
    exact leftMulFrameSmoothOn (B i.1) (hBaseSmooth.comp hInverseSmooth.contDiffOn hBack)
  have hFrameAt (x : E4) (hx : x ∈ Wp) :
      ∃ F : FrameColumn (OrbitIndex ν I), NativeProjectionFrame (Qm x) F := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hCover (hWpΩ hx))
    have hNear : ‖Qm x - localProjection ψp hbase j x‖ < 1 := by
      rw [← hPm j x (hWpΩ hx) hj]
      exact (hQmClose x hx).2
    obtain ⟨_, _, hxW, _, _, hFrame⟩ :=
      the_actual_projection_has_its_smooth_frame_with_the_actual_seed.{u}
        (OrbitIndex ν I) Wp x Qm ψp hbase j hWp hx hQmOn hQmNative
        (hNorm x (hWpΩ hx)) hNear
    exact ⟨_, hFrame x hxW⟩
  have hMovedFrame (i : Jn) (x : E4) (hx : x ∈ Oₙ i) :
      NativeProjectionFrame (Qm x) (Fₙ i x) := by
    classical
    obtain ⟨y, hy, rfl⟩ := hx
    let extension (w : E4) : FrameColumn (OrbitIndex ν I) :=
      if w ∈ U₀ i.2 then F₀ i.2 w
      else if hw : w ∈ Wp then Classical.choose (hFrameAt w hw) else 0
    have hExtension (w : E4) (hw : w ∈ Wp) :
        NativeProjectionFrame (Qm w) (extension w) := by
      by_cases hwSeed : w ∈ U₀ i.2
      · simpa only [extension, ite_eq_left hwSeed] using (hSeeds i.2).2.2.2.2.2 w hwSeed
      · simpa only [extension, ite_eq_right hwSeed, dite_eq_left hw] using (hFrameAt w hw).choose_spec
    have hyWp : y ∈ Wp := (hSeeds i.2).2.2.2.1 hy
    have hMoved := the_actual_deck_keeps_the_same_smooth_projection_frame.{u,0}
      (OrbitIndex ν I) (DeckGroup ν) (fun g w => O g w) B Qm Wp extension
      hNativeDeck hWpInv (fun g w hw => (hDeckPolar g w hw).1) hExtension i.1 y hyWp
    simpa only [Fₙ, hCancel, extension, ite_eq_left hy] using hMoved
  let Ωn : Opens E4 := ⟨⋃ i, Oₙ i, isOpen_iUnion hOpenMoved⟩
  have hKUnion : K' ⊆ (Ωn : Set E4) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hSeedCover hx)
    exact Set.mem_iUnion.mpr ⟨(1, i), x, hi, hId x⟩
  have hUnionWp : (Ωn : Set E4) ⊆ Wp := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, rfl⟩ := hi
    exact hWpInv i.1 ((hSeeds i.2).2.2.2.1 hy)
  have hMapsChart (g : DeckGroup ν) (i : Jn) : MapsTo (O g) (Oₙ i) (Oₙ (deckIndex g i)) := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, hy, hMul g i.1 y⟩
  have hMapsUnion (g : DeckGroup ν) : MapsTo (O g) (Ωn : Set E4) (Ωn : Set E4) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨deckIndex g i, hMapsChart g i hi⟩
  have hFrameEquiv (g : DeckGroup ν) (i : Jn) (x : E4) :
      Fₙ (deckIndex g i) (O g x) = B g * Fₙ i x := by
    have hBack : O (g * i.1)⁻¹ (O g x) = O i.1⁻¹ x := by
      rw [← hMul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have hBmul : B (g * i.1) = B g * B i.1 := hNativeDeck.2.2.2.2.1 g i.1
    change B (g * i.1) * F₀ i.2 (O (g * i.1)⁻¹ (O g x)) = B g * (B i.1 * F₀ i.2 (O i.1⁻¹ x))
    rw [hBack, hBmul, Matrix.mul_assoc]
  obtain ⟨h', indexAt, Nn, hCocycle', _, hGram, hRealization⟩ :=
    the_actual_smooth_projection_frames_give_their_own_native_bundle.{u,0}
      (OrbitIndex ν I) Jn Ωn Oₙ Qm Fₙ (by rfl)
      (fun i => ⟨hOpenMoved i, hSmoothMoved i⟩) hMovedFrame
  obtain ⟨hSmoothCocycle, _, hSmooth, hSmoothGram⟩ :=
    the_actual_projection_frames_give_their_smooth_triple_cocycle.{u,0}
      (OrbitIndex ν I) Jn Oₙ Qm Fₙ hSmoothMoved hMovedFrame
  have hSmooth' (i j : Jn) : ContDiffOn ℝ ∞ (fun x => (h' i j x : Matrix2)) (Oₙ i ∩ Oₙ j) :=
    (hSmooth i j).congr (fun x hx =>
      (hGram i j x hx.1 hx.2).trans (hSmoothGram i j x hx.1 hx.2).symm)
  have hEquivar' (g : DeckGroup ν) (i j : Jn) (x : E4) (hi : x ∈ Oₙ i) (hj : x ∈ Oₙ j) :
      h' (deckIndex g i) (deckIndex g j) (O g x) = h' i j x := by
    apply Subtype.ext
    have hUnitary : (B g)ᴴ * B g = 1 := (hNativeDeck.2.2.2.1 g).1
    rw [hGram _ _ _ (hMapsChart g i hi) (hMapsChart g j hj), hGram i j x hi hj,
      hFrameEquiv, hFrameEquiv, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((B g)ᴴ) (B g), hUnitary, Matrix.one_mul]
  exact ⟨n, z₀, j₀, U₀, Ωn, rfl, hKUnion, hUnionWp, hSeeds,
    fun i => ⟨hOpenMoved i, hSmoothMoved i, hMovedFrame i⟩,
    hMapsUnion, hMapsChart, hFrameEquiv, h', indexAt, Nn,
    hCocycle', hSmooth', hGram, hEquivar', hRealization⟩

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralPolarBundle
