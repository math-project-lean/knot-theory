import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsOneNativeBundleAndWeakPolarFrames
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualWeakNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalPolarFramesHaveTheirActualSupportedColumnApproximation
import KnotHolonomy.ProofExecution20261113.OriginalNativeLimitFirstJetsKeepTheirActualPhysicalApproximants
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarFramesCarryTheirActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralPolarBundle

noncomputable section
open Set Filter MeasureTheory Matrix TopologicalSpace KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralDeckInWeakNativeCurvature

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

open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap (actualPolarTest)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (strongSixOnWindow)
local notation "Dₓ" => OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore.D

open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (SmoothFirstApproximation SmoothSecondApproximation WeakFirstJet WeakSecondJet
    derivativeRow chainFirst chainSecond)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature
  (polarGaugeValue polarGaugeFirst polarGaugeSecond nativeWeakGaugeValue nativeWeakGaugeJet
    nativeMatrixCurvature)

open private actualWeakPolarTailInNativeFrame from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsOneNativeBundleAndWeakPolarFrames

def ExpectedActualStoredCoulombAtlasHasItsOneNativeBundleAndSameWeakPolarFramesWithLiteralDeck : Prop :=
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
                    actualWeakPolarTailInNativeFrame Kc Wc f F DF JF Pm Qm (Fₙ j)))

open private actualWeakPolarTailWithNativeCurvature from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualWeakNativeCurvature

def ExpectedActualStoredCoulombAtlasHasItsSameWeakNativeCurvatureWithLiteralDeck : Prop :=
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
                    actualWeakPolarTailWithNativeCurvature Kc Wc f F DF JF Pm Qm (Fₙ j) (Alim i) (Jlim i)))


open OriginalStoredCoulombAtlasKeepsItsLiteralPolarBundle
  (the_same_actual_stored_coulomb_atlas_builds_its_smooth_native_bundle_with_literal_deck)
open OriginalOrbitCocycleBuildsItsActualSmoothPolarCover
  (the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (the_actual_finite_frame_is_its_block_column)
open OriginalPolarFramesHaveTheirActualSupportedColumnApproximation
  (the_same_actual_polar_frames_have_their_supported_column_approximation)
open OriginalColumnApproximantsReachTheirActualWeakPolarFrames
  (EntrywiseFrameApproximation the_actual_column_feeds_its_original_weak_polar_frame_in_one_tail
    the_actual_frame_column_norm_change_preserves_its_exact_jet)
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
  (QuaternionicColumn the_actual_weighted_cutoff_columns_keep_the_quaternionic_action)
open OriginalAmbientCoulombProjectionHasItsSmoothComparison
  (the_actual_quaternionic_conjugation_is_its_real_isometric_involution)
open OriginalNativeLimitFirstJetsKeepTheirActualPhysicalApproximants
  (the_same_actual_native_limit_first_jets_keep_their_physical_smooth_approximation)
open OriginalWeakPolarFramesCarryTheirActualNativeCurvature
  (the_actual_weak_polar_frame_supplies_its_same_native_connection_and_curvature)
open private operatorSmoothOn operatorSmoothGlobally continuousPolarColumnOn continuousPolarSelfColumnOn from
  KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsOneNativeBundleAndWeakPolarFrames

set_option Elab.async false in
theorem the_same_actual_stored_coulomb_atlas_has_its_one_native_bundle_and_weak_polar_frames_with_literal_deck :
    ExpectedActualStoredCoulombAtlasHasItsOneNativeBundleAndSameWeakPolarFramesWithLiteralDeck.{u} := by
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
    hNativeCocycle, hNativeSmooth, hNativeRead, hNativeEquivar, hRealization⟩ :=
    the_same_actual_stored_coulomb_atlas_builds_its_smooth_native_bundle_with_literal_deck.{u}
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
    hNativeCocycle, hNativeSmooth, hNativeRead, hNativeEquivar, hRealization, ?_⟩
  intro i j Kc Wc weight Hb Db Qb F DF JF hKc hKcSub hWc hWcSub
  let τ := actualFiniteDeckLift ν ell
  let back := orbitStageBack O c r
  let Alim := fun l : OrbitIndex ν I => fun k x => (r l.2)⁻¹ •
    rotatedNativeForm 0 (O l.1).symm (τ l.1) (nativeLimitValue basis (L l.2)) k (back l x)
  let V' := fun l => orbitStageChart O c r l '' U
  let Oₙ := fun l : DeckGroup ν × Fin n => O l.1 '' U₀ l.2
  let ψp := orbitCoverCutoff O η
  let Ω := {x : E4 | ∃ l, 0 < ψp l x}
  let Qm := fun x => actualSignProjection (Sm x)
  have hKcWp : Kc ⊆ Wp := by
    intro x hx
    apply hOnWp
    rw [hOnUnion]
    exact Set.mem_iUnion.mpr ⟨j, (hKcSub hx).2⟩
  have hKcΩ : Kc ⊆ V' i ∩ Ω := fun x hx => ⟨(hKcSub hx).1, hWpΩ (hKcWp hx)⟩
  obtain ⟨f, hf, hF, hDF, hUnifF, hUnifDF, hStrongF, hStrongDF, hStrongJF, hBound⟩ :=
    the_same_actual_polar_frames_have_their_supported_column_approximation.{u}
      ν I O c r η i Kphys Kc Wc hbase Alim Db Qb hr hId hMul hChart
      hKphys hη hηSmooth hPos hKc hKcΩ hWc.measurableSet hWcSub
      (fun l => hBaseCont l i) (fun l => (hBaseJet l i).1)
      (fun l => (hBaseJet l i).2.1) (fun l => (hBaseJet l i).2.2.1)
  have hApprox : EntrywiseFrameApproximation Kc Wc f F DF JF :=
    ⟨hf, hF, hDF, hUnifF, hUnifDF, hStrongF, hStrongDF, hStrongJF, hBound⟩
  obtain ⟨hOrdered, hFop, hDFop, hUnifFop, hUnifDFop, hBoundOp⟩ :=
    the_actual_frame_column_norm_change_preserves_its_exact_jet
      (OrbitIndex ν I) Kc Wc f F DF JF hWc hWcSub hApprox
  have hfOp (m : ℕ) :=
    And.intro (operatorSmoothGlobally (f := f m) (hf m).1.contDiffOn) (hf m).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hNorm⟩ :=
    the_actual_finite_orbit_cutoffs_give_their_own_invariant_open_buffer
      ν I O c r Kphys η hKphys hId hMul hηSmooth hη hPos
  have hPoint : ∀ x ∈ Kc, Pm x = F x * (F x)ᴴ ∧ (F x)ᴴ * F x = 1 ∧
      IsNativeProjection (Pm x) ∧ IsNativeProjection (Qm x) ∧
      (Matrix.instL2OpNormedAddCommGroup).norm (Qm x - Pm x) < 1 := by
    intro x hx
    have hxΩ := (hKcΩ hx).2
    exact ⟨hPm i x hxΩ (hKcΩ hx).1,
      the_actual_finite_frame_is_its_block_column (OrbitIndex ν I) ψp hbase i x (hNorm x hxΩ),
      hPmProj x hxΩ, hQmClose x (hKcWp hx)⟩
  obtain ⟨Ntail, C, hC, hSpectral, hMapsLimit, hMapsTail, hApproxPm, hApproxR, hWeakR,
    hApproxG, hWeakG, hFrameRead⟩ :=
    the_actual_column_feeds_its_original_weak_polar_frame_in_one_tail.{u}
      (OrbitIndex ν I) Wp Kc Wc f F DF JF Pm Qm
      hWp hKc hKcWp hWc (hKc.isBounded.subset hWcSub) hWcSub
      (operatorSmoothOn (Q := Qm) (U := Wp) hQmSmooth) hApprox hPoint
  refine ⟨f, hfOp, hFop, hDFop, hUnifFop, hUnifDFop,
    hOrdered.1.2.2.1, hOrdered.1.2.2.2, hOrdered.2.2.2, hBoundOp,
    hPoint, Ntail, C, hC, hSpectral, hMapsLimit, hMapsTail, hApproxPm, hApproxR, hWeakR,
    hApproxG, hWeakG, ?_, ?_, ?_, hFrameRead⟩
  · exact continuousPolarColumnOn (K := Kc) (P := Pm) (Q := Qm) (F := F)
      (hPmCont.mono (hKcWp.trans hWpΩ))
      (hQmSmooth.continuousOn.mono hKcWp) hFop
      (fun x hx => hSpectral (Pm x, Qm x) (hMapsLimit hx))
  · intro m
    let fm := f (m + Ntail)
    have hfc : Continuous fm := (hf (m + Ntail)).1.continuous
    exact continuousPolarSelfColumnOn (K := Kc) (Q := Qm) (F := fm)
      (hQmSmooth.continuousOn.mono hKcWp) hfc
      (fun x hx => hSpectral (fm x * (fm x)ᴴ, Qm x) (hMapsTail m hx))
  · intro x hx
    have hxK := hWcSub hx
    have hFq : QuaternionicColumn (F x) :=
      the_actual_weighted_cutoff_columns_keep_the_quaternionic_action
        (OrbitIndex ν I) ψp hbase i x
    have hComm :=
      (the_actual_quaternionic_conjugation_is_its_real_isometric_involution (OrbitIndex ν I)).2.2.2.2
    let R := actualPolarComparison (Pm x) (Qm x)
    have hRq := (hComm R).mp (hPolar x (hKcWp hxK)).2.2.2.2
    have hGq : QuaternionicColumn (R * F x) := by
      intro w
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hFq, hRq]
    have hOriginal : NativeProjectionFrame (Pm x) (F x) :=
      ⟨(hPoint x hxK).2.1, (hPoint x hxK).1.symm, hFq⟩
    have hMoved := (hNativeFrames j).2.2 x (show x ∈ Oₙ j from (hKcSub hxK).2)
    exact ⟨hOriginal, hMoved, (hFrameRead x hx).1, (hFrameRead x hx).2.1, hGq⟩

open scoped Matrix.Norms.L2Operator in
set_option Elab.async false in
theorem the_same_actual_stored_coulomb_atlas_has_its_actual_weak_native_curvature_with_literal_deck :
    ExpectedActualStoredCoulombAtlasHasItsSameWeakNativeCurvatureWithLiteralDeck.{u} := by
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
    the_same_actual_stored_coulomb_atlas_has_its_one_native_bundle_and_weak_polar_frames_with_literal_deck.{u}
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
    hNativeCocycle, hNativeSmooth, hNativeRead, hNativeEquivar, hRealization, ?_⟩
  intro i j Kc Wc weight Hb Db Qb F DF JF hKc hKcSub hWc hWcSub
  obtain ⟨f, hf, hF, hDF, hUniform, hUniformD, hSix, hSixD, hSixJ, hBound, hTail⟩ :=
    hWindows i j Kc Wc hKc hKcSub hWc hWcSub
  refine ⟨f, hf, hF, hDF, hUniform, hUniformD, hSix, hSixD, hSixJ, hBound, ?_⟩
  unfold actualWeakPolarTailInNativeFrame at hTail
  unfold actualWeakPolarTailWithNativeCurvature
  obtain ⟨hPoint, Ntail, C, hC, hSpectral, hMapsLimit, hMapsTail,
    hApproxP, hApproxV, hWeakV, hApproxG, hWeakG, hG, hGtail, hFrames, hRead⟩ := hTail
  refine ⟨hPoint, Ntail, C, hC, hSpectral, hMapsLimit, hMapsTail,
    hApproxP, hApproxV, hWeakV, hApproxG, hWeakG, hG, hGtail, hFrames, hRead, ?_⟩
  obtain ⟨approximants, hSmooth, hFirst, hCommon⟩ :=
    the_same_actual_native_limit_first_jets_keep_their_physical_smooth_approximation.{u}
      ν ell I O c r K W₀ P m basis X (fun l => stage l ∘ (t ∘ q)) L
      hK hU hW₀K hr hL i Kc Wc hKc (fun x hx => (hKcSub hx).1) hWc hWcSub
  obtain ⟨M, hM, hBoundOnK⟩ := hCommon
  have hBoundOnW (n : ℕ) (x : E4) (hx : x ∈ Wc) :=
    hBoundOnK n x (hWcSub hx)
  have hAt := fun x (hx : x ∈ Wc) =>
    let hp := (hPoint x (hWcSub hx)).2.2
    let hf := hFrames x hx
    And.intro hf.1 (And.intro hf.2.1 hp)
  obtain ⟨k, hCurvature⟩ :=
    the_actual_weak_polar_frame_supplies_its_same_native_connection_and_curvature.{u}
      (OrbitIndex ν I) (O j.1 '' U₀ j.2) Kc Wc Pm (fun x => actualSignProjection (Sm x))
      _ _ _ _ _ _ _ _ approximants
      (hNativeFrames j).1 hKc (fun x hx => (hKcSub hx).2) hWc hWcSub
      (hNativeFrames j).2.1 hG hGtail
      (fun x hx => ⟨(hAt x hx).1, (hAt x hx).2.1, (hAt x hx).2.2.1,
        (hAt x hx).2.2.2.1, (hAt x hx).2.2.2.2, rfl⟩)
      hApproxG ⟨M, hM, hBoundOnW⟩ (fun k => (hFirst k).2.2)
  exact ⟨approximants, k, hSmooth, hFirst, ⟨M, hM, hBoundOnK⟩, hCurvature⟩

end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasKeepsItsLiteralDeckInWeakNativeCurvature
