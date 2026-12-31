import KnotHolonomy.ProofExecution20261113.OriginalStoredAxisAtlasHasItsActualMeasuredOrbitLimit
import KnotHolonomy.ProofExecution20261113.OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasOneNativeOrbitSubsequence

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

def ExpectedActualStoredCoulombAtlasHasOneNativeOrbitSubsequence : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I] [DecidableEq I]
    (S K W₀ P : Set E4) (x₀ : E4) (z : ℕ → E4) (ρ : ℕ → ℝ)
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
    IsCompact P → P ⊆ W₀ → actualTraceGraph X tr →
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
      ∀ g i j x, x ∈ V' i → x ∈ V' j → hbase (p g i) (p g j) (O g x) = τ g * hbase i j x * (τ g)⁻¹


open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (the_same_actual_finite_coulomb_atlas_has_its_common_native_limit)
open OriginalStoredAxisAtlasHasItsActualMeasuredOrbitLimit
  (the_actual_stored_axis_atlas_passes_its_exact_physical_tail_to_the_orbit_limit)

set_option Elab.async false
set_option maxRecDepth 4096

theorem the_same_actual_stored_coulomb_atlas_has_one_native_orbit_subsequence :
    ExpectedActualStoredCoulombAtlasHasOneNativeOrbitSubsequence.{u} := by
  intro ν ell _ I _ _ S K W₀ P x₀ z ρ A c r m basis X tr stage v Ain
    E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t
    U μU Lchart ψ centered Aphys u a J
    hK hOpen hSmall hWK hKI hP hPW hTrace hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀
    hStage hχ hχCompact hχSupport hPlateau
    hS hx₀ hz hρ hAxis hr hDeck hStored hAmax hJmax hValueBound hJetBound ht hβ hEnergy
  obtain ⟨q, L, hq, hNative⟩ :=
    the_same_actual_finite_coulomb_atlas_has_its_common_native_limit
      I K W₀ P hK hOpen hWK hKI hP hPW m basis X tr E Z Q C₃ C₆ Csec A₄ M₀
      hTrace hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ stage hStage χ hχ hχCompact hχSupport hPlateau t ht
  let t₀ : ℕ → ℕ := t ∘ q
  have hEnergy₀ : Tendsto (energy ∘ t₀) atTop (𝓝 β) :=
    hEnergy.comp hq.tendsto_atTop
  obtain ⟨ε, N, O, hε, hMS, ht', hPhysical, hOne, hMul, hCover, hOverlap,
      s, Kex, G, H, DL, hbase, hs, ht's, hEnergyFinal, hKex, hExhaust, hCocycle, hLaw,
      hMaps, hContinuous, hRead, hEquivariant⟩ :=
    the_actual_stored_axis_atlas_passes_its_exact_physical_tail_to_the_orbit_limit
      ν ell I S x₀ z ρ A c r u v Ain a J Amax Jmax β energy t₀
      hS hx₀ hz hρ hAxis hr hDeck hStored hAmax hJmax hValueBound hJetBound
      (ht.comp hq) hβ hEnergy₀
  have hσ : StrictMono (fun n => s n + N) := fun _ _ hij =>
    Nat.add_lt_add_right (hs hij) N
  exact ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hq, hNative,
    hε, hMS, ht', hσ, ht's, hEnergyFinal, hPhysical, hOne, hMul, hCover,
    (fun n i j => hOverlap (s n) i j), hKex, hExhaust, hCocycle, hLaw,
    hMaps, hContinuous, hRead, hEquivariant⟩


end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasOneNativeOrbitSubsequence
