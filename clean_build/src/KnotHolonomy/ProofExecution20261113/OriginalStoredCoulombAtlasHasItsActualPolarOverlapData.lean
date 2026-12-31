import KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasOneNativeOrbitSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOrbitLimitHasItsActualNativeTransitionJet
import KnotHolonomy.ProofExecution20261113.OriginalOrbitCocycleBuildsItsActualSmoothPolarCover

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualPolarOverlapData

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

def ExpectedActualStoredCoulombAtlasHasItsSamePolarOverlapData : Prop :=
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
        ∀ x ∈ Wp, (R x)ᴴ * R x = Pm x ∧ R x * (R x)ᴴ = Qm x ∧
          Qm x * R x = R x ∧ R x * Pm x = R x ∧ quaternionicConj (R x) = R x


open OriginalStoredCoulombAtlasHasOneNativeOrbitSubsequence
  (the_same_actual_stored_coulomb_atlas_has_one_native_orbit_subsequence)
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

set_option Elab.async false
set_option maxRecDepth 4096


open scoped Matrix.Norms.L2Operator in
private theorem opNorm_smooth_entry {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : E4 → AmbientMatrix ι} {domain : Set E4}
    (hf : ContDiffOn ℝ ∞ f domain) (i j : ι × Fin 2) :
    ContDiffOn ℝ ∞ (fun x => f x i j) domain := by
  let entry : AmbientMatrix ι →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := (continuous_apply j).comp (continuous_apply i) }
  exact entry.contDiff.comp_contDiffOn hf


open scoped Matrix.Norms.L2Operator in
private theorem opNorm_contDiff_entry {ι : Type u} [Fintype ι] [DecidableEq ι]
    {f : E4 → AmbientMatrix ι} (hf : ContDiff ℝ ∞ f) (i j : ι × Fin 2) :
    ContDiff ℝ ∞ (fun x => f x i j) :=
  contDiffOn_univ.mp (opNorm_smooth_entry hf.contDiffOn i j)

theorem the_same_actual_stored_coulomb_atlas_has_its_polar_overlap_data :
    ExpectedActualStoredCoulombAtlasHasItsSamePolarOverlapData.{u} := by
  intro ν ell _ I _ _ S K W₀ P Kphys x₀ z ρ A c r m basis X tr stage v Ain
    E Z Q C₃ C₆ Csec A₄ M₀ Amax Jmax β χ energy t
    U μU Lchart ψ centered Aphys u a J
    hK hOpen hSmall hWK hKI hP hPW hKphys hPhysCover hTrace
    hE hZ hQ hC₃ hC₆ hCsec hA₄ hM₀ hStage hχ hχCompact hχSupport hPlateau
    hS hx₀ hz hρ hAxis hr hDeck hStored hAmax hJmax hValueBound hJetBound ht hβ hEnergy
  obtain ⟨q, L, ε, N, O, s, Kex, G, H, DL, hbase, hq, hL,
      hε, hMS, ht', hσ, htσ, hEnergyFinal, hPhysical, hOne, hMul, hCover,
      hOverlap, hKex, hExhaust, hCocycle, hLaw, hMaps, hContinuous, hRead, hEquivariant⟩ :=
    the_same_actual_stored_coulomb_atlas_has_one_native_orbit_subsequence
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
    htσ, hEnergyFinal, hPhysical, hOne, hMul, hCover, hOverlap, hKex, hExhaust,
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



end KnotHolonomy.ProofExecution20261113.OriginalStoredCoulombAtlasHasItsActualPolarOverlapData
