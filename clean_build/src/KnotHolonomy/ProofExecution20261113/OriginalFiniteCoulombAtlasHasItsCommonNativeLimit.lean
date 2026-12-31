import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombStagesYieldTheirNativeLimit

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricChoicesShareTheirActualFirstRows (physicalCoefficientRows)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace metricDelta)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow actualAd)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalMovedRescalingCombinesItsActualMetricAndForcing (nativeChristoffel)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalStrongColorLimitRecoversItsActualNativeConnection (recoverNativeColorValue)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)

structure NativeCoulombStage (X : Submodule ℝ (Jet 2)) where
  a : Fin 4 → X
  a₄ : Fin 4 → Lp V 4 μ
  aGauge : E4 → SU2
  rawCurvature : Fin 4 → Fin 4 → E4 → V
  ξ : E4 → PairValues
  q : MetricField
  G : MetricField
  gm : MetricField
  d : E4 → ℝ
  normal : Sphere → Fin 4 → ℝ
  scale : ℝ
  Γ : E4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  e : E4 → ℝ

def stageCurvature {X : Submodule ℝ (Jet 2)} (s : NativeCoulombStage X) (x : E4) :
    Fin 4 → Fin 4 → V :=
  curvatureRow (fun i => (s.a i).val.1 x) (fun j i => (s.a i).val.2 j x)

def stageEnergy {X : Submodule ℝ (Jet 2)} (s : NativeCoulombStage X) (x : E4) : ℝ :=
  protectedCurvatureDensity (s.d x) s.q x (stageCurvature s x)

def NativeCoulombStageBounds {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (K : Set E4) (E Z Q C₃ C₆ C_sec A₀ M : ℝ)
    (s : ℕ → NativeCoulombStage X) : Prop :=
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  Tendsto (fun n => (s n).scale) atTop (𝓝 0) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ‖(s n).gm x - 1‖ ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i,
    ‖((s n).gm x)⁻¹ j i - (1 : Matrix (Fin 4) (Fin 4) ℝ) j i‖ ≤ ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ j i k, ‖(s n).Γ x j i k‖ ≤ ε) ∧
  ∀ n, let v := s n
    (∀ i, (fun x : E4 => v.a₄ i x) =ᵐ[μ] fun x => (v.a i).val.1 x) ∧ ‖v.a₄‖ ≤ A₀ ∧
    SamePhysicalLocalW16 b v.a v.a₄ v.d E Z Q C₃ C₆ C_sec M ∧
    Measurable v.gm ∧ (∀ j i, Measurable (fun x : E4 => (v.gm x)⁻¹ j i)) ∧
    (∀ j i k, Measurable (fun x : E4 => v.Γ x j i k)) ∧
    (∀ x ∈ K, v.gm x = v.q x ∧ 0 ≤ v.d x ∧ v.d x ≤ 2) ∧
    (∀ x ∈ K, ∀ j i k, v.Γ x j i k = nativeChristoffel v.q x j i k) ∧
    (∀ i j, ContDiff ℝ ∞ fun x => v.q x i j) ∧
    (∀ x ∈ ClosedBall, (v.q x).PosDef) ∧ physicalCoefficientRows v.q v.d v.G v.normal ∧
    Measurable v.aGauge ∧
    metricDelta v.d v.G (fun i => (v.a i).val) =ᵐ[μ] (0 : E4 → V) ∧
    (∀ p, MemLp (fun x => v.ξ x p) ⊤ (physicalVolume Ball v.d)) ∧
    (∀ᵐ x ∂physicalVolume Ball v.d, ∀ p,
      ‖v.ξ x p‖ ≤ v.scale^2 * M ∧
      positiveProjectedPair (v.q x) (nativePairRead (fun i j => v.rawCurvature i j x)) p = v.ξ x p) ∧
    (∀ᵐ x ∂μ, ∀ i j, stageCurvature v x i j = actualAd (v.aGauge x) (v.rawCurvature i j x)) ∧
    stageEnergy v =ᵐ[μ] v.e

structure NativeCoulombLimit (K : Set E4) (m : ℕ) where
  reps : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)
  value : Fin m → Fin 4 → (K →ᵇ ℝ)
  jet : Fin m → Fin 4 → Fin 4 → Lp ℝ 2 (volume.restrict K)

def NativeCoulombLimitOf {K : Set E4} {m : ℕ} {X : Submodule ℝ (Jet 2)}
    (O P : Set E4) (b : OrthonormalBasis (Fin m) ℝ V) (s : ℕ → NativeCoulombStage X)
    (l : NativeCoulombLimit K m) : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let μK : Measure E4 := volume.restrict K
  let μP : Measure E4 := volume.restrict P
  let u := fun (c : Fin m) (i : Fin 4) (x : E4) =>
    @dite ℝ (x ∈ K) (Classical.propDecidable (x ∈ K))
      (fun hx => l.value c i ⟨x, hx⟩) (fun _ => 0)
  let aLim := fun i x => recoverNativeColorValue b (fun c => u c i) x
  let jLim := fun j i x => recoverNativeColorValue b (fun c x => l.jet c j i x) x
  let FLim := fun x => curvatureRow (fun i => aLim i x) (fun j i => jLim j i x)
  (∀ n c i, ∀ᵐ x ∂μK, ∀ hx : x ∈ K,
    l.reps n c i ⟨x, hx⟩ = colorRead b c (((s n).a i).val.1 x)) ∧
  (∀ c i, Tendsto (fun n => l.reps n c i) atTop (𝓝 (l.value c i))) ∧
  (∀ c j i, MemLp (fun x : E4 => l.jet c j i x) 6 μK) ∧
  OriginalNativeAffineWeakRows K O aLim jLim ∧
  (∀ᵐ x ∂((volume : Measure E4).restrict O), (∑ i : Fin 4, jLim i i x) = 0) ∧
  (∀ᵐ x ∂μK, ∀ p, nativePairRead (FLim x) p +
    nativePairRead (FLim x) (ASDGeometry.complementaryPair p) = 0) ∧
  (∀ n i j, MemLp (fun x => stageCurvature (s n) x i j) 2 μP) ∧
  (∀ i j, MemLp (fun x => FLim x i j) 2 μP) ∧
  (∀ i j, Tendsto (fun n => eLpNorm
    (fun x => stageCurvature (s n) x i j - FLim x i j) 2 μP) atTop (𝓝 0)) ∧
  Tendsto (fun n => ∫ x, ‖stageEnergy (s n) x - coordinateTwoSquare (FLim x)‖ ∂μP)
    atTop (𝓝 0) ∧
  Tendsto (fun n => ∫ x, ‖(s n).e x - coordinateTwoSquare (FLim x)‖ ∂μP)
    atTop (𝓝 0)

def ExpectedActualFiniteCoulombAtlasHasItsCommonNativeLimit : Prop :=
  ∀ (I : Type u) [Fintype I] (K O P : Set E4),
    IsCompact K → IsOpen O → O ⊆ K → K ⊆ innerBall → IsCompact P → P ⊆ O →
    ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (E Z Q C₃ C₆ C_sec A₀ M : ℝ),
      actualTraceGraph X tr → 0 ≤ E → 0 ≤ Z → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
      0 ≤ C_sec → 0 ≤ A₀ → 0 ≤ M →
    ∀ (s : I → ℕ → NativeCoulombStage X),
      (∀ i, NativeCoulombStageBounds b K E Z Q C₃ C₆ C_sec A₀ M (s i)) →
    ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      (∀ x ∈ P, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) →
    ∀ (t : ℕ → ℕ), StrictMono t →
      ∃ (r : ℕ → ℕ) (l : I → NativeCoulombLimit K m),
        StrictMono r ∧ ∀ i, NativeCoulombLimitOf O P b (s i ∘ t ∘ r) (l i)


set_option Elab.async false
set_option maxRecDepth 4096

open OriginalGoodCoulombStagesYieldTheirNativeLimit
  (the_same_actual_good_coulomb_stages_yield_their_native_limit)

private theorem stageBounds_subsequence {m : ℕ} {b : OrthonormalBasis (Fin m) ℝ V}
    {X : Submodule ℝ (Jet 2)} {K : Set E4} {E Z Q C₃ C₆ C_sec A₀ M : ℝ}
    {s : ℕ → NativeCoulombStage X} {r : ℕ → ℕ}
    (hs : NativeCoulombStageBounds b K E Z Q C₃ C₆ C_sec A₀ M s) (hr : StrictMono r) :
    NativeCoulombStageBounds b K E Z Q C₃ C₆ C_sec A₀ M (s ∘ r) := by
  rcases hs with ⟨hScale, hGram, hInv, hΓ, hStage⟩
  exact ⟨hScale.comp hr.tendsto_atTop,
    fun ε hε => hr.tendsto_atTop.eventually (hGram ε hε),
    fun ε hε => hr.tendsto_atTop.eventually (hInv ε hε),
    fun ε hε => hr.tendsto_atTop.eventually (hΓ ε hε),
    fun n => hStage (r n)⟩

private theorem nativeLimit_subsequence {m : ℕ} {b : OrthonormalBasis (Fin m) ℝ V}
    {X : Submodule ℝ (Jet 2)} {K O P : Set E4} {s : ℕ → NativeCoulombStage X}
    {l : NativeCoulombLimit K m} {r : ℕ → ℕ}
    (hl : NativeCoulombLimitOf O P b s l) (hr : StrictMono r) :
    NativeCoulombLimitOf O P b (s ∘ r) ⟨l.reps ∘ r, l.value, l.jet⟩ := by
  rcases hl with ⟨hRep, hLim, hJet, hWeak, hCoulomb, hASD, hCurvature,
    hCurvatureLim, hCurvatureStrong, hEnergy, hActualEnergy⟩
  exact ⟨fun n => hRep (r n), fun c i => (hLim c i).comp hr.tendsto_atTop,
    hJet, hWeak, hCoulomb, hASD, fun n => hCurvature (r n), hCurvatureLim,
    fun i j => (hCurvatureStrong i j).comp hr.tendsto_atTop,
    hEnergy.comp hr.tendsto_atTop, hActualEnergy.comp hr.tendsto_atTop⟩

private theorem singleChart_nativeLimit
    {K O P : Set E4} (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hKI : K ⊆ innerBall) (hP : IsCompact P) (hPO : P ⊆ O)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (tr : BoundaryTrace 2 X) {E Z Q C₃ C₆ C_sec A₀ M : ℝ}
    (hTrace : actualTraceGraph X tr) (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ C_sec) (hA₀ : 0 ≤ A₀) (hM : 0 ≤ M)
    (s : ℕ → NativeCoulombStage X)
    (hs : NativeCoulombStageBounds b K E Z Q C₃ C₆ C_sec A₀ M s)
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχCompact : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O)
    (hPlateau : ∀ x ∈ P, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) :
    ∃ (r : ℕ → ℕ) (l : NativeCoulombLimit K m),
      StrictMono r ∧ NativeCoulombLimitOf O P b (s ∘ r) l := by
  rcases hs with ⟨hScale, hGram, hInv, hΓ, hStage⟩
  choose hRead₄ hA₄ hW16 hMeas hInvMeas hΓMeas hGm hΓActual hSmooth hPos hPhysical
    hGauge hDelta hξ hξRows hCurvature hEnergy using hStage
  obtain ⟨r, reps, value, jet, hr, hRep, hLim, hJet, hWeak, hCoulomb, hASD,
    hCurvatureMem, hCurvatureLim, hCurvatureStrong, hEnergyLim, hActualEnergyLim⟩ :=
    the_same_actual_good_coulomb_stages_yield_their_native_limit
      K O P hK hO hOK hKI hP hPO m b X tr
      (fun n => (s n).a) (fun n => (s n).a₄) (fun n => (s n).aGauge)
      (fun n => (s n).rawCurvature) (fun n => (s n).ξ)
      (fun n => (s n).q) (fun n => (s n).G) (fun n => (s n).gm)
      (fun n => (s n).d) (fun n => (s n).normal) (fun n => (s n).scale)
      (fun n => (s n).Γ) (fun n => (s n).e) E Z Q C₃ C₆ C_sec A₀ M
      hTrace hRead₄ hE hZ hQ hC₃ hC₆ hCsec hA₀ hM hA₄ hW16 hMeas hInvMeas hΓMeas hGm
      (fun n x j i k hx => hΓActual n x hx j i k) hGram hInv hΓ hScale
      hSmooth hPos hPhysical hGauge hDelta hξ hξRows hCurvature hEnergy
      χ hχ hχCompact hχO hPlateau
  exact ⟨r, ⟨reps ∘ r, value, jet⟩, hr, fun n => hRep (r n), hLim, hJet, hWeak,
    hCoulomb, hASD, hCurvatureMem, hCurvatureLim, hCurvatureStrong, hEnergyLim, hActualEnergyLim⟩

theorem the_same_actual_finite_coulomb_atlas_has_its_common_native_limit :
    ExpectedActualFiniteCoulombAtlasHasItsCommonNativeLimit.{u} := by
  classical
  intro I hI K O P hK hO hOK hKI hP hPO m b X tr E Z Q C₃ C₆ C_sec A₀ M
    hTrace hE hZ hQ hC₃ hC₆ hCsec hA₀ hM s hs χ hχ hχCompact hχO hPlateau t ht
  have hExtract (i : I) (p : ℕ → ℕ) (hp : StrictMono p) :
      ∃ (q : ℕ → ℕ) (l : NativeCoulombLimit K m),
        StrictMono q ∧ NativeCoulombLimitOf O P b (s i ∘ p ∘ q) l :=
    singleChart_nativeLimit hK hO hOK hKI hP hPO b tr hTrace hE hZ hQ hC₃ hC₆ hCsec hA₀ hM
      (s i ∘ p) (stageBounds_subsequence (hs i) hp) χ hχ hχCompact hχO hPlateau
  have hFinite (J : Finset I) :
      ∃ r : ℕ → ℕ, StrictMono r ∧
        ∀ i ∈ J, ∃ l : NativeCoulombLimit K m, NativeCoulombLimitOf O P b (s i ∘ t ∘ r) l := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨id, strictMono_id, by simp⟩
    | @insert i J hi ih =>
      obtain ⟨p, hp, hJ⟩ := ih
      obtain ⟨q, li, hq, hli⟩ := hExtract i (t ∘ p) (ht.comp hp)
      refine ⟨p ∘ q, hp.comp hq, ?_⟩
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨li, hli⟩
      · obtain ⟨lj, hlj⟩ := hJ j hj
        exact ⟨⟨lj.reps ∘ q, lj.value, lj.jet⟩, nativeLimit_subsequence hlj hq⟩
  obtain ⟨r, hr, hCommon⟩ := hFinite Finset.univ
  choose l hl using fun i => hCommon i (Finset.mem_univ i)
  exact ⟨r, l, hr, hl⟩

example :
  ∀ (I : Type u) [Fintype I] (K O P : Set E4),
    IsCompact K → IsOpen O → O ⊆ K → K ⊆ innerBall → IsCompact P → P ⊆ O →
    ∀ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (E Z Q C₃ C₆ C_sec A₀ M : ℝ),
      actualTraceGraph X tr → 0 ≤ E → 0 ≤ Z → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
      0 ≤ C_sec → 0 ≤ A₀ → 0 ≤ M →
    ∀ (s : I → ℕ → NativeCoulombStage X),
      (∀ i, NativeCoulombStageBounds b K E Z Q C₃ C₆ C_sec A₀ M (s i)) →
    ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      (∀ x ∈ P, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) →
    ∀ (t : ℕ → ℕ), StrictMono t →
      ∃ (r : ℕ → ℕ) (l : I → NativeCoulombLimit K m),
        StrictMono r ∧ ∀ i, NativeCoulombLimitOf O P b (s i ∘ t ∘ r) (l i) :=
  the_same_actual_finite_coulomb_atlas_has_its_common_native_limit

#print axioms the_same_actual_finite_coulomb_atlas_has_its_common_native_limit

end KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
