import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombStagesYieldTheirNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombAtlasHasItsActualCommonNativeLimit

universe u
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalGoodBallCoulombHasItsSameHolderFields (innerBall)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombStageBounds NativeCoulombLimit NativeCoulombLimitOf)

def ExpectedActualCountableCoulombAtlasHasItsSameCommonNativeLimit : Prop :=
  ∀ (I : Type u) [Countable I] (K O P : I → Set E4),
    (∀ i, IsCompact (K i) ∧ IsOpen (O i) ∧ O i ⊆ K i ∧ K i ⊆ innerBall ∧
      IsCompact (P i) ∧ P i ⊆ O i) →
    ∀ (m : ℕ) (basis : OrthonormalBasis (Fin m) ℝ V)
      (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (E Z Q C₃ C₆ Csec A₀ M : I → ℝ)
      (s : I → ℕ → NativeCoulombStage X) (χ : I → E4 → ℝ),
      actualTraceGraph X tr →
      (∀ i, 0 ≤ E i ∧ 0 ≤ Z i ∧ 0 ≤ Q i ∧ 0 ≤ C₃ i ∧ 0 ≤ C₆ i ∧
        0 ≤ Csec i ∧ 0 ≤ A₀ i ∧ 0 ≤ M i) →
      (∀ i, NativeCoulombStageBounds basis (K i)
        (E i) (Z i) (Q i) (C₃ i) (C₆ i) (Csec i) (A₀ i) (M i) (s i)) →
      (∀ i, ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧ tsupport (χ i) ⊆ O i ∧
        ∀ x ∈ P i, χ i x = 1 ∧ ∀ j, fderiv ℝ (χ i) x (S4StereographicMetric.basis j) = 0) →
      ∀ (t : ℕ → ℕ) (i₀ : I) (L₀ : NativeCoulombLimit (K i₀) m),
        StrictMono t → NativeCoulombLimitOf (O i₀) (P i₀) basis (s i₀ ∘ t) L₀ →
        ∃ (r : ℕ → ℕ) (L : ∀ i, NativeCoulombLimit (K i) m),
          StrictMono r ∧
          L i₀ = ⟨L₀.reps ∘ r, L₀.value, L₀.jet⟩ ∧
          ∀ i, NativeCoulombLimitOf (O i) (P i) basis (s i ∘ t ∘ r) (L i)


set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
open scoped BoundedContinuousFunction NNReal

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball μ)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (stageCurvature)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets (colorRead)
open OriginalGoodCoulombStagesYieldTheirNativeLimit
  (the_same_actual_good_coulomb_stages_yield_their_native_limit)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open private stageBounds_subsequence nativeLimit_subsequence from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
open private nested_subsequence_diagonal from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits

private def ActualStageRepresentatives {m : ℕ} (K : Set E4)
    (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (v : NativeCoulombStage X) (reps : Fin m → Fin 4 → (K →ᵇ ℝ)) : Prop :=
  ∀ c i, ∀ᵐ x ∂((volume : Measure E4).restrict K), ∀ hx : x ∈ K,
    reps c i ⟨x, hx⟩ = colorRead b c ((v.a i).val.1 x)

local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

/-- The restricted original curvature is in L² at every stage, including before a diagonal tail. -/
private theorem all_stage_curvature_memLp {X : Submodule ℝ (Jet 2)} {P : Set E4}
    (hPB : P ⊆ Ball) (v : NativeCoulombStage X)
    (hRead : ∀ i, (fun x : E4 => v.a₄ i x) =ᵐ[μ] fun x => (v.a i).val.1 x) :
    ∀ i j, MemLp (fun x => stageCurvature v x i j) 2 (volume.restrict P) := by
  have hMeasure : (volume : Measure E4).restrict P ≤ μ :=
    Measure.restrict_mono hPB le_rfl
  have hRows (i : Fin 4) :
      MemLp (fun x : E4 => (v.a i).val.1 x) 4 (volume.restrict P) :=
    MemLp.ae_eq (ae_mono hMeasure (hRead i)) (MemLp.mono_measure hMeasure (Lp.memLp (v.a₄ i)))
  have hJet (j i : Fin 4) :
      MemLp (fun x : E4 => (v.a i).val.2 j x) 2 (volume.restrict P) :=
    MemLp.mono_measure hMeasure (Lp.memLp ((v.a i).val.2 j))
  intro i j
  change MemLp (fun x => (v.a j).val.2 i x - (v.a i).val.2 j x +
    bracket ((v.a i).val.1 x) ((v.a j).val.1 x)) 2 (volume.restrict P)
  exact ((hJet i j).sub (hJet j i)).add (bracket.memLp_of_bilin 2 (hRows i) (hRows j))

/-- B1976 also gives representatives before the extracted subsequence begins. -/
private theorem extract_chart
    {K O P : Set E4} (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (hKI : K ⊆ innerBall) (hP : IsCompact P) (hPO : P ⊆ O)
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (tr : BoundaryTrace 2 X) {E Z Q C₃ C₆ Csec A₀ M : ℝ}
    (hTrace : actualTraceGraph X tr) (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hQ : 0 ≤ Q)
    (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆) (hCsec : 0 ≤ Csec) (hA₀ : 0 ≤ A₀) (hM : 0 ≤ M)
    (s : ℕ → NativeCoulombStage X)
    (hs : NativeCoulombStageBounds b K E Z Q C₃ C₆ Csec A₀ M s)
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχCompact : HasCompactSupport χ)
    (hχO : tsupport χ ⊆ O)
    (hPlateau : ∀ x ∈ P, χ x = 1 ∧ ∀ j, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) :
    ∃ (r : ℕ → ℕ) (l : NativeCoulombLimit K m)
      (reps : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ)),
      StrictMono r ∧ NativeCoulombLimitOf O P b (s ∘ r) l ∧
      ∀ n, ActualStageRepresentatives K b (s n) (reps n) := by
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
      (fun n => (s n).Γ) (fun n => (s n).e) E Z Q C₃ C₆ Csec A₀ M
      hTrace hRead₄ hE hZ hQ hC₃ hC₆ hCsec hA₀ hM hA₄ hW16 hMeas hInvMeas hΓMeas hGm
      (fun n x j i k hx => hΓActual n x hx j i k) hGram hInv hΓ hScale
      hSmooth hPos hPhysical hGauge hDelta hξ hξRows hCurvature hEnergy
      χ hχ hχCompact hχO hPlateau
  exact ⟨r, ⟨reps ∘ r, value, jet⟩, reps, hr,
    ⟨fun n => hRep (r n), hLim, hJet, hWeak, hCoulomb, hASD, hCurvatureMem,
      hCurvatureLim, hCurvatureStrong, hEnergyLim, hActualEnergyLim⟩, hRep⟩

private theorem extend_chart_limit_over_diagonal
    {m : ℕ} {b : OrthonormalBasis (Fin m) ℝ V}
    {X : Submodule ℝ (Jet 2)} {K O P : Set E4}
    {s g : ℕ → NativeCoulombStage X} (l : NativeCoulombLimit K m)
    (hl : NativeCoulombLimitOf O P b g l)
    (reps : ℕ → Fin m → Fin 4 → (K →ᵇ ℝ))
    (hReps : ∀ n, ActualStageRepresentatives K b (s n) (reps n))
    (hCurvature : ∀ n i j, MemLp (fun x => stageCurvature (s n) x i j) 2 (volume.restrict P))
    (k : ℕ) (ρ : ℕ → ℕ) (hTop : Tendsto ρ atTop atTop)
    (hTail : ∀ n, k ≤ n → s n = g (ρ n)) :
    ∃ L : NativeCoulombLimit K m, NativeCoulombLimitOf O P b s L := by
  rcases hl with ⟨hLocalRep, hValue, hJet, hWeak, hCoulomb, hASD, _,
    hCurvatureLim, hStrong, hEnergy, hActualEnergy⟩
  -- Use the extracted representatives on the eventual tail and the original ones elsewhere.
  let L : NativeCoulombLimit K m :=
    ⟨fun n => if k ≤ n then l.reps (ρ n) else reps n, l.value, l.jet⟩
  refine ⟨L, ?_, ?_, hJet, hWeak, hCoulomb, hASD, hCurvature, hCurvatureLim, ?_, ?_, ?_⟩
  · intro n c i
    by_cases hn : k ≤ n
    · simpa only [L, ite_eq_left hn, hTail n hn] using hLocalRep (ρ n) c i
    · simpa only [L, ite_eq_right hn] using hReps n c i
  · intro c i
    apply ((hValue c i).comp hTop).congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [L, Function.comp_apply, ite_eq_left hn]
  · intro i j
    apply ((hStrong i j).comp hTop).congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [L, Function.comp_apply, hTail n hn]
  · apply (hEnergy.comp hTop).congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [L, Function.comp_apply, hTail n hn]
  · apply (hActualEnergy.comp hTop).congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [L, Function.comp_apply, hTail n hn]

theorem the_actual_countable_coulomb_atlas_has_its_same_common_native_limit :
    ExpectedActualCountableCoulombAtlasHasItsSameCommonNativeLimit.{u} := by
  classical
  intro I _ K O P hWindows m b X tr E Z Q C₃ C₆ Csec A₀ M s χ
    hTrace hNonneg hBounds hCutoffs t i₀ L₀ ht h₀
  have : Nonempty I := ⟨i₀⟩
  obtain ⟨enumerate, hSurj⟩ := exists_surjective_nat I
  have hChart (i : I) (p : ℕ → ℕ) (hp : StrictMono p) :
      ∃ (q : ℕ → ℕ) (L : NativeCoulombLimit (K i) m)
        (reps : ℕ → Fin m → Fin 4 → (K i →ᵇ ℝ)),
        StrictMono q ∧ NativeCoulombLimitOf (O i) (P i) b (s i ∘ p ∘ q) L ∧
        ∀ n, ActualStageRepresentatives (K i) b (s i (p n)) (reps n) := by
    obtain ⟨hK, hO, hOK, hKI, hP, hPO⟩ := hWindows i
    obtain ⟨hE, hZ, hQ, hC₃, hC₆, hCsec, hA₀, hM⟩ := hNonneg i
    obtain ⟨hχ, hχCompact, hχO, hPlateau⟩ := hCutoffs i
    exact extract_chart hK hO hOK hKI hP hPO b tr hTrace hE hZ hQ hC₃ hC₆ hCsec hA₀ hM
      (s i ∘ p) (stageBounds_subsequence (hBounds i) hp) (χ i) hχ hχCompact hχO hPlateau
  have hStep (k : ℕ) (p : ℕ → ℕ) (hp : StrictMono p) :
      ∃ (q : ℕ → ℕ) (L : NativeCoulombLimit (K (enumerate k)) m),
        StrictMono q ∧ NativeCoulombLimitOf (O (enumerate k)) (P (enumerate k)) b
          (s (enumerate k) ∘ (t ∘ p) ∘ q) L := by
    obtain ⟨q, L, _, hq, hL, _⟩ := hChart (enumerate k) (t ∘ p) (ht.comp hp)
    exact ⟨q, L, hq, hL⟩
  choose q windowLimits hq hWindowLimits using hStep
  let nested : ℕ → {p : ℕ → ℕ // StrictMono p} :=
    fun j => Nat.rec ⟨id, strictMono_id⟩
      (fun k p => ⟨p.val ∘ q k p.val p.property, p.property.comp (hq k p.val p.property)⟩) j
  let r (n : ℕ) := (nested (n + 1)).val n
  obtain ⟨hr, hFactor⟩ := nested_subsequence_diagonal
    (fun j => (nested j).val) (fun j => q j (nested j).val (nested j).property)
    (fun j => (nested j).property) (fun j => hq j (nested j).val (nested j).property)
    (fun _ => rfl)
  have hEach (i : I) :
      ∃ L : NativeCoulombLimit (K i) m, NativeCoulombLimitOf (O i) (P i) b (s i ∘ t ∘ r) L := by
    obtain ⟨k, rfl⟩ := hSurj i
    obtain ⟨_, _, reps, _, _, hReps⟩ := hChart (enumerate k) id strictMono_id
    obtain ⟨ρ, hTop, hTail⟩ := hFactor k
    obtain ⟨_, _, hOK, hKI, _, hPO⟩ := hWindows (enumerate k)
    have hPB : P (enumerate k) ⊆ Ball :=
      hPO.trans (hOK.trans (hKI.trans (Metric.ball_subset_ball (by norm_num))))
    have hMem (n : ℕ) :=
      all_stage_curvature_memLp hPB (s (enumerate k) (t (r n)))
        ((hBounds (enumerate k)).2.2.2.2 (t (r n))).1
    exact extend_chart_limit_over_diagonal
      (windowLimits k (nested k).val (nested k).property)
      (hWindowLimits k (nested k).val (nested k).property)
      (fun n => reps (t (r n))) (fun n => hReps (t (r n))) hMem k ρ hTop
      (fun n hn => congrArg (s (enumerate k) ∘ t) (hTail n hn))
  choose chartLimits hChartLimits using hEach
  let positive : NativeCoulombLimit (K i₀) m := ⟨L₀.reps ∘ r, L₀.value, L₀.jet⟩
  let L (i : I) : NativeCoulombLimit (K i) m :=
    if h : i = i₀ then h.symm ▸ positive else chartLimits i
  refine ⟨r, L, hr, by simp [L, positive], ?_⟩
  intro i
  by_cases hi : i = i₀
  · subst i
    simpa only [L, dite_eq_left rfl, positive, Function.comp_assoc] using nativeLimit_subsequence (r := r) h₀ hr
  · simpa only [L, dite_eq_right hi] using hChartLimits i

end KnotHolonomy.ProofExecution20261113.OriginalCountableCoulombAtlasHasItsActualCommonNativeLimit
