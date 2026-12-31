import KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom
import KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
import KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge
import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
import KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail
import KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904LimitMass)
open OriginalThresholdChildHasItsActualNativeOverlap
  (B2907OriginalChildChartData B2907AbsoluteStage B2907Overlap B2907Transition
   the_same_original_child_keeps_its_positive_anchor_and_its_actual_overlaps)
open OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
open OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages B2903SameChildCompactWindows B2903SameChildChartSlot
   the_same_retained_child_has_its_compact_cutoff_mass
   the_actual_compact_cover_sums_its_same_child_masses
   the_actual_countable_consumer_uses_these_same_compact_windows)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit (actualLargeWeakLogInverseDilation)
open private d231_finite_open_eventual_lower from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorResidualHasItsActualWeakMeasureDefect
open OriginalRetainedQuantumIsChargedToItsOwnParentAtom

open OriginalRetainedChildHasItsSameQuantizedSignedCharge
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalGoodCoverHasItsCommonPhysicalChartTail (the_actual_nested_affine_chart_keeps_its_own_energy)
open OriginalProtectedAffineMassIsItsActualWeakCurvatureEnergy (protectedCurvatureDensity)
open OriginalGoodCoulombWindowsAdvanceOnTheirActualTail
  (the_same_actual_good_physical_deck_windows_use_their_true_shift)
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (nativePairRead positiveProjectedPair)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit (NativeCoulombStage)

def PositiveAtomCut (Lpad : FiniteMeasure E4) (p : E4) (εg : ℝ) : ℝ :=
  min ((Lpad : Measure E4) {p}).toReal (εg^2/2)

/-- The cutoff is real even for arbitrarily small atoms. The observations are kept at its
own half-level. This is a new use of the compact-window construction of B2903:453-632:
its input is a genuine delta record, not a half-square record reinterpreted afterward. -/
theorem every_smaller_actual_retained_input_supplies_the_same_physical_windows
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) :
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      ∀ δ : ℝ, 0 < δ → δ ≤ εg^2/2 →
      ∀ w : B2895NativeRetainedChildRead x₀ p Kwin U δ j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < δ ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
          x₀ U g A J e row y ρ ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M
          x₀ U g A J e row y ρ := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : NeZero (1 : ℕ) := ⟨by decide⟩
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCs,hMove⟩ :=
    the_same_actual_good_physical_deck_windows_use_their_true_shift m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCs,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M source j Y s pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth
    hgPos hWeak hLp hM hSource δ _hpos hδε w c row y ρ
  let eSample := fun n => e (row n)
  let eBase := fun n x => (ρ n)^4 * eSample n (c.chart Y s n x)
  obtain ⟨hERead,hCutEq,hENonneg,_⟩ :=
    actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature K₀ O U θ g A J row
      hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  obtain ⟨hα,hαδ,hBI,hBNN,hInner,hBalls⟩ :=
    the_same_retained_child_has_its_compact_cutoff_mass w eSample
      (fun n => (hERead n).1) hENonneg hCutEq
  have hαε : c.retainedMass < εg^2 :=
    (hαδ.trans_le hδε).trans (half_lt_self (pow_pos hε 2))
  have hρPos (n : ℕ) : 0 < ρ n := (w.exact_scale_chart n).2.1
  have hWindows : B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
      x₀ U g A J e row y ρ := by
    intro Cpt radius hCpt hRad
    let base := fun n (x : E4) => y n + ρ n • x
    have hMass : ∀ᶠ n in atTop, ∀ z ∈ Cpt,
        (∫ x in Metric.closedBall z (radius z), eBase n x) ≤ c.retainedMass :=
      (hBalls Cpt hCpt).mono fun n hn z hz =>
        (hn z hz (radius z) (hRad z hz).1.le (hRad z hz).2).2.2
    obtain ⟨centers,hCenters,hCover,hSum⟩ :=
      the_actual_compact_cover_sums_its_same_child_masses eBase c.retainedMass hBI hBNN
        Cpt radius hCpt hRad hMass
    obtain ⟨coverCut,hCoverTail⟩ := eventually_atTop.1 hSum
    let l := fun n (z : E4) => ρ n * radius z
    let ψ := fun n z (x : E4) => base n z + l n z • x
    let eChart := fun n z x => (l n z)^4 * e (row n) (ψ n z x)
    have hScale (n : ℕ) (z : E4) (hz : z ∈ Cpt) : 0 < l n z :=
      mul_pos (hρPos n) (hRad z hz).1
    have hNested (n : ℕ) (z : E4) (hz : z ∈ Cpt) :=
      the_actual_nested_affine_chart_keeps_its_own_energy (y n) z (ρ n)
        (radius z) (e (row n)) (hρPos n) (hRad z hz).1 (hERead n).1
    have hSmall (z : E4) (hz : z ∈ Cpt) :
        ∀ᶠ n in atTop, (∫ x in Ball, eChart n z x) < εg^2 := by
      filter_upwards [hMass] with n hn
      obtain ⟨_,_,hBall,hInt⟩ := hNested n z hz
      have hImage : (fun x : E4 => z + radius z • x) '' Ball ⊆ Metric.closedBall z (radius z) :=
        (Set.image_mono Metric.ball_subset_closedBall).trans
          (by simpa only [mul_one] using (hBall 1).subset)
      calc
        (∫ x in Ball, eChart n z x) =
            ∫ x in (fun x : E4 => z + radius z • x) '' Ball, eBase n x :=
          (hInt Ball Metric.isOpen_ball.measurableSet).1
        _ ≤ ∫ x in Metric.closedBall z (radius z), eBase n x :=
          setIntegral_mono_set (hBI n).integrableOn (Eventually.of_forall (hBNN n))
            (Eventually.of_forall hImage)
        _ ≤ c.retainedMass := hn z hz
        _ < εg^2 := hαε
    let C := {z // z ∈ centers}
    have hLocal := fun (z : C) =>
      have hz : (z : E4) ∈ Cpt := hCenters z.property
      let hOne := actualOriginalOneSheetChildSuppliesItsNativeDeckRows x₀ U g (A ∘ row)
        (fun n => base n z)
      have hY : Tendsto (fun n => base n z) atTop (𝓝 x₀) := by
        simpa only [base,zero_smul,add_zero] using w.center_limit.add (w.scale_limit.smul_const (z : E4))
      have hR : Tendsto (fun n => l n z) atTop (𝓝 0) := by
        simpa only [l,zero_mul] using w.scale_limit.mul_const (radius z)
      hMove 1 0 K₀ O U x₀ g (A ∘ row) (J ∘ row) eSample M
        hK₀ hO hU hUO hOK hx₀ hgAt hgMeas hgSmooth (fun x hx => hgPos x (hOK (hUO hx)))
        hOne.1 (fun n => hWeak (row n)) hOne.2.1 hERead hM (fun n j => hSource (row n) j)
        (fun n => base n z) (fun n => l n z) hY hR (fun n => hScale n z hz)
        hOne.2.2 (hSmall z hz)
    let localCut (z : C) := (hLocal z).choose
    let N := max coverCut (centers.attach.sup localCut)
    have hLocalCut (z : C) : localCut z ≤ N :=
      (Finset.le_sup (s := centers.attach) (f := localCut) (Finset.mem_attach centers z)).trans
        (le_max_right _ _)
    have hEach (z : C) : ∃ (st : ℕ → NativeCoulombStage X) (f : ℕ → E4 → ℝ),
        B2903SameChildChartSlot b X tr εg δg E Q C₃ C₆ Csec M x₀ U g
          A J e row y ρ z (radius z) N st f := by
      obtain ⟨q,G,gm,d,normal,Γ,F,aGauge,v,Ain,a,a₄,
        _,hWindow,hIntertwining,hSmooth,hMetric,hRows,hgm,hInvMeas,hΓMeas,hΓActual,
        hGram,hInv,hΓ,hAin,hJin,hF,hGauge,hGaugeDeck,hGaugeDerivative,hCoulomb,
        hRead₄,hCovariance,hForcing,hForcingRead,hEnergy,hDensity,hPlateau⟩ :=
        (hLocal z).choose_spec
      let shift (n : ℕ) := n + (N - localCut z)
      have hShift : Tendsto shift atTop atTop := tendsto_add_atTop_nat _
      have hStage (n : ℕ) : shift n + (hLocal z).choose = n + N :=
        show (n + (N - localCut z)) + localCut z = n + N from
          (Nat.add_assoc _ _ _).trans (congrArg (n + ·) (Nat.sub_add_cancel (hLocalCut z)))
      let F₀ := fun n x => curvatureRow (fun i => A n i x) (fun i j => J n i j x)
      let ξ₀ := fun n x => positiveProjectedPair (g x) (nativePairRead (F₀ n x))
      let Fg := fun n x => curvatureRow (fun i => (a n i).val.1 x) (fun j i => (a n i).val.2 j x)
      let f := fun n x => protectedCurvatureDensity (d n x) (q n) x (Fg n x)
      let st : ℕ → NativeCoulombStage X := fun n =>
        { a := a (shift n), a₄ := a₄ (shift n), aGauge := aGauge (shift n),
          rawCurvature := fun i j x => F (shift n) i j x,
          ξ := fun x p => (l (n+N) z)^2 • ξ₀ (row (n+N)) (ψ (n+N) z x) p,
          q := q (shift n), G := G (shift n), gm := gm (shift n), d := d (shift n),
          normal := normal (shift n), scale := l (n+N) z, Γ := Γ (shift n), e := eChart (n+N) z }
      refine ⟨st,f ∘ shift,1,inferInstance,
        q ∘ shift,G ∘ shift,gm ∘ shift,d ∘ shift,normal ∘ shift,Γ ∘ shift,
        F ∘ shift,aGauge ∘ shift,v ∘ shift,Ain ∘ shift,a ∘ shift,a₄ ∘ shift,
        fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_,
        fun n => hSmooth (shift n),?_,fun n => hRows (shift n),
        fun n => hgm (shift n),fun n => hInvMeas (shift n),fun n => hΓMeas (shift n),
        fun n => hΓActual (shift n),
        fun τ hτ => hShift.eventually (hGram τ hτ),
        fun τ hτ => hShift.eventually (hInv τ hτ),?_,?_,?_,?_,
        fun n => hGauge (shift n),fun n => hGaugeDeck (shift n),
        fun n => hGaugeDerivative (shift n),fun n => hCoulomb (shift n),
        fun n => hRead₄ (shift n),fun n => hCovariance (shift n),?_,?_,?_,?_,?_,?_,fun _ _ => rfl⟩
      · intro n k x
        simpa only [hStage n] using hIntertwining (shift n) k x
      · intro n
        simpa only [hStage n] using hWindow (shift n)
      · intro n x hx
        simpa only [hStage n,Function.comp_apply] using hMetric (shift n) x hx
      · intro τ hτ
        exact (hShift.eventually (hΓ τ hτ)).mono (fun _ h x hx i j k => h x hx j i k)
      · intro n i
        simpa only [hStage n,Function.comp_apply] using hAin (shift n) i
      · intro n j i
        simpa only [hStage n,Function.comp_apply] using hJin (shift n) j i
      · intro n i j
        simpa only [hStage n,Function.comp_apply] using hF (shift n) i j
      · intro n p
        simpa only [hStage n,Function.comp_apply] using hForcing (shift n) p
      · intro n
        simpa only [hStage n,Function.comp_apply] using hForcingRead (shift n)
      · intro n
        simpa only [hStage n,Function.comp_apply] using hDensity (shift n)
      · intro n
        simpa only [hStage n] using hEnergy (shift n)
      · intro n
        simpa only [hStage n,Function.comp_apply] using hPlateau (shift n)
      · intro n D hD
        exact ((hNested (n+N) z (hCenters z.property)).2.2.2 D hD).2
    choose st f hst using hEach
    let fAtlas := fun n z => if hz : z ∈ centers then f ⟨z,hz⟩ n else fun _ => 0
    refine ⟨centers,N,fAtlas,st,hCenters,hCover,fun _ _ h => Nat.add_lt_add_right h N,?_,?_⟩
    · intro n
      exact hCoverTail (n+N) ((le_max_left coverCut (centers.attach.sup localCut)).trans (by omega))
    · intro z hz
      have hF : (fun n => fAtlas n z) = f ⟨z,hz⟩ := by
        funext n
        simp only [fAtlas, dif_pos hz]
      rw [hF]
      exact hst ⟨z,hz⟩
  exact ⟨hα,hαδ,hInner,hWindows,
    the_actual_countable_consumer_uses_these_same_compact_windows b X tr εg δg E Q C₃ C₆ Csec M
      c.retainedMass x₀ U g A J e row y ρ w.scale_limit hWindows⟩

theorem the_cut_of_a_positive_atom_is_an_actual_selectable_level
    (Lpad : FiniteMeasure E4) (p : E4) (εg : ℝ)
    (hAtom : 0 < (Lpad : Measure E4) {p}) (hε : 0 < εg) :
    0 < PositiveAtomCut Lpad p εg ∧ PositiveAtomCut Lpad p εg ≤ εg^2/2 ∧
    ENNReal.ofReal (PositiveAtomCut Lpad p εg) ≤ (Lpad : Measure E4) {p} := by
  have ha : 0 < ((Lpad : Measure E4) {p}).toReal :=
    ENNReal.toReal_pos hAtom.ne' (measure_ne_top _ _)
  unfold PositiveAtomCut
  refine ⟨lt_min ha (half_pos (pow_pos hε 2)), min_le_right _ _, ?_⟩
  exact (ENNReal.ofReal_le_ofReal (min_le_left ((Lpad : Measure E4) {p}).toReal (εg^2/2))).trans
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).le

def ExactPositiveAtomQuantizedDescendant : Prop :=
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V),
    ∃ (X : Submodule ℝ (Jet 2)) (tr : BoundaryTrace 2 X)
      (εg δg E Q C₃ C₆ Csec : ℝ),
      actualTraceGraph X tr ∧ IsClosed (X : Set (Jet 2)) ∧ CompleteSpace X ∧
      0 < εg ∧ 0 < δg ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₃ ∧ 0 < C₆ ∧ 0 < Csec ∧
      ∀ (x₀ p : E4) (K₀ O U Kwin : Set E4) (θ : E4 → ℝ) (g : MetricField)
        (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (M E₀ d : ℝ) (source j : ℕ → ℕ) (Y : ℕ → E4) (s : ℕ → ℝ)
        (physical : ℕ → Measure E4) (pad : ℕ → FiniteMeasure E4) (Lpad : FiniteMeasure E4),
      let raw := fun n => nativeObservedEnergyDensity g (A (source n)) (J (source n))
      let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
      IsCompact K₀ → IsOpen O → IsOpen U → U ⊆ O → O ⊆ K₀ → x₀ ∈ U →
      Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
      g x₀ = 1 → Measurable g →
      (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
      (∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun x => g x i j) U) →
      (∀ x ∈ K₀, (g x).PosDef) →
      (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
      (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
      0 ≤ M → ActualB2150NativeProjectedEnvelope g U A J M →
      IsCompact Kwin → 0 < d → Metric.closedBall p d ⊆ interior Kwin →
      0 ≤ E₀ → (∀ n, (∫ x, e (source n) x) ≤ E₀) →
      StrictMono j → Tendsto Y atTop (𝓝 x₀) → Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) →
      0 < (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      (Lpad : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ ∧
      let δp := PositiveAtomCut Lpad p εg
      δp = min ((Lpad : Measure E4) {p}).toReal (εg^2/2) ∧ 0 < δp ∧
      ENNReal.ofReal δp ≤ (Lpad : Measure E4) {p} ∧
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U δp j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < δp ∧
        (∀ n, ENNReal.ofReal (δp/2) ≤ (pad (c.observed n) : Measure E4)
          (Metric.closedBall p (c.observedRadius n))) ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903SameChildCompactWindows b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass
          x₀ U g A J e row y ρ ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        ∀ t : ℕ → ℕ, StrictMono t →
        ∃ (ν : Measure E4) (k : ℤ),
          RetainedQuantumOf b X δg E Q C₃ C₆ Csec M E₀ U g A J e source j Y s
            pad Lpad p d c t ν k ∧
          k < 0 ∧ 4 * Real.pi ^ 2 * (-(k : ℝ)) = (ν Set.univ).toReal ∧
          4 * Real.pi ^ 2 ≤ (ν Set.univ).toReal ∧
          ν Set.univ ≤ (Lpad : Measure E4) {p} ∧
          ((Lpad : Measure E4) {p}).toReal ≤ E₀

theorem every_actual_positive_interior_atom_pays_for_its_retained_quantized_descendant :
    ExactPositiveAtomQuantizedDescendant := by
  classical
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    every_smaller_actual_retained_input_supplies_the_same_physical_windows m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨hI,hEq,hNN,_⟩ := actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature
    K₀ O U θ g A J source hK₀ hU (hUO.trans hOK) hθ hθBounds hθOne hgCont hgPos hWeak hLp
  have hTot : (Lpad : Measure E4) Set.univ ≤ ENNReal.ofReal E₀ := by
    by_contra! hn
    obtain ⟨n,h⟩ := (d231_finite_open_eventual_lower hPadWeak isOpen_univ hn).exists
    have hb := the_original_rescaled_physical_measure_keeps_its_energy_cap e
      (source ∘ j) Y s n E₀ (hI (j n)).1 (hNN (j n)) (hCap (j n))
    rw [hPad n,hPhys n,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
    apply not_lt_of_ge hb
    exact lt_of_lt_of_le h (measure_mono (Set.subset_univ Kwin))
  let δp := PositiveAtomCut Lpad p εg
  obtain ⟨hpos,hδε,hδatom⟩ := the_cut_of_a_positive_atom_is_an_actual_selectable_level
    Lpad p εg hAtom hε
  obtain ⟨w⟩ := the_given_original_retained_atom_selects_its_same_coulomb_child_record
    x₀ p Kwin U δp d E₀ j Y s raw (e ∘ source) physical pad Lpad
    hKwin hpos hd hDisk hE₀ hj hY hs hsPos hδatom hPadWeak
    (fun n => (hI n).1) hNN hCap hEq hPhys hPad hRead
  obtain ⟨hα,hαδ,hInner,hWindows,hCount⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M source j Y s pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce δp hpos hδε w
  let c := w.parameter
  let row := source ∘ c.physicalRow j
  let y := c.center Y s
  let ρ := c.scale s
  have hOverlap := the_same_original_child_keeps_its_positive_anchor_and_its_actual_overlaps
    b X tr εg δg E Q C₃ C₆ Csec M c.retainedMass x₀ U g A J e row y ρ hCount
    hGraph hδ.le hE.le hQ hC₃.le hC₆.le hCsec.le hM (fun n => (w.exact_scale_chart n).2.1)
    hα (fun n => (hI (c.physicalRow j n)).1) (fun n => hNN (c.physicalRow j n)) hInner
  obtain ⟨d₀,C,hC,hCover,hChoose⟩ :=
    the_same_original_positive_child_overlap_keeps_its_genuine_covariant_curvature
      b X δg E Q C₃ C₆ Csec M c.retainedMass U g A J e row y ρ hOverlap
  refine ⟨hTot,rfl,hpos,hδatom,w,hα,hαδ,fun n => (w.observed_ball n).2.2.2.2,
    hInner,hWindows,hCount,?_⟩
  intro t ht
  obtain ⟨i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,hLower,hPos,hRelative,hScalar⟩ :=
    hChoose t ht
  let absolute := fun n => t (r (q n)) + C.sup d₀.N
  obtain ⟨a,L,H,DH,ν,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hQuant⟩ :=
    the_exact_retained_native_child_has_its_same_quantized_signed_charge
      b δg E Q C₃ C₆ Csec M E₀ U g A J e row y ρ d₀ absolute startC G i hRelative hPos
      (fun n => (w.exact_scale_chart n).2.1) (fun n => (hI (c.physicalRow j n)).1)
      (fun n => hNN (c.physicalRow j n)) (fun n => hCap (c.physicalRow j n))
  have hSave := hQuant
  obtain ⟨C₁,ρ₁,η₁,κ₁,k,hC₁,hρ₁,hη₁,hEach,hStable,_,_,hCharge,hNegative,hLowerQ,hTotalQ⟩ := hQuant
  let seq := fun n => absolute (a n)
  let pre := fun n => B2916OriginalRescaledPhysicalMeasure e row y ρ (seq n)
  let B := fun l => B2916ProtectedBaseSet (d₀.z l)
  have hseq : StrictMono seq := by
    intro u v huv
    exact Nat.add_lt_add_right (ht (hr (hq (ha huv)))) _
  have hl : Tendsto (pad ∘ c.parentAt ∘ seq) atTop (𝓝 Lpad) :=
    w.exact_same_pad_limit.comp hseq.tendsto_atTop
  have hBm (l : B2904Index) : MeasurableSet (B l) := by
    dsimp only [B]
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.isClosed_closedBall.measurableSet
  have hTests (I : Finset B2904Index) :
      let D := ⋃ l ∈ I, B l
      Tendsto (fun n => pre n D) atTop (𝓝 (ν D)) ∧
      ν D ≤ (Lpad : Measure E4) {p} ∧
      ∀ a₀ : ℝ, 0 < a₀ → a₀ ≤ d →
        ∀ᶠ n in atTop, c.parentChart (seq n) '' D ⊆ Metric.closedBall p a₀ ∧
          pre n D ≤ (pad (c.parentAt (seq n)) : Measure E4) (Metric.closedBall p a₀) := by
    let D := ⋃ l ∈ I, B l
    have hD : MeasurableSet D := MeasurableSet.biUnion I.countable_toSet (fun l _ => hBm l)
    have hlim := every_borel_subset_of_a_finite_test B pre ν hBm hTest I D hD (Set.Subset.rfl)
    have hup (a₀ : ℝ) (ha₀ : 0 < a₀) (ha₀d : a₀ ≤ d) :
        ∀ᶠ n in atTop, c.parentChart (seq n) '' D ⊆ Metric.closedBall p a₀ ∧
          pre n D ≤ (pad (c.parentAt (seq n)) : Measure E4) (Metric.closedBall p a₀) := by
      have hinside : Metric.closedBall p a₀ ⊆ Kwin :=
        (Metric.closedBall_subset_closedBall ha₀d).trans (hDisk.trans interior_subset)
      filter_upwards [hseq.tendsto_atTop.eventually
        (finite_chart_images_shrink_to_parent c d₀.z I p a₀
          w.parent_center_limit w.parent_scale_limit ha₀)] with n hn
      exact ⟨hn,actual_rescaled_mass_below_same_pad c e source j Y s physical pad Kwin
        (seq n) D p a₀ hD (hsPos _) (w.exact_scale_chart _).2.1
        (w.exact_scale_chart _).2.2.2 (hPhys _) (hPad _) hn hinside⟩
    refine ⟨hlim,?_,hup⟩
    exact late_tests_are_charged_to_the_singleton (pad ∘ c.parentAt ∘ seq) Lpad p d
      (fun n => pre n D) (ν D) hd hl hlim
      (fun a₀ ha₀ ha₀d => (hup a₀ ha₀ ha₀d).mono fun _ h => h.2)
  have hAll : ν Set.univ ≤ (Lpad : Measure E4) {p} := by
    refine the_full_mass_is_the_budget_of_the_same_finite_tests B ν _ hBm ?_
      (fun I => (hTests I).2.1)
    intro u
    obtain ⟨l,hl'⟩ := d₀.cover u
    refine ⟨l,?_⟩
    dsimp only [B]
    rw [the_actual_closed_native_test_chart_has_its_protected_base_ball]
    exact Metric.ball_subset_closedBall hl'
  have hAtomCap : ((Lpad : Measure E4) {p}).toReal ≤ E₀ := by
    have hm : (Lpad : Measure E4) {p} ≤ ENNReal.ofReal E₀ :=
      (measure_mono (Set.subset_univ _)).trans hTot
    simpa only [ENNReal.toReal_ofReal hE₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hCharge' : 4 * Real.pi ^ 2 * (-(k : ℝ)) = (ν Set.univ).toReal := by
    rw [mul_comm]
    exact ((div_eq_iff (by positivity : (4 : ℝ) * Real.pi ^ 2 ≠ 0)).mp hCharge).symm
  refine ⟨ν,k,?_,hNegative,hCharge',hLowerQ,hAll,hAtomCap⟩
  refine ⟨d₀,C,hC,hCover,i,j₁,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,
    hLower,hPos,hRelative,hScalar,a,L,H,DH,ha,hLG,hN,hL,hFweak,hDH,hDesc,hMassCap,hFinite,
    hAnchor,hAnchorPos,hRestrict,hTest,idx,Gu,Av,Fg,hAt,hAt0,hGu,hGlued,hAv,hAm,hF,hASD,
    hGlue,hEcont,hEint,hMeasure,hIntegral,hPositive,hBound,hNonflat,hInv,hSave,?_,
    hseq,w.physical_strict.comp hseq,hl,hTests⟩
  intro upper hu
  obtain ⟨r₀,r₁,η₀,η₁',C₀,k',hr₁,hord,hu',he₀,he₁,hC₀,hk',heq,hsp₀,hsp₁,hcm₀,hcm₁⟩ :=
    the_same_negative_degree_is_read_on_two_distinct_later_native_spheres
      Av Fg ν E₀ hSave upper hu
  have hkr : (k' : ℝ) = (k : ℝ) := neg_injective (heq.symm.trans hCharge)
  have hkk : k' = k := by exact_mod_cast hkr
  subst k'
  exact ⟨r₀,r₁,η₀,η₁',C₀,hr₁,hord,hu',he₀,he₁,hC₀,hNegative,hCharge,hsp₀,hsp₁,hcm₀,hcm₁⟩

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``every_smaller_actual_retained_input_supplies_the_same_physical_windows
  let some (.thmInfo info) := env.find? decl | throwError "B2975 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalGoodCoulombWindowsAdvanceOnTheirActualTail.the_same_actual_good_physical_deck_windows_use_their_true_shift, 2),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD.actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature, 18),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas.the_same_retained_child_has_its_compact_cutoff_mass, 16),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas.the_actual_compact_cover_sums_its_same_child_masses, 9),
    (``KnotHolonomy.ProofExecution20261113.OriginalGoodCoverHasItsCommonPhysicalChartTail.the_actual_nested_affine_chart_keeps_its_own_energy, 8),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD.actualOriginalOneSheetChildSuppliesItsNativeDeckRows, 5),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas.the_actual_countable_consumer_uses_these_same_compact_windows, 24)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2975 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2975_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2975 unexpected axioms {decl} {axs}"
  logInfo m!"B2975_STD3 {decl} {axs}"

open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``every_actual_positive_interior_atom_pays_for_its_retained_quantized_descendant
  let some (.thmInfo info) := env.find? decl | throwError "B2975 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``every_smaller_actual_retained_input_supplies_the_same_physical_windows, 2),
    (``the_cut_of_a_positive_atom_is_an_actual_selectable_level, 5),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD.the_given_original_retained_atom_selects_its_same_coulomb_child_record, 33),
    (``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap.the_same_original_child_keeps_its_positive_anchor_and_its_actual_overlaps, 36),
    (``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap.the_same_original_positive_child_overlap_keeps_its_genuine_covariant_curvature, 20),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge.the_exact_retained_native_child_has_its_same_quantized_signed_charge, 30),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedChildHasItsSameQuantizedSignedCharge.the_same_negative_degree_is_read_on_two_distinct_later_native_spheres, 7),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD.actualOriginalSampledNativeCutoffReadsItsOwnProtectedCurvature, 18),
    (``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure.the_original_rescaled_physical_measure_keeps_its_energy_cap, 9),
    (``d231_finite_open_eventual_lower, 7),
    (``KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasOneFinitePositivePhysicalEnergyMeasure.the_actual_closed_native_test_chart_has_its_protected_base_ball, 1),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.every_borel_subset_of_a_finite_test, 9),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.finite_chart_images_shrink_to_parent, 8),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.actual_rescaled_mass_below_same_pad, 21),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.late_tests_are_charged_to_the_singleton, 10),
    (``KnotHolonomy.ProofExecution20261113.OriginalRetainedQuantumIsChargedToItsOwnParentAtom.the_full_mass_is_the_budget_of_the_same_finite_tests, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B2975 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B2975_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B2975 unexpected axioms {decl} {axs}"
  logInfo m!"B2975_STD3 {decl} {axs}"

#print axioms every_actual_positive_interior_atom_pays_for_its_retained_quantized_descendant
end KnotHolonomy.ProofExecution20261113.OriginalEveryPositiveInteriorAtomHasItsActualQuantizedDescendant
