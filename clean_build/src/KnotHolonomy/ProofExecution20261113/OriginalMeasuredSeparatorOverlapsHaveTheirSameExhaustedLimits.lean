import KnotHolonomy.ProofExecution20261113.OriginalSynchronizedSeparatorGaugesKeepTheirMeasuredOverlaps
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalMeasuredSeparatorOverlapsHaveTheirSameExhaustedLimits

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (MatrixOverlapJet onAmbient the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
  (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf
   the_actual_open_overlap_has_its_own_compact_exhaustion
   the_actual_overlap_jets_have_one_subsequence_on_their_whole_exhaustions
   the_actual_exhausted_overlap_limits_keep_the_whole_literal_affine_cocycle)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_charts_identify_their_common_point)
open OriginalSynchronizedSeparatorGaugesKeepTheirMeasuredOverlaps
  (the_same_synchronized_separator_gauges_keep_their_measured_overlaps)

private theorem agy199_compact_window {W K : Set E4} {Kex : ℕ → Set E4}
    (hEx : IsActualOverlapCompactExhaustion W Kex)
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ j, K ⊆ interior (Kex j) := by
  classical
  have hCover : K ⊆ ⋃ j, interior (Kex j) :=
    fun x hx => mem_iUnion.mpr (hEx.2 x (hKW hx))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun j => interior (Kex j))
    (fun _ => isOpen_interior) hCover
  have hMono : Monotone (fun j => interior (Kex j)) :=
    monotone_nat_of_le_succ fun j => interior_subset.trans (hEx.1 j).2.2
  refine ⟨s.sup id, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hjs, hjx⟩ := mem_iUnion.mp hj
  exact hMono (Finset.le_sup (f := id) hjs) hjx

private theorem agy199_restrict_six {K C : Set E4} {f : ℕ → E4 → Matrix2}
    {F G : E4 → Matrix2} (hC : MeasurableSet C) (hCK : C ⊆ K) (hFG : EqOn F G C)
    (hLim : Tendsto (fun n => eLpNorm (fun x => f n x - F x) 6 (volume.restrict K))
      atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => f n x - G x) 6 (volume.restrict C))
      atTop (𝓝 0) := by
  have hμ : (volume : Measure E4).restrict C ≤ volume.restrict K :=
    Measure.restrict_mono hCK le_rfl
  have hAe : F =ᵐ[(volume : Measure E4).restrict C] G :=
    (ae_restrict_mem hC).mono hFG
  refine tendsto_const_nhds.squeeze hLim (fun _ => bot_le) fun n => ?_
  rw [← eLpNorm_congr_ae (hAe.mono fun x hx => congrArg (fun z => f n x - z) hx)]
  exact eLpNorm_mono_measure _ hμ

private theorem agy199_su2_continuous_on {W : Set E4}
    {H : E4 → Matrix2} {G : E4 → SU2} (hH : ContinuousOn H W)
    (hG : ∀ x ∈ W, (G x : Matrix2) = H x) : ContinuousOn G W := by
  rw [continuousOn_iff_continuous_domRestrict] at hH ⊢
  apply continuous_induced_rng.mpr
  exact hH.congr fun x => (hG x x.property).symm

theorem the_same_measured_separator_overlaps_have_their_exhausted_limits :
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (centers : Finset KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (radius : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (Y : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (s : ℕ → ℝ)
    (ι tail τ : ℕ → ℕ)
    (A : ℕ → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V) (J : ℕ → Fin 4 → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (e : ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V)
    (X : Submodule ℝ (KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.Jet 2)) (δ E Q C₃ C₆ C_sec M : ℝ),
    let I := ↥(centers : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
    let U := Metric.ball (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (1 / 8)
    let Kchart := Metric.closedBall (0 : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) (5 / 32)
    let μK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict Kchart
    let k := ι ∘ tail ∘ τ
    let center := fun n (c : I) => Y (tail (τ n)) + s (tail (τ n)) • c.val
    let scale := fun n (c : I) => s (tail (τ n)) * radius c.val
    let ψ := fun n c (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => center n c + scale n c • x
    let T := fun (c d : I) (x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4) => (radius d.val)⁻¹ • (c.val + radius c.val • x - d.val)
    let W := fun c d => U ∩ T c d ⁻¹' U
    let F₀ := fun n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => A n i x) (fun j i => J n j i x)
    let eChart := fun n c x => (scale n c)^4 * e (k n) (ψ n c x)
    (∀ c : I, 0 < radius c.val) → (∀ n, 0 < s n) →
    StrictMono tail → StrictMono τ →
    0 ≤ δ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
    ∀ (d : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ) (aGauge : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2)
      (g : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.GaugeSecondJet)
      (a : I → ℕ → Fin 4 → X) (a₄ : I → ℕ → Fin 4 → Lp KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.V 4 KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ)
      (f : I → ℕ → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → ℝ)
      (v : I → ℕ → Fin m → Fin 4 → (Kchart →ᵇ ℝ))
      (vLim : I → Fin m → Fin 4 → (Kchart →ᵇ ℝ)),
    let aRead := fun c n i x => ((a c (τ n) i).val.1 x)
    let jRead := fun c n j i x => ((a c (τ n) i).val.2 j x)
    let Fg := fun c n x => KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow (fun i => aRead c n i x) (fun j i => jRead c n j i x)
    (∀ c n, ‖a₄ c (τ n)‖ ≤ δ ∧
      KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombGaugeGivesItsActualPhysicalW16.SamePhysicalLocalW16 b (a c (τ n)) (a₄ c (τ n)) (d c (τ n)) E 8 Q C₃ C₆ C_sec M) →
    (∀ c n, KnotHolonomy.ProofExecution20261113.OriginalH1GaugeHasItsActualWeakSecondJet.weakMatrixSecond (g c (τ n)) ∧
      (fun x : KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 => (g c (τ n)).1 x) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] fun x => (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i,
      (g c (τ n)).2.1 i x =
        (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) * KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (scale n c • A (k n) i (ψ n c x)) -
          KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.matrixRead (aRead c n i x) * (aGauge c (τ n) x : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) →
    (∀ c n z i, ∀ᵐ x ∂μK, ∀ hx : x ∈ Kchart,
      v c n z i ⟨x,hx⟩ = KnotHolonomy.ProofExecution20261113.OriginalCoulombGraphKeepsItsActualPhysicalColorJets.colorRead b z (aRead c n i x)) →
    (∀ c z i, Tendsto (fun n => v c n z i) atTop (𝓝 (vLim c z i))) →
    (∀ c n, ∀ᵐ x ∂KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ, ∀ i j,
      Fg c n x i j =
        KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (aGauge c (τ n) x) ((scale n c)^2 • F₀ (k n) (ψ n c x) i j)) →
    (∀ c n, f c (τ n) =ᵐ[KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.μ] eChart n c) →
    (∀ c n, Integrable (eChart n c) (volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)) →
    let rel := fun n c d x => aGauge c (τ n) x * (aGauge d (τ n) (T c d x))⁻¹
    let h := fun n c d => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapGaugeValue (aGauge c (τ n)) (aGauge d (τ n) ∘ T c d)
    let aR := fun c d n i x => (radius c.val / radius d.val) • aRead d n i (T c d x)
    let jR := fun c d n j i x => (radius c.val / radius d.val)^2 • jRead d n j i (T c d x)
    (StrictMono ι → StrictMono k) ∧
    (∀ n c d x, ψ n d (T c d x) = ψ n c x ∧ scale n c / scale n d = radius c.val / radius d.val) ∧
    (∀ c d, IsOpen (W c d) ∧ T c d '' W c d = W d c) ∧
    (∀ n c x, T c c x = x ∧ h n c c x = 1) ∧
    (∀ n c d l x, T d l (T c d x) = T c l x ∧ h n c d x * h n d l (T c d x) = h n c l x) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)), ∀ i j,
      Fg c n x i j = (radius c.val / radius d.val)^2 • KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.actualAd (rel n c d x) (Fg d n (T c d x) i j)) ∧
    (∀ n c d, ∀ᵐ x ∂((volume : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4).restrict (W c d)),
      f c (τ n) x = (radius c.val / radius d.val)^4 * f d (τ n) (T c d x)) ∧
    (∀ n c d B, MeasurableSet B → B ⊆ W c d →
      (∫ x in B, f c (τ n) x) = ∫ x in T c d '' B, f d (τ n) x) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n c d,
      let ν : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict (W c d)
      KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeW26 (W c d) (h n c d) (aRead c n) (aR c d n) (jRead c n) (jR c d n) ∧
      (eLpNorm (h n c d) 6 ν).toReal ≤ C ∧
      (∀ i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow (h n c d) (aRead c n) (aR c d n) i) 6 ν).toReal ≤ C) ∧
      ∀ j i, (eLpNorm (KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeSecondRow (h n c d) (aRead c n) (aR c d n)
        (jRead c n) (jR c d n) j i) 6 ν).toReal ≤ C) ∧
    ∀ (σ₀ : ℕ → ℕ), StrictMono σ₀ →
      let Wp := fun cd : I × I => W cd.1 cd.2
      let hp := fun (cd : I × I) n => h n cd.1 cd.2
      let Dp := fun (cd : I × I) n => KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge.overlapRelativeRow
        (hp cd n) (aRead cd.1 n) (aR cd.1 cd.2 n)
      ∃ (r : ℕ → ℕ) (Kex : (I × I) → ℕ → Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4)
        (L : (cd : I × I) → (n : ℕ) → KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence.OverlapWindowLimit (Kex cd n))
        (H : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (D : (I × I) → Fin 4 → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)
        (G : (I × I) → KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 → KnotHolonomy.Analysis.SU2BoundaryPlane.SU2),
        let q := σ₀ ∘ r
        StrictMono r ∧ StrictMono q ∧ StrictMono (τ ∘ q) ∧
        (StrictMono ι → StrictMono (k ∘ q)) ∧
        (∀ cd, KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.IsActualOverlapCompactExhaustion (Wp cd) (Kex cd)) ∧
        KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits.ExhaustedOverlapRowsOf Wp Kex
          (fun cd => hp cd ∘ q) (fun cd => Dp cd ∘ q) L H D ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd → ∃ j, K ⊆ interior (Kex cd j)) ∧
        (∀ cd (K : Set KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4), IsCompact K → K ⊆ Wp cd →
          let νK : Measure KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate.E4 := volume.restrict K
          Tendsto (fun n => eLpNorm (fun x => hp cd (q n) x - H cd x) 6 νK) atTop (𝓝 0) ∧
          ∀ i, Tendsto (fun n => eLpNorm (fun x => Dp cd (q n) i x - D cd i x) 6 νK) atTop (𝓝 0)) ∧
        (∀ cd x, x ∈ Wp cd → ((G cd x : KnotHolonomy.Analysis.SU2BoundaryPlane.SU2) : KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = H cd x) ∧
        (∀ cd, ContinuousOn (G cd) (Wp cd)) ∧
        (∀ c x, x ∈ W c c → G (c,c) x = 1) ∧
        (∀ c d l x, x ∈ W c d → T c d x ∈ W d l → x ∈ W c l →
          G (c,d) x * G (d,l) (T c d x) = G (c,l) x) ∧
        (∀ c d x, x ∈ W c d → G (d,c) (T c d x) = (G (c,d) x)⁻¹) ∧
        (∀ n c d B, MeasurableSet B → B ⊆ W c d →
          (∫ x in B, f c (τ (q n)) x) = ∫ x in T c d '' B, f d (τ (q n)) x) := by
  classical
  intro centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
    I U Kchart μK k center scale ψ T W F₀ eChart
    hRadius hs hTail hτ hδ hQ hC₃ hC₆
    dm aGauge g a a₄ f v vLim aRead jRead Fg
    hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable rel h aR jR
  letI : Fintype I := centers.finite_toSet.fintype
  obtain ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy,
      hMass, hBound⟩ :=
    the_same_synchronized_separator_gauges_keep_their_measured_overlaps
      centers radius Y s ι tail τ A J e m b X δ E Q C₃ C₆ C_sec M
      hRadius hs hTail hτ hδ hQ hC₃ hC₆ dm aGauge g a a₄ f v vLim
      hW16 hGauge hSource hReps hLimit hConjugate hDensity hIntegrable
  refine ⟨hk, hPhysical, hGeom, hSelf, hCompose, hCurvature, hEnergy, hMass, hBound, ?_⟩
  intro σ₀ hσ₀ Wp hp Dp
  let Qp := fun (cd : I × I) n =>
    overlapRelativeSecondRow (hp cd n) (aRead cd.1 n) (aR cd.1 cd.2 n)
      (jRead cd.1 n) (jR cd.1 cd.2 n)
  have hOpen (cd : I × I) : IsOpen (Wp cd) := (hGeom cd.1 cd.2).1
  choose Kex hKex using fun cd : I × I =>
    the_actual_open_overlap_has_its_own_compact_exhaustion (Wp cd) (hOpen cd)
  obtain ⟨C, hC, hBounds⟩ := hBound
  have hJet (cd : I × I) (n : ℕ) :
      MatrixOverlapJet (Wp cd) (hp cd n) (Dp cd n) (Qp cd n) :=
    the_same_actual_relative_gauge_is_its_ordered_matrix_overlap_jet
      (Wp cd) (hp cd n) (aRead cd.1 n) (aR cd.1 cd.2 n)
      (jRead cd.1 n) (jR cd.1 cd.2 n) (hBounds n cd.1 cd.2).1
  obtain ⟨r, L, H, D, hr, hRows⟩ :=
    the_actual_overlap_jets_have_one_subsequence_on_their_whole_exhaustions
      (I × I) Wp Kex (fun cd => ⟨hOpen cd, hKex cd⟩)
      hp Dp Qp C hC hJet
      (fun cd n => (hBounds n cd.1 cd.2).2.1)
      (fun cd n i => (hBounds n cd.1 cd.2).2.2.1 i)
      (fun cd n j i => (hBounds n cd.1 cd.2).2.2.2 j i) σ₀ hσ₀
  let q := σ₀ ∘ r
  have hq : StrictMono q := hσ₀.comp hr
  let z := fun c d : I => (radius d.val)⁻¹ • (c.val - d.val)
  let ρ := fun c d : I => radius c.val / radius d.val
  have hAffine (c d : I) (x : E4) : T c d x = z c d + ρ c d • x :=
    ((the_actual_affine_charts_identify_their_common_point c.val d.val (radius c.val)
      (radius d.val) (hRadius c) (hRadius d)).2.2.1 x).2
  have hStageSU (n : ℕ) (c d : I) (x : E4) (_ : x ∈ Wp (c,d)) :
      (hp (c,d) ∘ q) n x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    exact (aGauge c (τ (q n)) x * (aGauge d (τ (q n)) (T c d x))⁻¹ : SU2).property
  have hStageTriple (n : ℕ) (c d l : I) (x : E4)
      (_ : x ∈ Wp (c,d)) (_ : z c d + ρ c d • x ∈ Wp (d,l)) (_ : x ∈ Wp (c,l)) :
      (hp (c,d) ∘ q) n x * (hp (d,l) ∘ q) n (z c d + ρ c d • x) =
        (hp (c,l) ∘ q) n x := by
    rw [← hAffine c d x]
    exact (hCompose (q n) c d l x).2
  obtain ⟨hSU, hOne, hTriple⟩ :=
    the_actual_exhausted_overlap_limits_keep_the_whole_literal_affine_cocycle
      I Wp Kex z ρ (fun c d => ⟨hOpen (c,d), hKex (c,d)⟩)
      (fun c d => div_pos (hRadius c) (hRadius d))
      (fun cd => hp cd ∘ q) (fun cd => Dp cd ∘ q) L H D hRows hStageSU
      (fun n c x _ => (hSelf (q n) c x).2) hStageTriple
  let G (cd : I × I) (x : E4) : SU2 :=
    if hx : x ∈ Wp cd then ⟨H cd x, hSU cd.1 cd.2 x hx⟩ else 1
  have hG (cd : I × I) (x : E4) (hx : x ∈ Wp cd) :
      (G cd x : Matrix2) = H cd x := by
    simp only [G, dif_pos hx]
  have hGOne (c : I) (x : E4) (hx : x ∈ W c c) : G (c,c) x = 1 := by
    apply Subtype.ext
    change (G (c,c) x : Matrix2) = 1
    rw [hG (c,c) x hx]
    exact hOne c x hx
  have hGTriple (c d l : I) (x : E4)
      (hx : x ∈ W c d) (hy : T c d x ∈ W d l) (hz : x ∈ W c l) :
      G (c,d) x * G (d,l) (T c d x) = G (c,l) x := by
    apply Subtype.ext
    change (G (c,d) x : Matrix2) * (G (d,l) (T c d x) : Matrix2) = (G (c,l) x : Matrix2)
    rw [hG (c,d) x hx, hG (d,l) (T c d x) hy, hG (c,l) x hz, hAffine c d x]
    apply hTriple c d l x hx _ hz
    change z c d + ρ c d • x ∈ Wp (d,l)
    rw [← hAffine c d x]
    exact hy
  have hGInv (c d : I) (x : E4) (hx : x ∈ W c d) :
      G (d,c) (T c d x) = (G (c,d) x)⁻¹ := by
    have hy : T c d x ∈ W d c := by
      have hImage : T c d '' W c d = W d c := (hGeom c d).2
      exact hImage ▸ (show T c d x ∈ T c d '' W c d from ⟨x, hx, rfl⟩)
    have hz : x ∈ W c c := by
      change x ∈ U ∩ T c c ⁻¹' U
      refine ⟨hx.1, ?_⟩
      change T c c x ∈ U
      have hh : T c c x = x := (hSelf 0 c x).1
      rw [hh]
      exact hx.1
    have hProd : G (c,d) x * G (d,c) (T c d x) = 1 :=
      (hGTriple c d c x hx hy hz).trans (hGOne c x hz)
    calc
      G (d,c) (T c d x) = (G (c,d) x)⁻¹ * (G (c,d) x * G (d,c) (T c d x)) := by
        simp [← mul_assoc]
      _ = (G (c,d) x)⁻¹ := by rw [hProd, mul_one]
  have hCover (cd : I × I) (K : Set E4) (hK : IsCompact K) (hKW : K ⊆ Wp cd) :
      ∃ j, K ⊆ interior (Kex cd j) :=
    agy199_compact_window (hKex cd) hK hKW
  have hContinuous (cd : I × I) : ContinuousOn (G cd) (Wp cd) :=
    agy199_su2_continuous_on (hRows.2.1 cd) (hG cd)
  refine ⟨r, Kex, L, H, D, G, hr, hq, hτ.comp hq, fun hι => (hk hι).comp hq,
    hKex, hRows, hCover, ?_, hG, hContinuous, hGOne, hGTriple, hGInv,
    fun n c d B hB hBW => hMass (q n) c d B hB hBW⟩
  intro cd K hK hKW νK
  obtain ⟨j, hj⟩ := hCover cd K hK hKW
  have hWindow : OverlapWindowLimitOf (hp cd ∘ q) (Dp cd ∘ q) (L cd j) := hRows.1 cd j
  rcases hWindow with ⟨_, _, _, _, _, _, _, _, _, hValue, hFirst⟩
  refine ⟨agy199_restrict_six hK.isClosed.measurableSet (hj.trans interior_subset)
      ((hRows.2.2.2.1 cd j).mono hj) hValue, fun i => ?_⟩
  exact agy199_restrict_six hK.isClosed.measurableSet (hj.trans interior_subset)
    ((hRows.2.2.2.2 cd j i).mono hj) (hFirst i)

end KnotHolonomy.ProofExecution20261113.OriginalMeasuredSeparatorOverlapsHaveTheirSameExhaustedLimits
