import KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualNativeOverlap
import KnotHolonomy.ProofExecution20261113.OriginalStageGaugeCarriesItsActualNativeConnectionAndCurvatureLimits
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8500000

namespace KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField Ball μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet actualTraceGraph)
open OriginalBallMetricsShareTheSameNormalGraphsAndCriticalValues (BoundaryTrace)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf NativeCoulombStageBounds stageCurvature)
open OriginalCountableThresholdChildHasItsActualPositiveNativeChart
  (B2904Index B2904K B2904O B2904P B2904Scale B2904PhysicalChart B2904SamePhysicalChartRow B2904LimitMass)
open OriginalThresholdChildHasItsActualNativeOverlap
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead actualAd curvatureRow the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit (actualCommonLimitCurvature)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor)
open OriginalStageGaugeCarriesItsActualNativeConnectionAndCurvatureLimits
  (the_actual_stage_native_curvature_conjugates_keep_their_same_strong_two_limit)
open OriginalCoulombOverlapExhaustionHasItsActualGlobalLimits
  (IsActualOverlapCompactExhaustion ExhaustedOverlapRowsOf)
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
  (OverlapWindowLimit OverlapWindowLimitOf)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (MatrixRep onAmbient the_actual_window_matrix_representatives_restrict_to_the_same_values)
open OriginalCoulombOverlapHasItsActualRelativeGauge (overlapGaugeValue overlapRelativeRow)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)
open OriginalNativeAtlasLimitSuppliesItsActualSmallWindowRows (nativeLimitValue)
open private matrixReadLinear strong_two_mapped_pullback from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbitCurvatureKeepsItsActualStrongTwoRows

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- This is the literal equal-radius translation of the original pair, not an
extra measure-preserving hypothesis on an arbitrary change of chart. -/
private theorem nativeTranslationOnAnyMeasuredSubset
    (z : B2904Index → E4) (i j : B2904Index) (D : Set E4)
    (hD : MeasurableSet D) :
    MeasurableEmbedding (B2907Transition z i j) ∧
      MeasurePreserving (B2907Transition z i j)
        ((volume : Measure E4).restrict D)
        ((volume : Measure E4).restrict ((B2907Transition z i j) '' D)) := by
  have heq : (fun x : E4 => (8 : ℝ) • (z i - z j) + (1 : ℝ) • x) =
      B2907Transition z i j := by funext x; simp [B2907Transition]
  obtain ⟨hEmb,_,hMap,_⟩ :=
    the_actual_affine_overlap_measure_has_its_fourth_power_factor
      ((8 : ℝ) • (z i-z j)) 1 D (by norm_num) hD
  rw [heq] at hEmb hMap
  exact ⟨hEmb, hEmb.measurable, by
    simpa only [one_pow, inv_one, ENNReal.ofReal_one, one_smul] using hMap⟩

private theorem nativeReadAdjointMultiply (u v : SU2) (x : V) :
    actualAd (u * v) x = actualAd u (actualAd v x) := by
  obtain ⟨hInjective, _, _, _, hRead⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  apply hInjective
  rw [hRead, hRead, hRead, _root_.mul_inv_rev]
  change ((u : Matrix2) * (v : Matrix2)) * matrixRead x *
      (((v⁻¹ : SU2) : Matrix2) * ((u⁻¹ : SU2) : Matrix2)) =
    (u : Matrix2) * ((v : Matrix2) * matrixRead x * ((v⁻¹ : SU2) : Matrix2)) *
      ((u⁻¹ : SU2) : Matrix2)
  simp only [mul_assoc]

/-- Native finite-stage covariance on the identical absolute row. Both raw
curvature reads here are the originally rescaled quantity at one physical
child point. Separate gauge covariance follows from the checked stage bounds. -/
theorem the_actual_aligned_child_stage_has_its_same_relative_curvature
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (i j : B2904Index) (n : ℕ)
    (hi : d.N i ≤ absolute n) (hj : d.N j ≤ absolute n) :
    let S := B2907AbsoluteStage d.N absolute d.stage
    let T := B2907Transition d.z i j
    let H := B2907Gauge d.z S (i,j) n
    ∀ᵐ x ∂((volume : Measure E4).restrict (B2907Overlap d.z i j)), ∀ a c : Fin 4,
      matrixRead (stageCurvature (S i n) x a c) =
        H x * matrixRead (stageCurvature (S j n) (T x) a c) * (H x)ᴴ := by
  intro S T H
  let W := B2907Overlap d.z i j
  have hW : MeasurableSet W :=
    (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage
      (show Continuous T from continuous_const.add continuous_id))).measurableSet
  have hWB : W ⊆ Ball :=
    Set.inter_subset_left.trans (Metric.ball_subset_ball (by norm_num))
  have hTWB : T '' W ⊆ Ball := by
    rintro _ ⟨x,hx,rfl⟩
    exact Metric.ball_subset_ball (by norm_num : (1/8 : ℝ) ≤ 1) hx.2
  obtain ⟨hEmb,hMP⟩ := nativeTranslationOnAnyMeasuredSubset d.z i j W hW
  have hStage (v : B2904Index) :
      ∀ᵐ x ∂μ, ∀ a c : Fin 4,
        stageCurvature (S v n) x a c =
          actualAd ((S v n).aGauge x) ((S v n).rawCurvature a c x) := by
    obtain ⟨_,_,_,_,hBounds⟩ := d.bounds v
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hCurv,_⟩ := hBounds (absolute n-d.N v)
    exact hCurv
  let Fraw := fun x => curvatureRow (fun a => A (row (absolute n)) a x)
    (fun a c => J (row (absolute n)) a c x)
  have hRaw (v : B2904Index) (hv : d.N v ≤ absolute n) :
      ∀ᵐ x ∂μ, ∀ a c : Fin 4, (S v n).rawCurvature a c x =
        (B2904Scale ρ (absolute n))^2 • Fraw (B2904PhysicalChart y ρ (d.z v) (absolute n) x) a c := by
    have hP := d.physical v (absolute n-d.N v)
    rw [Nat.sub_add_cancel hv] at hP
    exact Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (fun c => hP.2.2.2.2.2.1 a c))
  have hs₁ := ae_mono (Measure.restrict_mono hWB le_rfl) (hStage i)
  have hr₁ := ae_mono (Measure.restrict_mono hWB le_rfl) (hRaw i hi)
  have hs₂ := ae_mono (Measure.restrict_mono hTWB le_rfl) (hStage j)
  have hr₂ := ae_mono (Measure.restrict_mono hTWB le_rfl) (hRaw j hj)
  have hs₂' := hMP.quasiMeasurePreserving.ae hs₂
  have hr₂' := hMP.quasiMeasurePreserving.ae hr₂
  filter_upwards [hs₁,hr₁,hs₂',hr₂'] with x ha hra hc hrc
  intro a c
  let u := (S i n).aGauge x
  let v := (S j n).aGauge (T x)
  let z := (S j n).rawCurvature a c (T x)
  have hSame : (S i n).rawCurvature a c x = z := by
    exact (hra a c).trans ((congrArg (fun p : E4 => (B2904Scale ρ (absolute n))^2 • Fraw p a c)
      (the_actual_equal_radius_translation_reads_one_physical_child_point y ρ d.z (absolute n) i j x).symm).trans
      (hrc a c).symm)
  have hCurv : stageCurvature (S i n) x a c =
      actualAd (u * v⁻¹) (stageCurvature (S j n) (T x) a c) := by
    rw [ha a c, hSame, hc a c]
    change actualAd u z = actualAd (u * v⁻¹) (actualAd v z)
    rw [← nativeReadAdjointMultiply, mul_assoc, inv_mul_cancel, mul_one]
  rw [hCurv, the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2] <;> rfl

private theorem nativeStrongTwoRestrict {Z : Type*} [NormedAddCommGroup Z]
    {ν κ : Measure E4} (hν : ν ≤ κ) {F : ℕ → E4 → Z} {G : E4 → Z}
    (h : Tendsto (fun n => eLpNorm (fun x => F n x-G x) 2 κ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => F n x-G x) 2 ν) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    (fun n => eLpNorm_mono_measure (fun x => F n x - G x) hν)

section WindowRepresentative
open scoped BoundedContinuousFunction Matrix.Norms.Elementwise

private theorem ambientRepresentativeUniform {K : Set E4}
    (f : ℕ → K →ᵇ Matrix2) (h : K →ᵇ Matrix2)
    (hf : Tendsto f atTop (𝓝 h)) :
    TendstoUniformlyOn (fun n => onAmbient (f n)) (onAmbient h) atTop K := by
  have hF (n : ℕ) : K.domRestrict (onAmbient (f n)) = fun x => f n x := by
    funext x
    simp only [Set.domRestrict, onAmbient, dif_pos x.property]
  have hH : K.domRestrict (onAmbient h) = fun x => h x := by
    funext x
    simp only [Set.domRestrict, onAmbient, dif_pos x.property]
  rw [tendstoUniformlyOn_iff_restrict]
  simp only [hF, hH]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf

end WindowRepresentative

section NativeStrongTwoOperatorConvergence
open scoped Matrix.Norms.L2Operator

/-- Component covariance on the literal physical overlap, for one fixed
choice of the original native limits and relative frame. -/
def B2909CurvatureDescent {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (z : B2904Index → E4) (L : B2904Index → NativeCoulombLimit B2904K m)
    (H : (B2904Index × B2904Index) → E4 → Matrix2) : Prop :=
  ∀ i j : B2904Index,
    ∀ᵐ x ∂((volume : Measure E4).restrict (B2907Overlap z i j)), ∀ a c : Fin 4,
      matrixRead (actualCommonLimitCurvature b (L i) x a c) =
        H (i,j) x * matrixRead (actualCommonLimitCurvature b (L j) (B2907Transition z i j x) a c) *
          (H (i,j) x)ᴴ

private theorem nativeLimitCurvatureReadFromItsActualStrongTwoRows
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (S : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit B2904K m)
    (h : NativeCoulombLimitOf B2904O B2904P b S L) :
    let ν := (volume : Measure E4).restrict B2904P
    (∀ n a c, MemLp (fun x => stageCurvature (S n) x a c) 2 ν) ∧
    (∀ a c, MemLp (fun x => actualCommonLimitCurvature b L x a c) 2 ν) ∧
    (∀ a c, Tendsto (fun n => eLpNorm
      (fun x => stageCurvature (S n) x a c - actualCommonLimitCurvature b L x a c) 2 ν)
      atTop (𝓝 0)) := by
  obtain ⟨_,_,_,_,_,_,hS,hL,hT,_,_⟩ := h
  exact ⟨hS,hL,hT⟩

/-- All finite tails use the very same numerical value of the original
subsequence: only the three starting offsets are absorbed. The compact
representatives of the relative gauge are those already selected by the
original overlap family, not newly chosen connection gauges. -/
theorem the_actual_common_gauge_and_curvature_rows_descend_on_every_overlap
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute r : ℕ → ℕ) (startC : B2904Index → ℕ)
    (startH : B2904Index × B2904Index → ℕ)
    (Kex : (B2904Index × B2904Index) → ℕ → Set E4)
    (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n))
    (H : (B2904Index × B2904Index) → E4 → Matrix2)
    (DH : (B2904Index × B2904Index) → Fin 4 → E4 → Matrix2)
    (L : B2904Index → NativeCoulombLimit B2904K m)
    (hN : ∀ i n, d.N i ≤ absolute (r (startC i+n)))
    (hL : ∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => B2907AbsoluteStage d.N absolute d.stage i (r (startC i+n))) (L i))
    (hEx : ∀ ij, IsActualOverlapCompactExhaustion (B2907Overlap d.z ij.1 ij.2) (Kex ij))
    (hRows : ExhaustedOverlapRowsOf (fun ij => B2907Overlap d.z ij.1 ij.2) Kex
      (fun ij n => B2907Gauge d.z (B2907AbsoluteStage d.N absolute d.stage) ij (r (startH ij+n)))
      (fun ij n => B2907First d.z (B2907AbsoluteStage d.N absolute d.stage) ij (r (startH ij+n)))
      Lh H DH) :
    B2909CurvatureDescent b d.z L H := by
  intro i j
  let ij := (i,j)
  let W := B2907Overlap d.z i j
  let T := B2907Transition d.z i j
  let top := max (max (startC i) (startC j)) (startH ij)
  let jump (v : ℕ) (n : ℕ) := top-v+n
  let pick (n : ℕ) := r (top+n)
  let s := B2907AbsoluteStage d.N absolute d.stage
  have hi : startC i ≤ top := (le_max_left _ _).trans (le_max_left _ _)
  have hj : startC j ≤ top := (le_max_right _ _).trans (le_max_left _ _)
  have hh : startH ij ≤ top := le_max_right _ _
  have hshift (v : ℕ) : StrictMono (jump v) := fun _ _ hv => Nat.add_lt_add_left hv _
  have halign (v : ℕ) (hv : v ≤ top) (n : ℕ) : v+jump v n = top+n := by
    dsimp [jump]
    omega
  have hPickN (v : B2904Index) (hv : startC v ≤ top) (n : ℕ) :
      d.N v ≤ absolute (pick n) := by
    simpa only [pick, halign _ hv] using hN v (jump (startC v) n)
  let vF (v : B2904Index) (n : ℕ) (a c : Fin 4) (x : E4) :=
    stageCurvature (s v (pick n)) x a c
  let vL (v : B2904Index) (a c : Fin 4) (x : E4) :=
    actualCommonLimitCurvature b (L v) x a c
  let μP : Measure E4 := volume.restrict B2904P
  have hStrong (v : B2904Index) (hv : startC v ≤ top) (a c : Fin 4) :
      (∀ n, MemLp (vF v n a c) 2 μP) ∧ MemLp (vL v a c) 2 μP ∧
        Tendsto (fun n => eLpNorm (fun x => vF v n a c x - vL v a c x) 2 μP)
          atTop (𝓝 0) := by
    obtain ⟨hm, hml, ht⟩ := nativeLimitCurvatureReadFromItsActualStrongTwoRows b _ (L v) (hL v)
    refine ⟨fun n => ?_, hml a c, ?_⟩
    · simpa only [vF, s, pick, halign _ hv] using hm (jump (startC v) n) a c
    · simpa only [Function.comp_def, vF, vL, s, pick, halign _ hv] using
        (ht a c).comp (hshift (startC v)).tendsto_atTop
  have hStage (n : ℕ) :
      ∀ᵐ x ∂((volume : Measure E4).restrict W), ∀ a c : Fin 4,
        matrixRead (vF i n a c x) =
          B2907Gauge d.z s ij (pick n) x * matrixRead (vF j n a c (T x)) *
            (B2907Gauge d.z s ij (pick n) x)ᴴ :=
    the_actual_aligned_child_stage_has_its_same_relative_curvature
      b δ E Q C₃ C₆ Csec M U g A J e row y ρ d absolute i j (pick n)
        (hPickN i hi n) (hPickN j hj n)
  have hUnion : (⋃ k, interior (Kex ij k)) = B2907Overlap d.z i j := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
      exact ((hEx ij).1 k).2.1 (interior_subset hk)
    · intro hx
      obtain ⟨k,hk⟩ := (hEx ij).2 x hx
      exact Set.mem_iUnion.mpr ⟨k,hk⟩
  rw [← hUnion]
  apply (ae_restrict_iUnion_iff (fun k => interior (Kex ij k)) _).mpr
  intro k
  let K := Kex ij k
  let D := interior K
  let ell := Lh ij k
  let ν : Measure E4 := volume.restrict D
  let ν' : Measure E4 := volume.restrict (T '' D)
  have hK : IsCompact K := ((hEx ij).1 k).1
  have hKW : K ⊆ W := ((hEx ij).1 k).2.1
  have hDW : D ⊆ W := interior_subset.trans hKW
  have hD : MeasurableSet D := isOpen_interior.measurableSet
  have hDP : D ⊆ B2904P := hDW.trans (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
  have hTDP : T '' D ⊆ B2904P := by
    rintro _ ⟨x,hx,rfl⟩
    exact Metric.ball_subset_closedBall (hDW hx).2
  have hν : ν ≤ μP := Measure.restrict_mono hDP le_rfl
  have hν' : ν' ≤ μP := Measure.restrict_mono hTDP le_rfl
  obtain ⟨hEmb,hMP⟩ := nativeTranslationOnAnyMeasuredSubset d.z i j D hD
  have hMap : Measure.map T ν = (1 : ℝ≥0∞) • ν' := by
    simpa only [one_smul] using hMP.map_eq
  have hIdEmb : MeasurableEmbedding (id : E4 → E4) :=
    (MeasurableEquiv.refl E4).measurableEmbedding
  have hIdMap : Measure.map (id : E4 → E4) ν = (1 : ℝ≥0∞) • ν := by simp
  let Ii := fun n a c x => matrixRead (vF i n a c x)
  let IJ := fun n a c x => matrixRead (vF j n a c (T x))
  let Gi := fun a c x => matrixRead (vL i a c x)
  let GJ := fun a c x => matrixRead (vL j a c (T x))
  have hI (a c : Fin 4) :
      (∀ n, MemLp (Ii n a c) 2 ν) ∧ MemLp (Gi a c) 2 ν ∧
        Tendsto (fun n => eLpNorm (fun x => Ii n a c x - Gi a c x) 2 ν) atTop (𝓝 0) := by
    obtain ⟨hm, hg, ht⟩ := hStrong i hi a c
    exact strong_two_mapped_pullback hIdEmb ENNReal.one_ne_top hIdMap matrixReadLinear
      (fun n => (hm n).mono_measure hν) (hg.mono_measure hν) (nativeStrongTwoRestrict hν ht)
  have hJ (a c : Fin 4) :
      (∀ n, MemLp (IJ n a c) 2 ν) ∧ MemLp (GJ a c) 2 ν ∧
        Tendsto (fun n => eLpNorm (fun x => IJ n a c x - GJ a c x) 2 ν) atTop (𝓝 0) := by
    obtain ⟨hm, hg, ht⟩ := hStrong j hj a c
    exact strong_two_mapped_pullback hEmb ENNReal.one_ne_top hMap matrixReadLinear
      (fun n => (hm n).mono_measure hν') (hg.mono_measure hν') (nativeStrongTwoRestrict hν' ht)
  let kr := fun n => onAmbient (ell.rep (jump (startH ij) n))
  let κ := onAmbient ell.value
  let kr0 := fun n => B2907Gauge d.z s ij (pick n)
  have hWin := hRows.1 ij k
  have hRep (n : ℕ) : MatrixRep K (kr0 n) (ell.rep (jump (startH ij) n)) := by
    simpa only [K, ell, kr0, s, pick, halign _ hh] using hWin.1 (jump (startH ij) n)
  have hk (n : ℕ) : ContinuousOn (kr n) K :=
    (the_actual_window_matrix_representatives_restrict_to_the_same_values
      K K (kr0 n) (ell.rep (jump (startH ij) n))
      hK.isClosed.measurableSet.nullMeasurableSet Subset.rfl (hRep n)).2
  have hkae (n : ℕ) : kr n =ᵐ[ν] kr0 n :=
    (the_actual_window_matrix_representatives_restrict_to_the_same_values
      K D (kr0 n) (ell.rep (jump (startH ij) n))
      hK.isClosed.measurableSet.nullMeasurableSet interior_subset (hRep n)).1
  have hκ : ContinuousOn κ K := by
    have hSelf : MatrixRep K κ ell.value := by
      exact Eventually.of_forall fun x hx => by
        have hx' : x ∈ Kex ij k := hx
        simp only [κ, onAmbient, dif_pos hx']
    exact (the_actual_window_matrix_representatives_restrict_to_the_same_values
      K K κ ell.value hK.isClosed.measurableSet.nullMeasurableSet Subset.rfl hSelf).2
  have hUniform : TendstoUniformlyOn kr κ atTop K := by
    have hRepT : Tendsto ell.rep atTop (𝓝 ell.value) := hWin.2.2.1
    apply ambientRepresentativeUniform
    exact hRepT.comp (hshift (startH ij)).tendsto_atTop
  have hκH : EqOn κ (H ij) D := hRows.2.2.2.1 ij k
  obtain ⟨_,_,hSandwich⟩ :=
    the_actual_stage_native_curvature_conjugates_keep_their_same_strong_two_limit
      K D kr κ IJ GJ hK hD interior_subset hk hκ hUniform
      (fun n a c => (hJ a c).1 n) (fun a c => (hJ a c).2.1) (fun a c => (hJ a c).2.2)
  apply Filter.eventually_all.mpr
  intro a
  apply Filter.eventually_all.mpr
  intro c
  have hStage' (n : ℕ) :
      Ii n a c =ᵐ[ν] (fun x => kr n x * IJ n a c x * (kr n x)ᴴ) := by
    have hF := ae_mono (Measure.restrict_mono hDW le_rfl) (hStage n)
    filter_upwards [hkae n,hF] with x hx hy
    exact (hy a c).trans (by simp only [hx, kr0, IJ])
  have hlimI : TendstoInMeasure ν (fun n => Ii n a c) atTop (Gi a c) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (hI a c).2.2
  have hlimJ : TendstoInMeasure ν (fun n x => kr n x * IJ n a c x * (kr n x)ᴴ)
      atTop (fun x => κ x * GJ a c x * (κ x)ᴴ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (hSandwich a c)
  have hlimJ' : TendstoInMeasure ν (fun n => Ii n a c)
      atTop (fun x => κ x * GJ a c x * (κ x)ᴴ) :=
    TendstoInMeasure.congr_left (fun n => (hStage' n).symm) hlimJ
  have hLimEq := tendstoInMeasure_ae_unique hlimI hlimJ'
  filter_upwards [hLimEq, ae_restrict_mem hD] with x he hx
  exact he.trans (by rw [hκH hx])

end NativeStrongTwoOperatorConvergence

open scoped Matrix.Norms.Elementwise

private theorem nativeRelativeTransitionBack
    (z : B2904Index → E4) (i j : B2904Index) (x : E4) :
    B2907Transition z j i (B2907Transition z i j x) = x := by
  unfold B2907Transition
  simp only [smul_sub]
  abel

/-- The original cocycle and actual unitary membership determine the
opposite frame at the translated physical point, including its adjoint. -/
theorem the_original_opposite_overlap_frame_is_its_literal_adjoint
    (z : B2904Index → E4) (H : B2904Index × B2904Index → E4 → Matrix2)
    (hSU : ∀ ij x, x ∈ B2907Overlap z ij.1 ij.2 →
      H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hId : ∀ i x, x ∈ B2907Overlap z i i → H (i,i) x = 1)
    (hLaw : ∀ i j k x, x ∈ B2907Overlap z i j →
      B2907Transition z i j x ∈ B2907Overlap z j k → x ∈ B2907Overlap z i k →
      H (i,j) x * H (j,k) (B2907Transition z i j x) = H (i,k) x) :
    ∀ i j x, x ∈ B2907Overlap z i j →
      H (j,i) (B2907Transition z i j x) = (H (i,j) x)ᴴ := by
  intro i j x hx
  have hx0 := hx
  simp only [B2907Overlap, Set.mem_inter_iff, Set.mem_preimage] at hx0
  have hBack : B2907Transition z i j x ∈ B2907Overlap z j i := by
    simp only [B2907Overlap, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨hx0.2, Eq.mpr (congrArg (fun w : E4 => w ∈ Metric.ball (0 : E4) ((1 : ℝ)/8))
      (nativeRelativeTransitionBack z i j x)) hx0.1⟩
  have hII : x ∈ B2907Overlap z i i :=
    ⟨hx.1, by simpa only [Set.mem_preimage, B2907Transition, sub_self, smul_zero, zero_add] using hx.1⟩
  have hProd : H (i,j) x * H (j,i) (B2907Transition z i j x) = 1 :=
    (hLaw i j i x hx hBack hII).trans (hId i x hII)
  let u : SU2 := ⟨H (i,j) x, hSU (i,j) x hx⟩
  have hu : (H (i,j) x)ᴴ * H (i,j) x = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp u.property.1
  calc
    H (j,i) (B2907Transition z i j x) =
        ((H (i,j) x)ᴴ * H (i,j) x) * H (j,i) (B2907Transition z i j x) := by
      rw [hu, one_mul]
    _ = (H (i,j) x)ᴴ := by rw [mul_assoc, hProd, mul_one]

def B2909SameNativeRelativeCurvatureLimit {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (z : B2904Index → E4) (N : B2904Index → ℕ)
    (absolute : ℕ → ℕ) (stage : B2904Index → ℕ → NativeCoulombStage X)
    (startC : B2904Index → ℕ) (G : B2904Index → NativeCoulombLimit B2904K m) : Prop :=
  let I := B2904Index
  let W := fun ij : I × I => B2907Overlap z ij.1 ij.2
  let s := B2907AbsoluteStage N absolute stage
  ∃ (r : ℕ → ℕ) (startH : I × I → ℕ) (Kex : I × I → ℕ → Set E4)
    (Lh : ∀ ij n, OverlapWindowLimit (Kex ij n))
    (H : I × I → E4 → Matrix2) (DH : I × I → Fin 4 → E4 → Matrix2)
    (L : I → NativeCoulombLimit B2904K m),
    StrictMono r ∧
    (∀ i, (L i).value = (G i).value ∧ (L i).jet = (G i).jet) ∧
    (∀ i n, N i ≤ absolute (r (startC i+n))) ∧
    (∀ i, NativeCoulombLimitOf B2904O B2904P b
      (fun n => s i (r (startC i+n))) (L i)) ∧
    (∀ ij, IsActualOverlapCompactExhaustion (W ij) (Kex ij)) ∧
    (∀ ij, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, B2907ActualOverlapJetBound z s ij C n) ∧
    ExhaustedOverlapRowsOf W Kex
      (fun ij n => B2907Gauge z s ij (r (startH ij+n)))
      (fun ij n => B2907First z s ij (r (startH ij+n))) Lh H DH ∧
    (∀ ij x, x ∈ W ij → H ij x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i x, x ∈ W (i,i) → H (i,i) x = 1) ∧
    (∀ i j k x, x ∈ W (i,j) → B2907Transition z i j x ∈ W (j,k) → x ∈ W (i,k) →
      H (i,j) x * H (j,k) (B2907Transition z i j x) = H (i,k) x) ∧
    (∀ i j, ContDiffOn ℝ ∞ (H (i,j)) (W (i,j)) ∧
      (∀ k, ContDiffOn ℝ ∞ (DH (i,j) k) (W (i,j))) ∧
      ∀ k x, x ∈ W (i,j) →
        derivativeRow (H (i,j)) k x = DH (i,j) k x ∧
        derivativeRow (H (i,j)) k x = overlapRelativeRow (H (i,j))
          (nativeLimitValue b (L i)) (fun k => nativeLimitValue b (L j) k ∘ B2907Transition z i j) k x) ∧
    (∀ i j x, x ∈ W (i,j) →
      H (j,i) (B2907Transition z i j x) = (H (i,j) x)ᴴ) ∧
    (∀ i x, actualCommonLimitCurvature b (L i) x = actualCommonLimitCurvature b (G i) x) ∧
    B2909CurvatureDescent b z G H


theorem the_same_selected_relative_witness_has_its_actual_limit_curvature
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (δ E Q C₃ C₆ Csec M : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ)
    (absolute : ℕ → ℕ) (startC : B2904Index → ℕ) (G : B2904Index → NativeCoulombLimit B2904K m)
    (h : B2907SameNativeRelativeLimit b d.z d.N absolute d.stage startC G) :
    B2909SameNativeRelativeCurvatureLimit b d.z d.N absolute d.stage startC G := by
  obtain ⟨r,startH,Kex,Lh,H,DH,L,hr,hLG,hN,hL,hEx,hBounds,hRows,hSU,hId,hLaw,hDiff⟩ := h
  have hCurvL := the_actual_common_gauge_and_curvature_rows_descend_on_every_overlap
    b δ E Q C₃ C₆ Csec M U g A J e row y ρ d absolute r startC startH Kex Lh H DH L hN hL hEx hRows
  have hSame (v : B2904Index) (x : E4) :
      actualCommonLimitCurvature b (L v) x = actualCommonLimitCurvature b (G v) x := by
    unfold actualCommonLimitCurvature
    rw [(hLG v).1,(hLG v).2]
  have hCurvG : B2909CurvatureDescent b d.z G H := by
    intro i j
    filter_upwards [hCurvL i j] with x hx
    simpa only [hSame] using hx
  exact ⟨r,startH,Kex,Lh,H,DH,L,hr,hLG,hN,hL,hEx,hBounds,hRows,hSU,hId,hLaw,hDiff,
    the_original_opposite_overlap_frame_is_its_literal_adjoint d.z H hSU hId hLaw,hSame,hCurvG⟩

def B2909SamePositiveChildCurvatureOverlap
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ) : Prop :=
  ∃ d : B2907OriginalChildChartData b X δ E Q C₃ C₆ Csec M U g A J e row y ρ,
    ∃ C : Finset B2904Index, C.Nonempty ∧
    B2904P ⊆ ⋃ i ∈ C, Metric.ball (d.z i) (1/64) ∧
    ∀ (t : ℕ → ℕ), StrictMono t →
      ∃ (i j : B2904Index) (x : E4) (η : ℝ)
        (r q : ℕ → ℕ) (startC : B2904Index → ℕ)
        (G : B2904Index → NativeCoulombLimit B2904K m),
        let absolute := fun n => t (r (q n)) + C.sup d.N
        i ∈ C ∧ j ≠ i ∧ d.z j ≠ d.z i ∧ 0 < η ∧ Metric.closedBall x η ⊆ B2907Overlap d.z i j ∧
        StrictMono r ∧ StrictMono q ∧ startC i = 0 ∧
        α/(C.card : ℝ) ≤ B2904LimitMass b (G i) ∧ 0 < B2904LimitMass b (G i) ∧
        B2909SameNativeRelativeCurvatureLimit b d.z d.N absolute d.stage startC G ∧
        (fun p => coordinateTwoSquare (actualCommonLimitCurvature b (G i) p)) =ᵐ[
          (volume : Measure E4).restrict (B2907Overlap d.z i j)]
          fun p => coordinateTwoSquare
            (actualCommonLimitCurvature b (G j) (B2907Transition d.z i j p))

/-- The original selected positive window, its old scalar energy, and its
true two-frame curvature now use one and the same data, not separate choices. -/
theorem the_same_original_positive_child_overlap_keeps_its_genuine_covariant_curvature
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2))
    (δ E Q C₃ C₆ Csec M α : ℝ) (U : Set E4) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (e : ℕ → E4 → ℝ) (row : ℕ → ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ)
    (h : B2907SamePositiveChildOverlap b X δ E Q C₃ C₆ Csec M α U g A J e row y ρ) :
    B2909SamePositiveChildCurvatureOverlap b X δ E Q C₃ C₆ Csec M α U g A J e row y ρ := by
  obtain ⟨d,C,hC,hCover,hStart⟩ := h
  refine ⟨d,C,hC,hCover,?_⟩
  intro t ht
  obtain ⟨i,j,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,hLower,hPos,hRelative,hScalar⟩ := hStart t ht
  refine ⟨i,j,x,η,r,q,startC,G,hi,hji,hz,hη,hBall,hr,hq,hiStart,hLower,hPos,?_,hScalar⟩
  exact the_same_selected_relative_witness_has_its_actual_limit_curvature
    b δ E Q C₃ C₆ Csec M U g A J e row y ρ d (fun n => t (r (q n)) + C.sup d.N) startC G hRelative

open KnotHolonomy.FullContracts20261013
open OriginalRetainedPhysicalChildHasItsActualProtectedClassicalASD (B2895NativeRetainedChildRead)
open OriginalRetainedThresholdChildSuppliesItsActualCompactCoulombAtlas (B2903ActualCountableChildStages)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalSelectedPhysicalLogNeckHasItsNativeProjectedForcingBound (ActualB2150NativeProjectedEnvelope)
open OriginalLargeWeakPhysicalLogCellHasItsActualPositiveSignedRescaledLimit (actualLargeWeakLogInverseDilation)

/-- The original threshold atom, not an already relabeled unrelated atlas, supplies the
same positive child with covariant overlap curvature. No overlap energy positivity is asserted. -/
theorem the_original_threshold_atom_has_its_same_covariant_curvature_on_native_child_overlaps :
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
      ENNReal.ofReal (εg^2/2) ≤ (Lpad : Measure E4) {p} → Tendsto pad atTop (𝓝 Lpad) →
      (∀ n, physical n = (volume : Measure E4).withDensity
        (fun x => ENNReal.ofReal (e (source (j n)) x))) →
      (∀ n, (pad n : Measure E4) =
        (Measure.map (actualLargeWeakLogInverseDilation (Y n) (s n)) (physical n)).restrict Kwin) →
      (∀ᶠ n in atTop, (fun x : E4 => Y n + s n • x) '' Kwin ⊆ U ∧
        ∀ B : Set E4, MeasurableSet B → B ⊆ Kwin →
          (pad n : Measure E4) B = ENNReal.ofReal
            (∫ x in (fun x : E4 => Y n + s n • x) '' B, raw (j n) x)) →
      ∃ w : B2895NativeRetainedChildRead x₀ p Kwin U (εg^2/2) j Y s raw pad Lpad,
        let c := w.parameter
        let row := source ∘ c.physicalRow j
        let y := c.center Y s
        let ρ := c.scale s
        0 < c.retainedMass ∧ c.retainedMass < εg^2/2 ∧
        (∀ n, (∫ x in Metric.closedBall (0 : E4) (1/8),
          (ρ n)^4 * e (row n) (c.chart Y s n x)) = c.retainedMass) ∧
        B2903ActualCountableChildStages b X εg δg E Q C₃ C₆ Csec M x₀ U g A J e row y ρ ∧
        B2909SamePositiveChildCurvatureOverlap b X δg E Q C₃ C₆ Csec M c.retainedMass U g A J e row y ρ := by
  intro m b
  obtain ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,hAtlas⟩ :=
    the_original_threshold_atom_has_one_positive_chart_with_its_native_relative_cocycle m b
  refine ⟨X,tr,εg,δg,E,Q,C₃,C₆,Csec,hGraph,hClosed,hComplete,hε,hδ,hE,hQ,hC₃,hC₆,hCsec,?_⟩
  intro x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad raw e
    hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
    hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  obtain ⟨w,hα,hαδ,hInner,hCount,hOld⟩ :=
    hAtlas x₀ p K₀ O U Kwin θ g A J M E₀ d source j Y s physical pad Lpad
      hK₀ hO hU hUO hOK hx₀ hθ hθBounds hθOne hgAt hgMeas hgCont hgSmooth hgPos
      hWeak hLp hM hForce hKwin hd hDisk hE₀ hCap hj hY hs hsPos hAtom hPadWeak hPhys hPad hRead
  refine ⟨w,hα,hαδ,hInner,hCount,?_⟩
  let c := w.parameter
  exact the_same_original_positive_child_overlap_keeps_its_genuine_covariant_curvature
    b X δg E Q C₃ C₆ Csec M c.retainedMass U g A J e (source ∘ c.physicalRow j) (c.center Y s) (c.scale s) hOld

end KnotHolonomy.ProofExecution20261113.OriginalThresholdChildHasItsActualCovariantCurvatureOverlap
