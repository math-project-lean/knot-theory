import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap

noncomputable section
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets

universe u

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V μ)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (Jet)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalDeckCoulombGaugeGivesItsActualPhysicalW16 (SamePhysicalLocalW16)
open OriginalFiniteCoulombAtlasHasItsCommonNativeLimit
  (NativeCoulombStage NativeCoulombLimit NativeCoulombLimitOf)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapGaugeValue overlapRelativeRow overlapRelativeSecondRow overlapRelativeW26)

def actualAtlasCoordinateTransition {I : Type u} (c : I → E4) (radius : I → ℝ)
    (i j : I) (x : E4) : E4 :=
  (radius j)⁻¹ • ((c i + radius i • x) - c j)

def ExpectedActualCoulombAtlasHasItsActualAffineOverlapJets : Prop :=
  ∀ (I : Type u) [Fintype I] (c : I → E4) (radius : I → ℝ)
    (y : ℕ → E4) (ρ : ℕ → ℝ) (f : ℕ → ℕ)
    (A : ℕ → Fin 4 → E4 → V)
    (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ V) (X : Submodule ℝ (Jet 2)),
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    let Cpt : Set E4 := Metric.closedBall 0 (3 / 16)
    let core : Set E4 := Metric.closedBall 0 (1 / 8)
    let U : Set E4 := Metric.ball 0 (1 / 8)
    let ambient : Set E4 := Metric.ball 0 (3 / 16)
    let T := actualAtlasCoordinateTransition c radius
    let W := fun i j => U ∩ T i j ⁻¹' U
    let ψ := fun n i (x : E4) => (y n + ρ n • c i) + (ρ n * radius i) • x
    (∀ i, 0 < radius i) → (∀ n, 0 < ρ n) →
    ∀ (s : I → ℕ → NativeCoulombStage X) (L : I → NativeCoulombLimit Cpt m)
      (g : I → ℕ → GaugeSecondJet) (E Z Q C₃ C₆ C_sec A₀ M : ℝ),
      0 ≤ A₀ → 0 ≤ Q → 0 ≤ C₃ → 0 ≤ C₆ →
      (∀ n i, ‖(s i n).a₄‖ ≤ A₀ ∧
        SamePhysicalLocalW16 b (s i n).a (s i n).a₄ (s i n).d E Z Q C₃ C₆ C_sec M) →
      (∀ i, NativeCoulombLimitOf ambient core b (s i) (L i)) →
      (∀ n i, weakMatrixSecond (g i n) ∧
        ((fun x : E4 => (g i n).1 x) =ᵐ[μ] fun x => ((s i n).aGauge x : Matrix2))) →
      (∀ n i, ∀ᵐ x ∂μ, ∀ k,
        (g i n).2.1 k x =
          ((s i n).aGauge x : Matrix2) * matrixRead ((ρ n * radius i) • A (f n) k (ψ n i x)) -
          matrixRead (((s i n).a k).val.1 x) * ((s i n).aGauge x : Matrix2)) →
      let a := fun n i k x => ((s i n).a k).val.1 x
      let J := fun n i j k x => ((s i n).a k).val.2 j x
      let h := fun n i j => overlapGaugeValue (s i n).aGauge ((s j n).aGauge ∘ T i j)
      let aR := fun n i j k x => (radius i / radius j) • a n j k (T i j x)
      let JR := fun n i j l k x => (radius i / radius j)^2 • J n j l k (T i j x)
      (∀ n i j x, ψ n j (T i j x) = ψ n i x) ∧
      (∀ i j, IsOpen (W i j) ∧ T i j '' W i j = W j i) ∧
      (∀ n i x, h n i i x = 1) ∧
      (∀ n i j k x, h n i j x * h n j k (T i j x) = h n i k x) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n i j,
        let ν := (volume : Measure E4).restrict (W i j)
        overlapRelativeW26 (W i j) (h n i j) (a n i) (aR n i j) (J n i) (JR n i j) ∧
        (eLpNorm (h n i j) 6 ν).toReal ≤ C ∧
        (∀ k, (eLpNorm (overlapRelativeRow (h n i j) (a n i) (aR n i j) k) 6 ν).toReal ≤ C) ∧
        ∀ l k, (eLpNorm
          (overlapRelativeSecondRow (h n i j) (a n i) (aR n i j) (J n i) (JR n i j) l k) 6 ν).toReal ≤ C


set_option Elab.async false
set_option maxRecDepth 4096

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (Ball)
open OriginalCoulombGraphKeepsItsActualPhysicalColorJets
  (fieldColor derivativeColor colorRead the_same_actual_color_reads_preserve_the_original_adjoint_values)
open OriginalCoulombGaugeSuppliesItsActualLocalW16 (Graph6)
open OriginalGoodBallCoulombHasItsSameHolderFields
  (innerBall the_same_actual_graph_six_keeps_its_local_ordered_rows
    the_actual_local_tests_are_the_same_whole_supported_tests)
open OriginalStrongColorLimitRecoversItsActualNativeConnection
  (recoverNativeColorValue the_actual_native_limit_connection_keeps_its_original_weak_rows)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative the_actual_weak_gauges_restrict_to_their_original_overlap)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
open private mulBoundConst mulBoundConst_pos norm_matrix_mul_le su2_norm_le_one
  direction_continuous direction_hasCompactSupport isFiniteMeasure_restrict_of_subset_ball from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem lpSix_mono_measure {Y : Type*} [NormedAddCommGroup Y]
    {ν ν' : Measure E4} {f : E4 → Y} (hf : MemLp f 6 ν) (hle : ν' ≤ ν) :
    lpNorm f 6 ν' ≤ lpNorm f 6 ν :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hle)

private theorem lpSix_of_ae_le {Y : Type*} [NormedAddCommGroup Y]
    {ν : Measure E4} {f : E4 → Y} {g : E4 → ℝ}
    (hf : AEStronglyMeasurable f ν) (hg : MemLp g 6 ν) (hle : ∀ᵐ x ∂ν, ‖f x‖ ≤ g x) :
    lpNorm f 6 ν ≤ lpNorm g 6 ν :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hf hle)

private theorem lpSix_const_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ν : Measure E4) (c : ℝ) (f : E4 → Y) :
    lpNorm (fun x => c • f x) 6 ν = ‖c‖ * lpNorm f 6 ν := by
  change lpNorm (c • f) 6 ν = _
  exact lpNorm_const_smul (p := 6) c f ν

private theorem lpSix_const_mul (ν : Measure E4) (c : ℝ) (f : E4 → ℝ) :
    lpNorm (fun x => c * f x) 6 ν = ‖c‖ * lpNorm f 6 ν :=
  lpSix_const_smul ν c f

private theorem same_color_sum_memLp {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {p : ℝ≥0∞} {ν : Measure E4} (f : Fin m → E4 → ℝ) (hf : ∀ c, MemLp (f c) p ν) :
    MemLp (recoverNativeColorValue b f) p ν := by
  unfold recoverNativeColorValue
  refine memLp_finsetSum Finset.univ fun c _ => ?_
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (b c)).comp_memLp' (hf c)

private theorem same_color_sum_lpSix {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {ν : Measure E4} (f : Fin m → E4 → ℝ) (hf : ∀ c, MemLp (f c) 6 ν)
    (D : ℝ) (hD : ∀ c, lpNorm (f c) 6 ν ≤ D) :
    lpNorm (recoverNativeColorValue b f) 6 ν ≤ (m : ℝ) * D := by
  let F := fun c x => f c x • b c
  have hF (c : Fin m) : MemLp (F c) 6 ν :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (b c)).comp_memLp' (hf c)
  have hEq : recoverNativeColorValue b f = ∑ c : Fin m, F c := by
    funext x
    simp [recoverNativeColorValue, F, Finset.sum_apply]
  rw [hEq]
  refine (lpNorm_sum_le (fun c _ => hF c) (by norm_num : (1 : ℝ≥0∞) ≤ 6)).trans ?_
  calc
    _ ≤ ∑ _c : Fin m, D := Finset.sum_le_sum fun c _ =>
      (lpSix_of_ae_le (hF c).aestronglyMeasurable (hf c).norm
        (Eventually.of_forall fun x => by simp [F, norm_smul, b.norm_eq_one])).trans
          (by simpa only [lpNorm_norm (hf c).aestronglyMeasurable] using hD c)
    _ = _ := by simp

private theorem stage_color_graph_and_bound {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (s : NativeCoulombStage X)
    (E Z Q C₃ C₆ C_sec A₀ M : ℝ) (hQ : 0 ≤ Q) (hC₃ : 0 ≤ C₃) (hC₆ : 0 ≤ C₆)
    (h₄ : ‖s.a₄‖ ≤ A₀) (hw : SamePhysicalLocalW16 b s.a s.a₄ s.d E Z Q C₃ C₆ C_sec M) :
    let ν := (volume : Measure E4).restrict innerBall
    let u := fieldColor b s.a
    let J := derivativeColor b s.a
    let R := C₃ * (2 * |M| + |1 + E + Z| * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 * A₀)))
    let D := C₆ * (2 * |M| + |1 + E + Z| * R + Q * R ^ 2)
    (∀ c i, MemLp (u c i) 6 ν) ∧
    (∀ c j i, MemLp (J c j i) 6 ν ∧ lpNorm (J c j i) 6 ν ≤ D) ∧
    ∀ O : Set E4, IsOpen O → O ⊆ innerBall →
      ∀ c j i, OriginalPhysicalCoulombHasItsSameLocalW16.lebesgueWeakJet O (u c i) (J c j i) j := by
  intro ν u J R D
  let B := 1 + E + Z
  let U := (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * ‖s.a₄‖)
  let R₃ := C₃ * (2 * M + B * U)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUle : U ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * A₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hR₃ : |R₃| ≤ R := by
    dsimp [R₃, R, B]
    rw [abs_mul, abs_of_nonneg hC₃]
    apply mul_le_mul_of_nonneg_left _ hC₃
    calc
      _ ≤ |2 * M| + |(1 + E + Z) * U| := abs_add_le ..
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hU, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hUle (abs_nonneg _))
  have hR₃le : R₃ ≤ R := (le_abs_self _).trans hR₃
  have hSq : R₃ ^ 2 ≤ R ^ 2 := by
    nlinarith [abs_nonneg R₃, (abs_nonneg R₃).trans hR₃, sq_abs R₃]
  have hD :
      C₆ * (2 * M + B * R₃ + Q * R₃ ^ 2) ≤ D := by
    dsimp [D]
    apply mul_le_mul_of_nonneg_left _ hC₆
    have hProd : B * R₃ ≤ |B| * R :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hR₃ (abs_nonneg _))
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self M) (by norm_num)) hProd)
      (mul_le_mul_of_nonneg_left hSq hQ)
  obtain ⟨_, _, hu, hJ, _, _, _, hJn, _, _, _, _, _, v, _, _, _, hv, hvJ⟩ := hw
  refine ⟨hu, fun c j i => ⟨hJ c j i, ?_⟩, ?_⟩
  · exact ((Lp.norm_toLp _ (hJ c j i)).ge.trans (hJn c j i)).trans hD
  · intro O hO hSub c j i
    apply (the_actual_local_tests_are_the_same_whole_supported_tests O hO j (u c i) (J c j i)).mpr
    have hGraph := (the_same_actual_graph_six_keeps_its_local_ordered_rows
      (v c) (u c) (J c) ⟨hv c, hvJ c⟩ i j).2.2
    intro φ hφ hφc hφO
    exact hGraph φ hφ hφc (hφO.trans hSub)

private theorem stage_native_weak_rows {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    {X : Submodule ℝ (Jet 2)} (s : NativeCoulombStage X) (O : Set E4)
    (hOB : O ⊆ Ball)
    (hu : ∀ c i, MemLp (fieldColor b s.a c i) 6 (volume.restrict O))
    (hJ : ∀ c j i, MemLp (derivativeColor b s.a c j i) 6 (volume.restrict O))
    (hWeak : ∀ c j i, OriginalPhysicalCoulombHasItsSameLocalW16.lebesgueWeakJet
      O (fieldColor b s.a c i) (derivativeColor b s.a c j i) j) :
    OriginalNativeAffineWeakRows O O (fun i x => (s.a i).val.1 x)
      (fun j i x => (s.a i).val.2 j x) := by
  let _ : IsFiniteMeasure ((volume : Measure E4).restrict O) :=
    isFiniteMeasure_restrict_of_subset_ball hOB
  have h := the_actual_native_limit_connection_keeps_its_original_weak_rows O O m b
    (fieldColor b s.a) (derivativeColor b s.a)
    (fun c i => (hu c i).mono_exponent (by norm_num))
    (fun c j i => (hJ c j i).mono_exponent (by norm_num)) (by
      intro φ hφ hφc hφO c j i
      simpa only [mul_comm, OriginalPhysicalCoulombHasItsSameLocalW16.coordinateDerivative]
        using (hWeak c j i φ hφ hφc hφO).2.2)
  have hReassemble := (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1
  have ha : (fun i x => recoverNativeColorValue b (fun c => fieldColor b s.a c i) x) =
      (fun i x => (s.a i).val.1 x) :=
    funext fun i => funext fun x => hReassemble _
  have hD : (fun j i x => recoverNativeColorValue b (fun c => derivativeColor b s.a c j i) x) =
      (fun j i x => (s.a i).val.2 j x) :=
    funext fun j => funext fun i => funext fun x => hReassemble _
  simpa only [ha, hD] using h

private theorem read_native_weak_rows (read : V →L[ℝ] Matrix2)
    {O : Set E4} (hOB : O ⊆ Ball) {a : Fin 4 → E4 → V} {J : Fin 4 → Fin 4 → E4 → V}
    (hWeak : OriginalNativeAffineWeakRows O O a J) (j i : Fin 4) :
    overlapWeakDerivative O (fun x => read (a i x)) (fun x => read (J j i x)) j := by
  let ν := (volume : Measure E4).restrict O
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  intro φ hφ hφc hφO
  have hLeft : Integrable (fun x => φ x • J j i x) ν :=
    ((hWeak.2.1 j i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc
  have hRight : Integrable (fun x => direction φ j x • a i x) ν :=
    ((hWeak.1 i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (direction_continuous hφ j) (direction_hasCompactSupport hφc j)
  have hReadLeft := read.integrable_comp hLeft
  have hReadRight := read.integrable_comp hRight
  refine ⟨hReadLeft.norm.congr (Eventually.of_forall fun x =>
    congrArg norm (map_smul read (φ x) (J j i x))),
    hReadRight.norm.congr (Eventually.of_forall fun x =>
      congrArg norm (map_smul read (direction φ j x) (a i x))), ?_⟩
  simp_rw [← map_smul]
  change (∫ x, read (φ x • J j i x) ∂ν) = -(∫ x, read (direction φ j x • a i x) ∂ν)
  have hEq := hWeak.2.2 φ hφ hφc hφO j i
  change (∫ x, φ x • J j i x ∂ν) = -(∫ x, direction φ j x • a i x ∂ν) at hEq
  calc
    _ = read (∫ x, φ x • J j i x ∂ν) := read.integral_comp_comm hLeft
    _ = -read (∫ x, direction φ j x • a i x ∂ν) := by rw [hEq, map_neg]
    _ = _ := congrArg Neg.neg (read.integral_comp_comm hRight).symm

private theorem stage_uniform_bound {m : ℕ} {K U O P : Set E4}
    (b : OrthonormalBasis (Fin m) ℝ V) {X : Submodule ℝ (Jet 2)}
    (s : ℕ → NativeCoulombStage X) (L : NativeCoulombLimit K m)
    (hU : MeasurableSet U) (hUK : U ⊆ K) (hL : NativeCoulombLimitOf O P b s L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n i, ∀ᵐ x ∂((volume : Measure E4).restrict U), ‖((s n).a i).val.1 x‖ ≤ B := by
  classical
  have hBound (c : Fin m) (i : Fin 4) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖L.reps n c i‖ ≤ C := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto _ (hL.2.1 c i))
    exact ⟨max 0 C, le_max_left .., fun n => (hC _ ⟨n, rfl⟩).trans (le_max_right ..)⟩
  choose B hB₀ hB using hBound
  let C := ∑ c, ∑ i, B c i
  have hC : 0 ≤ C := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => hB₀ c i
  have hCi (c : Fin m) (i : Fin 4) : B c i ≤ C :=
    (Finset.single_le_sum (fun i _ => hB₀ c i) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun c _ => Finset.sum_nonneg fun i _ => hB₀ c i)
        (Finset.mem_univ c))
  refine ⟨(m : ℝ) * C, by positivity, fun n i => ?_⟩
  have hEq (c : Fin m) := ae_mono (Measure.restrict_mono hUK le_rfl) (hL.1 n c i)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hU,
    Filter.eventually_all.mpr hEq] with x hx hEqx
  let v : V := ((s n).a i).val.1 x
  have hSum : (∑ c : Fin m, colorRead b c v • b c) = v :=
    (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1 v
  have hColor (c : Fin m) : ‖colorRead b c v‖ ≤ C := by
    rw [← hEqx c (hUK hx)]
    exact ((L.reps n c i).norm_coe_le_norm _).trans ((hB c i n).trans (hCi c i))
  change ‖v‖ ≤ _
  rw [← hSum]
  calc
    _ ≤ ∑ c : Fin m, ‖colorRead b c v • b c‖ := norm_sum_le _ _
    _ ≤ ∑ _c : Fin m, C := Finset.sum_le_sum fun c _ => by
      simpa only [norm_smul, b.norm_eq_one, mul_one] using hColor c
    _ = _ := by simp

private theorem physical_transition_eq (c d y : E4) (r t ρ : ℝ)
    (hρ : 0 < ρ) (ht : 0 < t) :
    (fun x : E4 => (ρ * t)⁻¹ • (((y + ρ • c) + (ρ * r) • x) - (y + ρ • d))) =
      (fun x : E4 => t⁻¹ • ((c + r • x) - d)) := by
  funext x
  have hTranslate : (y + ρ • c) + (ρ * r) • x - (y + ρ • d) =
      ρ • ((c + r • x) - d) := by
    rw [smul_sub, smul_add, smul_smul]
    abel
  rw [hTranslate, smul_smul, show (ρ * t)⁻¹ * ρ = t⁻¹ by field_simp [hρ.ne', ht.ne']]

private theorem physical_ratio_eq (ρ r t : ℝ) (hρ : 0 < ρ) (ht : 0 < t) :
    (ρ * r) / (ρ * t) = r / t := by
  field_simp [hρ.ne', ht.ne']

private theorem affine_overlap_preserving {I : Type u} (c : I → E4) (radius : I → ℝ)
    (hRadius : ∀ i, 0 < radius i) (i j : I) (O : Set E4) (hO : MeasurableSet O) :
    let T := actualAtlasCoordinateTransition c radius i j
    MeasurePreserving T ((volume : Measure E4).restrict O)
      (ENNReal.ofReal (((radius i / radius j) ^ 4)⁻¹) • (volume : Measure E4).restrict (T '' O)) := by
  intro T
  have hForm : T = fun x => (radius j)⁻¹ • (c i - c j) + (radius i / radius j) • x :=
    funext fun x =>
      (the_actual_affine_charts_identify_their_common_point (c i) (c j) (radius i) (radius j)
        (hRadius i) (hRadius j)).2.2.1 x |>.2
  rw [hForm]
  obtain ⟨hEmb, _, hMap, _⟩ := the_actual_affine_overlap_measure_has_its_fourth_power_factor
    ((radius j)⁻¹ • (c i - c j)) (radius i / radius j) O (div_pos (hRadius i) (hRadius j)) hO
  exact ⟨hEmb.measurable, hMap⟩

private theorem affine_lpSix {Y : Type*} [NormedAddCommGroup Y]
    {T : E4 → E4} {ν ν' : Measure E4} {δ : ℝ} (hδ : 0 < δ)
    (hMap : MeasurePreserving T ν (ENNReal.ofReal δ • ν'))
    {f : E4 → Y} (hf : MemLp f 6 ν') :
    MemLp (f ∘ T) 6 ν ∧ lpNorm (f ∘ T) 6 ν = (ENNReal.ofReal δ ^ (1 / (6 : ℝ≥0∞)).toReal).toReal *
      lpNorm f 6 ν' := by
  have hWeighted := hf.smul_measure (c := ENNReal.ofReal δ) ENNReal.ofReal_ne_top
  refine ⟨hWeighted.comp_measurePreserving hMap, ?_⟩
  simp only [← toReal_eLpNorm]
  rw [eLpNorm_comp_measurePreserving hWeighted.aestronglyMeasurable hMap,
    eLpNorm_smul_measure_of_ne_zero (by simp [hδ]) f 6 ν']
  exact ENNReal.toReal_mul



private theorem relative_first_pointwise (H : Matrix2) (A B : V) (op : ℝ) (hOp : 0 ≤ op)
    (hRead : ∀ v : V, ‖matrixRead v‖ ≤ op * ‖v‖) (a b : ℝ) (hH : ‖H‖ ≤ 1)
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖H * matrixRead B - matrixRead A * H‖ ≤ mulBoundConst * op * (a + b) := by
  have hRA : ‖matrixRead A‖ ≤ op * a := by
    exact (hRead A).trans (mul_le_mul_of_nonneg_left hA hOp)
  have hRB : ‖matrixRead B‖ ≤ op * b := by
    exact (hRead B).trans (mul_le_mul_of_nonneg_left hB hOp)
  have hMul := mulBoundConst_pos.le
  have ha := (norm_nonneg A).trans hA
  have hb := (norm_nonneg B).trans hB
  calc
    _ ≤ ‖H * matrixRead B‖ + ‖matrixRead A * H‖ := norm_sub_le _ _
    _ ≤ mulBoundConst * ‖H‖ * ‖matrixRead B‖ +
        mulBoundConst * ‖matrixRead A‖ * ‖H‖ :=
      add_le_add (norm_matrix_mul_le ..) (norm_matrix_mul_le ..)
    _ ≤ mulBoundConst * 1 * (op * b) + mulBoundConst * (op * a) * 1 := by
      gcongr
    _ = _ := by ring

private theorem relative_second_pointwise (H G : Matrix2) (A B J K : V)
    (op : ℝ) (hOp : 0 ≤ op) (hRead : ∀ v : V, ‖matrixRead v‖ ≤ op * ‖v‖)
    (a b d : ℝ) (hH : ‖H‖ ≤ 1) (hG : ‖G‖ ≤ d)
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖G * matrixRead B + H * matrixRead K - matrixRead J * H - matrixRead A * G‖ ≤
      mulBoundConst * op * d * (a + b) +
        (mulBoundConst * op) * ‖J‖ + (mulBoundConst * op) * ‖K‖ := by
  have hRA : ‖matrixRead A‖ ≤ op * a := by
    exact (hRead A).trans (mul_le_mul_of_nonneg_left hA hOp)
  have hRB : ‖matrixRead B‖ ≤ op * b := by
    exact (hRead B).trans (mul_le_mul_of_nonneg_left hB hOp)
  have hRJ : ‖matrixRead J‖ ≤ op * ‖J‖ := hRead J
  have hRK : ‖matrixRead K‖ ≤ op * ‖K‖ := hRead K
  have hMul := mulBoundConst_pos.le
  have ha := (norm_nonneg A).trans hA
  have hb := (norm_nonneg B).trans hB
  have hd := (norm_nonneg G).trans hG
  calc
    _ ≤ ‖G * matrixRead B‖ + ‖H * matrixRead K‖ + ‖matrixRead J * H‖ + ‖matrixRead A * G‖ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ mulBoundConst * ‖G‖ * ‖matrixRead B‖ + mulBoundConst * ‖H‖ * ‖matrixRead K‖ +
        mulBoundConst * ‖matrixRead J‖ * ‖H‖ + mulBoundConst * ‖matrixRead A‖ * ‖G‖ :=
      add_le_add (add_le_add (add_le_add (norm_matrix_mul_le ..) (norm_matrix_mul_le ..))
        (norm_matrix_mul_le ..)) (norm_matrix_mul_le ..)
    _ ≤ mulBoundConst * d * (op * b) + mulBoundConst * 1 * (op * ‖K‖) +
        mulBoundConst * (op * ‖J‖) * 1 + mulBoundConst * (op * a) * d := by
      gcongr
    _ = _ := by ring

private theorem relative_overlap_bounds (O : Set E4) (hOB : O ⊆ Ball)
    (op : ℝ) (hOp : 0 ≤ op) (hRead : ∀ v : V, ‖matrixRead v‖ ≤ op * ‖v‖)
    (h : E4 → Matrix2) (a b : Fin 4 → E4 → V) (J K : Fin 4 → Fin 4 → E4 → V)
    (A B D E : ℝ) (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (hD₀ : 0 ≤ D) (hE₀ : 0 ≤ E)
    (hW : overlapRelativeW26 O h a b J K) (hH : ∀ x, ‖h x‖ ≤ 1)
    (hA : ∀ i, ∀ᵐ x ∂(volume.restrict O), ‖a i x‖ ≤ A)
    (hB : ∀ i, ∀ᵐ x ∂(volume.restrict O), ‖b i x‖ ≤ B)
    (hJ : ∀ j i, MemLp (J j i) 6 (volume.restrict O) ∧ lpNorm (J j i) 6 (volume.restrict O) ≤ D)
    (hK : ∀ j i, MemLp (K j i) 6 (volume.restrict O) ∧ lpNorm (K j i) 6 (volume.restrict O) ≤ E) :
    let ν := (volume : Measure E4).restrict O
    let W := lpNorm (fun _ : E4 => (1 : ℝ)) 6 ν
    let F := mulBoundConst * op
    let R := F * (A + B)
    let C := W + R * W + (F * R * (A + B)) * W + F * (D + E)
    0 ≤ C ∧ lpNorm h 6 ν ≤ C ∧
      (∀ i, lpNorm (overlapRelativeRow h a b i) 6 ν ≤ C) ∧
      ∀ j i, lpNorm (overlapRelativeSecondRow h a b J K j i) 6 ν ≤ C := by
  intro ν W F R C
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict_of_subset_ball hOB
  have hF : 0 ≤ F := mul_nonneg mulBoundConst_pos.le hOp
  have hR : 0 ≤ R := mul_nonneg hF (add_nonneg hA₀ hB₀)
  have hW₀ : 0 ≤ W := lpNorm_nonneg
  let S := F * R * (A + B)
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg hF hR) (add_nonneg hA₀ hB₀)
  have hFirst (i : Fin 4) : ∀ᵐ x ∂ν, ‖overlapRelativeRow h a b i x‖ ≤ R := by
    filter_upwards [hA i, hB i] with x ha hb
    exact relative_first_pointwise (h x) (a i x) (b i x) op hOp hRead A B (hH x) ha hb
  have hSecond (j i : Fin 4) : ∀ᵐ x ∂ν,
      ‖overlapRelativeSecondRow h a b J K j i x‖ ≤ S + F * ‖J j i x‖ + F * ‖K j i x‖ := by
    filter_upwards [hA i, hB i, hFirst j] with x ha hb hg
    exact relative_second_pointwise (h x) (overlapRelativeRow h a b j x)
      (a i x) (b i x) (J j i x) (K j i x) op hOp hRead A B R (hH x) hg ha hb
  have hConst (t : ℝ) (ht : 0 ≤ t) : lpNorm (fun _ : E4 => t) 6 ν = t * W := by
    simpa only [mul_one, Real.norm_of_nonneg ht] using lpSix_const_mul ν t (fun _ => 1)
  have hJW (j i : Fin 4) :
      lpNorm (fun x => F * ‖J j i x‖) 6 ν ≤ F * D := by
    rw [lpSix_const_mul, Real.norm_of_nonneg hF, lpNorm_norm (hJ j i).1.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (hJ j i).2 hF
  have hKW (j i : Fin 4) :
      lpNorm (fun x => F * ‖K j i x‖) 6 ν ≤ F * E := by
    rw [lpSix_const_mul, Real.norm_of_nonneg hF, lpNorm_norm (hK j i).1.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left (hK j i).2 hF
  have hJmem (j i : Fin 4) : MemLp (fun x => F * ‖J j i x‖) 6 ν :=
    (hJ j i).1.norm.const_smul F
  have hKmem (j i : Fin 4) : MemLp (fun x => F * ‖K j i x‖) 6 ν :=
    (hK j i).1.norm.const_smul F
  have hSmem : MemLp (fun _ : E4 => S) 6 ν := memLp_const _
  have hC₁ : W ≤ C := by
    change W ≤ W + R * W + S * W + F * (D + E)
    nlinarith [mul_nonneg hR hW₀, mul_nonneg hS hW₀, mul_nonneg hF (add_nonneg hD₀ hE₀)]
  have hC₂ : R * W ≤ C := by
    change R * W ≤ W + R * W + S * W + F * (D + E)
    nlinarith [mul_nonneg hS hW₀, mul_nonneg hF (add_nonneg hD₀ hE₀)]
  have hC₃ : S * W + F * D + F * E ≤ C := by
    change S * W + F * D + F * E ≤ W + R * W + S * W + F * (D + E)
    nlinarith [mul_nonneg hR hW₀]
  refine ⟨hW₀.trans hC₁, ?_, ?_, ?_⟩
  · exact (lpSix_of_ae_le hW.1.aestronglyMeasurable (memLp_const 1)
      (Eventually.of_forall hH)).trans hC₁
  · intro i
    exact ((lpSix_of_ae_le (hW.2.1 i).1.aestronglyMeasurable (memLp_const R) (hFirst i)).trans_eq
      (hConst R hR)).trans hC₂
  · intro j i
    let g : E4 → ℝ := fun x => F * ‖J j i x‖
    let k : E4 → ℝ := fun x => F * ‖K j i x‖
    let q : E4 → ℝ := fun _ => S
    have hDom : MemLp ((q + g) + k) 6 ν := (hSmem.add (hJmem j i)).add (hKmem j i)
    calc
      _ ≤ lpNorm ((q + g) + k) 6 ν := lpSix_of_ae_le
        (hW.2.2 j i).1.aestronglyMeasurable hDom (hSecond j i)
      _ ≤ lpNorm (q + g) 6 ν + lpNorm k 6 ν :=
        lpNorm_add_le (f := q + g) (g := k) (hSmem.add (hJmem j i)) (by norm_num)
      _ ≤ lpNorm q 6 ν + lpNorm g 6 ν + lpNorm k 6 ν :=
        add_le_add (lpNorm_add_le (f := q) (g := g) hSmem (by norm_num)) le_rfl
      _ ≤ S * W + F * D + F * E := by
        have hq : lpNorm q 6 ν = S * W := hConst S hS
        rw [hq]
        exact add_le_add (add_le_add le_rfl (hJW j i)) (hKW j i)
      _ ≤ C := hC₃



theorem the_same_actual_coulomb_atlas_has_its_actual_affine_overlap_jets :
    ExpectedActualCoulombAtlasHasItsActualAffineOverlapJets.{u} := by
  classical
  intro I _ c radius y ρ f A m b X Cpt core U ambient T W ψ hRadius hρ
    s L g E Z Q C₃ C₆ C_sec A₀ M hA₀ hQ hC₃ hC₆ hW16 hLimit hGauge hSource a J h aR JR
  have hOpenU : IsOpen U := Metric.isOpen_ball
  have hUCpt : U ⊆ Cpt := (Metric.ball_subset_ball (by norm_num :
    (1 / 8 : ℝ) ≤ 3 / 16)).trans Metric.ball_subset_closedBall
  have hUInner : U ⊆ innerBall := Metric.ball_subset_ball (by norm_num)
  have hUBall : U ⊆ Ball := Metric.ball_subset_ball (by norm_num)
  have hSub (i j : I) : W i j ⊆ U := Set.inter_subset_left
  have hGeom (i j : I) : IsOpen (W i j) ∧ T i j '' W i j = W j i := by
    have hInv := (the_actual_affine_charts_identify_their_common_point (c i) (c j)
      (radius i) (radius j) (hRadius i) (hRadius j))
    have hLeft : Function.LeftInverse (T j i) (T i j) := hInv.1
    have hRight : Function.RightInverse (T j i) (T i j) := hInv.2.1
    refine ⟨(the_actual_affine_overlap_domains_transport_their_same_open_sets (c i) (c j)
      (radius i) (radius j) U U (hRadius i) (hRadius j) hOpenU hOpenU).1, ?_⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.2, by change T j i (T i j z) ∈ U; rw [hLeft z]; exact hz.1⟩
    · intro hx
      refine ⟨T j i x, ⟨hx.2, ?_⟩, hRight x⟩
      change T i j (T j i x) ∈ U
      rw [hRight x]
      exact hx.1
  let P := fun n i => y n + ρ n • c i
  let r := fun n i => ρ n * radius i
  have hR (n : ℕ) (i : I) : 0 < r n i := mul_pos (hρ n) (hRadius i)
  let S := fun n i j (x : E4) => (r n j)⁻¹ • ((P n i + r n i • x) - P n j)
  have hS (n : ℕ) (i j : I) : S n i j = T i j :=
    physical_transition_eq (c i) (c j) (y n) (radius i) (radius j) (ρ n) (hρ n) (hRadius j)
  have hRatio (n : ℕ) (i j : I) : r n i / r n j = radius i / radius j :=
    physical_ratio_eq (ρ n) (radius i) (radius j) (hρ n) (hRadius j)
  have hCocycle (n : ℕ) := the_actual_affine_triple_overlaps_keep_their_literal_gauge_cocycle
    I c radius (fun i => (s i n).aGauge) hRadius
  refine ⟨?_, hGeom, fun n i x => ((hCocycle n).2.1 i x).2,
    fun n i j k x => (hCocycle n).2.2 i j k x, ?_⟩
  · intro n i j x
    rw [← hS n i j]
    exact (the_actual_affine_charts_identify_their_common_point (P n i) (P n j)
      (r n i) (r n j) (hR n i) (hR n j)).2.2.1 x |>.1
  have hUbound (i : I) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n k,
      ∀ᵐ x ∂(volume.restrict U), ‖a n i k x‖ ≤ B :=
    stage_uniform_bound b (s i) (L i) hOpenU.measurableSet hUCpt (hLimit i)
  choose B hB₀ hB using hUbound
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  obtain ⟨op, hOp, hOpBound⟩ := read.bound
  have hReadBound (v : V) : ‖matrixRead v‖ ≤ op * ‖v‖ := by
    rw [← hRead]
    exact hOpBound v
  let R := C₃ * (2 * |M| + |1 + E + Z| * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 * A₀)))
  let D := C₆ * (2 * |M| + |1 + E + Z| * R + Q * R ^ 2)
  let Dv := (m : ℝ) * D
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hDv : 0 ≤ Dv := by dsimp [Dv, D]; positivity
  have hStage (n : ℕ) (i : I) (O : Set E4) (hO : IsOpen O) (hOU : O ⊆ U) :
      let ν := (volume : Measure E4).restrict O
      (∀ k, MemLp (a n i k) ⊤ ν ∧ ∀ᵐ x ∂ν, ‖a n i k x‖ ≤ B i) ∧
      ∀ l k, MemLp (J n i l k) 6 ν ∧ lpNorm (J n i l k) 6 ν ≤ Dv ∧
        overlapWeakDerivative O (fun x => matrixRead (a n i k x))
          (fun x => matrixRead (J n i l k x)) l := by
    intro ν
    let v := s i n
    have hInner := hOU.trans hUInner
    have hOB := hOU.trans hUBall
    have hMeasInner : ν ≤ (volume : Measure E4).restrict innerBall :=
      Measure.restrict_mono hInner le_rfl
    obtain ⟨ha, hJ, hWeak⟩ := stage_color_graph_and_bound b v E Z Q C₃ C₆ C_sec A₀ M
      hQ hC₃ hC₆ (hW16 n i).1 (hW16 n i).2
    have hNative := stage_native_weak_rows b v O hOB
      (fun α k => (ha α k).mono_measure hMeasInner)
      (fun α l k => (hJ α l k).1.mono_measure hMeasInner)
      (hWeak O hO hInner)
    refine ⟨fun k => ?_, fun l k => ?_⟩
    · have hb : ∀ᵐ x ∂ν, ‖a n i k x‖ ≤ B i :=
        ae_mono (Measure.restrict_mono hOU le_rfl) (hB i n k)
      exact ⟨memLp_top_of_bound (hNative.1 k).aestronglyMeasurable (B i) hb, hb⟩
    · let G := fun α => derivativeColor b v.a α l k
      have hFullMem (α : Fin m) : MemLp (G α) 6 ((volume : Measure E4).restrict innerBall) :=
        (hJ α l k).1
      have hEq : recoverNativeColorValue b G = J n i l k := funext fun x =>
        (the_same_actual_color_reads_preserve_the_original_adjoint_values m b).2.1 _
      refine ⟨?_, ?_, ?_⟩
      · rw [← hEq]
        exact same_color_sum_memLp b G (fun α => (hFullMem α).mono_measure hMeasInner)
      · rw [← hEq]
        exact same_color_sum_lpSix b G (fun α => (hFullMem α).mono_measure hMeasInner) D
          (fun α => (lpSix_mono_measure (hFullMem α) hMeasInner).trans (hJ α l k).2)
      · simpa only [hRead] using read_native_weak_rows read hOB hNative l k
  let σ := fun i j => radius i / radius j
  have hσ (i j : I) : 0 < σ i j := div_pos (hRadius i) (hRadius j)
  let δ := fun i j => ((σ i j) ^ 4)⁻¹
  have hδ (i j : I) : 0 < δ i j := inv_pos.mpr (pow_pos (hσ i j) _)
  let F := mulBoundConst * op
  let H := fun i j => lpNorm (fun _ : E4 => (1 : ℝ)) 6 (volume.restrict (W i j))
  let Br := fun i j => σ i j * B j
  let Dr := fun i j => (σ i j) ^ 2 *
    ((ENNReal.ofReal (δ i j) ^ (1 / (6 : ℝ≥0∞)).toReal).toReal * Dv)
  let q := fun i j => F * (B i + Br i j)
  let budget := fun i j => H i j + q i j * H i j +
    (F * q i j * (B i + Br i j)) * H i j + F * (Dv + Dr i j)
  have hF₀ : 0 ≤ F := mul_nonneg mulBoundConst_pos.le hOp.le
  have hBr (i j : I) : 0 ≤ Br i j := mul_nonneg (hσ i j).le (hB₀ j)
  have hDr (i j : I) : 0 ≤ Dr i j := by dsimp [Dr]; positivity
  have hBudget (i j : I) : 0 ≤ budget i j := by
    have hH : 0 ≤ H i j := lpNorm_nonneg
    have hq : 0 ≤ q i j := mul_nonneg hF₀ (add_nonneg (hB₀ i) (hBr i j))
    exact add_nonneg
      (add_nonneg (add_nonneg hH (mul_nonneg hq hH))
        (mul_nonneg (mul_nonneg (mul_nonneg hF₀ hq) (add_nonneg (hB₀ i) (hBr i j))) hH))
      (mul_nonneg hF₀ (add_nonneg hDv (hDr i j)))
  refine ⟨∑ i, ∑ j, budget i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hBudget i j, ?_⟩
  intro n i j ν
  have hLe : ν ≤ μ := Measure.restrict_mono ((hSub i j).trans hUBall) le_rfl
  let ν' := (volume : Measure E4).restrict (W j i)
  have hLe' : ν' ≤ μ := Measure.restrict_mono ((hSub j i).trans hUBall) le_rfl
  obtain ⟨hLeftA, hLeftJ⟩ := hStage n i (W i j) (hGeom i j).1 (hSub i j)
  obtain ⟨hRightA, hRightJ⟩ := hStage n j (W j i) (hGeom j i).1 (hSub j i)
  obtain ⟨hLeftG, hLeftP⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap
    (W i j) (g i n) (s i n).aGauge (hGeom i j).1 ((hSub i j).trans hUBall)
      (hGauge n i).1 (hGauge n i).2
  obtain ⟨hRightG, hRightP⟩ := the_actual_weak_gauges_restrict_to_their_original_overlap
    (W j i) (g j n) (s j n).aGauge (hGeom j i).1 ((hSub j i).trans hUBall)
      (hGauge n j).1 (hGauge n j).2
  let O' := S n i j '' W i j
  have hImage : O' = W j i := by
    change S n i j '' W i j = W j i
    rw [hS, (hGeom i j).2]
  have hRightOB : O' ⊆ Ball := by
    rw [hImage]
    exact (hSub j i).trans hUBall
  have hRightGauge : MemLp (fun x => ((s j n).aGauge x : Matrix2)) ⊤ (volume.restrict O') := by
    rw [hImage]
    exact hRightG
  have hRightGaugeJet (k : Fin 4) :
      MemLp (fun x => (g j n).2.1 k x) 2 (volume.restrict O') ∧
      overlapWeakDerivative O' (fun x => ((s j n).aGauge x : Matrix2))
        (fun x => (g j n).2.1 k x) k := by
    rw [hImage]
    exact hRightP k
  have hRightSource : ∀ᵐ x ∂((volume : Measure E4).restrict O'), ∀ k,
      (g j n).2.1 k x =
        ((s j n).aGauge x : Matrix2) * matrixRead (r n j • A (f n) k (P n j + r n j • x)) -
          matrixRead (a n j k x) * ((s j n).aGauge x : Matrix2) := by
    rw [hImage]
    exact ae_mono hLe' (hSource n j)
  have hRightField (k : Fin 4) : MemLp (a n j k) ⊤ (volume.restrict O') := by
    rw [hImage]
    exact (hRightA k).1
  have hRightJet (l k : Fin 4) :
      MemLp (J n j l k) 6 (volume.restrict O') ∧
      overlapWeakDerivative O' (fun x => matrixRead (a n j k x))
        (fun x => matrixRead (J n j l k x)) l := by
    rw [hImage]
    exact ⟨(hRightJ l k).1, (hRightJ l k).2.2⟩
  have hRelative : overlapRelativeW26 (W i j) (h n i j) (a n i) (aR n i j) (J n i) (JR n i j) := by
    have hLeftSource := ae_mono hLe (hSource n i)
    have hRel := the_same_actual_different_coulomb_charts_return_their_common_native_relative_w26
      (P n i) (P n j) (r n i) (r n j) (W i j) (s i n).aGauge (s j n).aGauge
      (A (f n)) (a n i) (a n j)
      (fun k x => (g i n).2.1 k x) (fun k x => (g j n).2.1 k x)
      (J n i) (J n j) (hR n i) (hR n j) (hGeom i j).1 ((hSub i j).trans hUBall)
      hRightOB hLeftG hRightGauge hLeftP hRightGaugeJet hLeftSource hRightSource
      (fun k => ⟨(hLeftA k).1, hRightField k⟩)
      (fun l k => ⟨(hLeftJ l k).1, (hRightJet l k).1, (hLeftJ l k).2.2, (hRightJet l k).2⟩)
    change overlapRelativeW26 (W i j) (overlapGaugeValue (s i n).aGauge ((s j n).aGauge ∘ S n i j))
      (a n i) (fun k x => (r n i / r n j) • a n j k (S n i j x))
      (J n i) (fun l k x => (r n i / r n j)^2 • J n j l k (S n i j x)) at hRel
    simpa only [hS n i j, hRatio n i j] using hRel
  have hMap : MeasurePreserving (T i j) ν (ENNReal.ofReal (δ i j) • ν') := by
    have hp := affine_overlap_preserving c radius hRadius i j (W i j) (hGeom i j).1.measurableSet
    change MeasurePreserving (T i j) ν (ENNReal.ofReal (δ i j) • volume.restrict (T i j '' W i j)) at hp
    simpa only [(hGeom i j).2] using hp
  have hPullA (k : Fin 4) : ∀ᵐ x ∂ν, ‖aR n i j k x‖ ≤ Br i j := by
    have hAe : ∀ᵐ x ∂(ENNReal.ofReal (δ i j) • ν'), ‖a n j k x‖ ≤ B j :=
      Measure.ae_smul_measure (hRightA k).2 _
    filter_upwards [hMap.quasiMeasurePreserving.tendsto_ae.eventually hAe] with x hx
    change ‖σ i j • a n j k (T i j x)‖ ≤ Br i j
    rw [norm_smul, Real.norm_of_nonneg (hσ i j).le]
    exact mul_le_mul_of_nonneg_left hx (hσ i j).le
  have hPullJ (l k : Fin 4) : MemLp (JR n i j l k) 6 ν ∧ lpNorm (JR n i j l k) 6 ν ≤ Dr i j := by
    obtain ⟨hMem, hEq⟩ := affine_lpSix (hδ i j) hMap (hRightJ l k).1
    refine ⟨hMem.const_smul ((σ i j)^2), ?_⟩
    change lpNorm (fun x => (σ i j)^2 • (J n j l k ∘ T i j) x) 6 ν ≤ Dr i j
    rw [lpSix_const_smul, hEq, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hRightJ l k).2.1 ENNReal.toReal_nonneg) (sq_nonneg _)
  have hBounds := relative_overlap_bounds (W i j) ((hSub i j).trans hUBall) op hOp.le hReadBound
    (h n i j) (a n i) (aR n i j) (J n i) (JR n i j) (B i) (Br i j) Dv (Dr i j)
    (hB₀ i) (hBr i j) hDv (hDr i j) hRelative
    (fun x => su2_norm_le_one _) (fun k => (hLeftA k).2) hPullA
    (fun l k => ⟨(hLeftJ l k).1, (hLeftJ l k).2.1⟩) hPullJ
  have hLeBudget : budget i j ≤ ∑ i, ∑ j, budget i j :=
    (Finset.single_le_sum (fun j _ => hBudget i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hBudget i j)
        (Finset.mem_univ i))
  exact ⟨hRelative, hBounds.2.1.trans hLeBudget,
    fun k => (hBounds.2.2.1 k).trans hLeBudget, fun l k => (hBounds.2.2.2 l k).trans hLeBudget⟩

#print axioms the_same_actual_coulomb_atlas_has_its_actual_affine_overlap_jets


end KnotHolonomy.ProofExecution20261113.OriginalCoulombAtlasHasItsActualAffineOverlapJets
