import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombCutoff
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombQuadraticPolarization
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false


namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombCutoffPhysicalCoefficient

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B409:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f04d8f246911_B409_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B409" then
    IO.FS.withFile "B409_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev volume4 : Measure E4 := volume
private abbrev RawField (m : ℕ) := Fin m → Fin 4 → E4 → ℝ
private abbrev RawJet (m : ℕ) := Fin m → Fin 4 → Fin 4 → E4 → ℝ
private abbrev Scalar (p : ENNReal) := Lp ℝ p volume4
private abbrev GradientCoefficient (m : ℕ) :=
  Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Scalar ⊤
private abbrev LinearCoefficient (m : ℕ) (p : ENNReal) :=
  Fin m → Fin 4 → Fin m → Fin 4 → Scalar p
private abbrev QuadraticCoefficient (m : ℕ) :=
  Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → Scalar ⊤

private abbrev directional (f : E4 → ℝ) (j : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis j)

private abbrev coefficient (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ξ : Fin 4 → ℝ := Pi.single k (1 : ℝ)
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

private abbrev flatCoulomb {m : ℕ} (J : RawJet m) (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * J c j i x

private abbrev metricTerm {m : ℕ} (E : GradientCoefficient m) (J : RawJet m)
    (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * J d j i x

private abbrev linearTerm {m : ℕ} {p : ENNReal} (Z : LinearCoefficient m p) (u : RawField m)
    (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  ∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x

private abbrev quadraticTerm {m : ℕ} (q : QuadraticCoefficient m) (u : RawField m)
    (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  ∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
    q c a d j e i x * u d j x * u e i x

private abbrev cutoffCross {m : ℕ} (χ : E4 → ℝ) (u : RawField m) : RawJet m :=
  fun c j i x => directional χ j x * u c i x

private abbrev cutoffForce {m : ℕ} (χ : E4 → ℝ) (u ζ : RawField m)
    (E : GradientCoefficient m) (Z : LinearCoefficient m ⊤) (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  χ x * (ζ c a x + linearTerm Z u c a x) +
    (∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * directional χ j x * u c i x) -
    (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * directional χ j x * u d i x)

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    ContDiff ℝ ∞ (directional f j) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis j)).contDiff.comp (hf.fderiv_right (by simp))

private theorem compact_of_tsupport_subset {f : E4 → ℝ} {K : Set E4} (hK : IsCompact K)
    (h : tsupport f ⊆ K) : HasCompactSupport f :=
  hK.of_isClosed_subset (isClosed_tsupport _) h

private theorem zero_outside_cutoff {χ : E4 → ℝ} {K : Set E4} (hχ : tsupport χ ⊆ K)
    {x : E4} (hx : x ∉ K) : χ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hy => hx (hχ hy))

private theorem directional_zero_outside_cutoff {χ : E4 → ℝ} {K : Set E4}
    (hχ : tsupport χ ⊆ K) {x : E4} (hx : x ∉ K) (j : Fin 4) : directional χ j x = 0 := by
  have hD : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ (fun hy => hx (hχ hy))
  simp only [directional, hD, zero_apply]

private theorem indicator_of_zero_outside {K : Set E4} {f : E4 → ℝ}
    (h : ∀ x : E4, x ∉ K → f x = 0) : K.indicator f = f := by
  funext x
  by_cases hx : x ∈ K
  · exact indicator_of_mem hx f
  · rw [indicator_of_notMem hx, h x hx]

private theorem memLp_from_restriction {K : Set E4} (hK : MeasurableSet K) {f : E4 → ℝ}
    {p : ENNReal} (hf : MemLp f p (volume4.restrict K)) (h : ∀ x : E4, x ∉ K → f x = 0) :
    MemLp f p volume4 := by
  rw [← indicator_of_zero_outside h]
  exact (memLp_indicator_iff_restrict hK).mpr hf

private theorem cutoff_value_norm_le {O : Set E4} (hO : MeasurableSet O) {ρ u : E4 → ℝ}
    (hρ : Continuous ρ) (hρO : tsupport ρ ⊆ O)
    (hRange : ∀ x : E4, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (hu : MemLp u 4 (volume4.restrict O)) (a : Scalar 4)
    (ha : (fun x : E4 => a x) =ᵐ[volume4] fun x : E4 => ρ x * u x) :
    ‖a‖ ≤ ‖hu.toLp u‖ := by
  rw [Lp.norm_def a, Lp.norm_toLp, eLpNorm_congr_ae ha]
  apply ENNReal.toReal_mono hu.eLpNorm_ne_top
  calc
    eLpNorm (fun x : E4 => ρ x * u x) 4 volume4 =
        eLpNorm (O.indicator (fun x : E4 => ρ x * u x)) 4 volume4 := by
      rw [indicator_of_zero_outside (fun x hx => mul_eq_zero_of_left (zero_outside_cutoff hρO hx) _)]
    _ = eLpNorm (fun x : E4 => ρ x * u x) 4 (volume4.restrict O) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hO
    _ ≤ eLpNorm u 4 (volume4.restrict O) := by
      apply eLpNorm_mono (hρ.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      intro x
      change ‖ρ x * u x‖ ≤ ‖u x‖
      rw [norm_mul, Real.norm_eq_abs (ρ x), abs_of_nonneg (hRange x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hRange x).2

run_cmd recordBoundary "ACTUAL_NATIVE_RESTRICTION_AND_CONTRACTIVE_RHO_VALUE_END"


private abbrev Graph (p₂' r₄' : ENNReal)
    [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ p₂')] [Fact (1 ≤ r₄')]
    [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 4 r₄'] :=
  ↥(FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 2 p₂' 4 r₄')

private abbrev graphValues {m : ℕ} {p₂' r₄' : ENNReal}
    [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ p₂')] [Fact (1 ≤ r₄')]
    [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 4 r₄']
    (w : Fin m → Graph p₂' r₄') : RawField m :=
  fun c i x => (WithLp.ofLp (w c).1).1 i x

private abbrev graphJet {m : ℕ} {p₂' r₄' : ENNReal}
    [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ p₂')] [Fact (1 ≤ r₄')]
    [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 4 r₄']
    (w : Fin m → Graph p₂' r₄') : RawJet m :=
  fun c j i x => (WithLp.ofLp (w c).1).2 j i x

private abbrev LocalWeakTest {m : ℕ} (O : Set E4) (u : RawField m) (J : RawJet m) : Prop :=
  ∀ (c : Fin m) (i j : Fin 4) (φ : E4 → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => J c j i x * φ x) (volume4.restrict O) ∧
      Integrable (fun x : E4 => u c i x * directional φ j x) (volume4.restrict O) ∧
      (∫ x : E4, J c j i x * φ x ∂(volume4.restrict O)) =
        -(∫ x : E4, u c i x * directional φ j x ∂(volume4.restrict O))

private theorem cutoff_actual_graph_colors (p₂' r₄' : ENNReal)
    [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ p₂')] [Fact (1 ≤ r₄')]
    [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 4 r₄']
    {m : ℕ} {O : Set E4} (hO : IsOpen O) (χ : E4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (u : RawField m) (J : RawJet m)
    (hu : ∀ c i, MemLp (u c i) 4 (volume4.restrict O))
    (hJ : ∀ c j i, MemLp (J c j i) 2 (volume4.restrict O)) (hLocal : LocalWeakTest O u J) :
    ∃ w : Fin m → Graph p₂' r₄',
      (∀ c i, graphValues w c i =ᵐ[volume4] (fun x : E4 => χ x * u c i x)) ∧
      (∀ c j i, graphJet w c j i =ᵐ[volume4]
        (fun x : E4 => χ x * J c j i x + cutoffCross χ u c j i x)) ∧
      (∀ c a, flatCoulomb (graphJet w) c a =ᵐ[volume4]
        (fun x : E4 => χ x * flatCoulomb J c a x +
          (∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * directional χ j x * u c i x))) := by
  have hEach (c : Fin m) :=
    FourCoordinateWeakCoulombCutoff.original_weak_coulomb_cutoff_graph_and_commutator
      2 p₂' 4 r₄' (by norm_num) O hO χ hχ hχc hχO (u c) (J c) (hu c) (hJ c) (hLocal c)
  choose w hValue hJet hFlat using hEach
  exact ⟨w, hValue, hJet, hFlat⟩

run_cmd recordBoundary "ACTUAL_B389_GRAPH_AND_CUTOFF_COMMUTATOR_FOR_EACH_COLOR_END"

private theorem force_memLp_and_zero {m : ℕ} {O K : Set E4} (hK : IsCompact K) (hKO : K ⊆ O)
    [Fact (1 ≤ (4 : ENNReal))] [ENNReal.HolderTriple ⊤ 4 4]
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (u ζ : RawField m) (E : GradientCoefficient m) (Z : LinearCoefficient m ⊤)
    (hu : ∀ c i, MemLp (u c i) 4 (volume4.restrict O))
    (hζ : ∀ c a, MemLp (ζ c a) ⊤ (volume4.restrict O))
    (c : Fin m) (a : Fin 4) :
    MemLp (cutoffForce χ u ζ E Z c a) 2 volume4 ∧
    MemLp (cutoffForce χ u ζ E Z c a) 3 volume4 ∧
    (∀ x : E4, x ∉ K → cutoffForce χ u ζ E Z c a x = 0) := by
  let ν := volume4.restrict K
  have hν : ν ≤ volume4 := Measure.restrict_le_self
  let : IsFiniteMeasure ν := ⟨by
    change (volume4.restrict K) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  have hRestrict : ν ≤ volume4.restrict O := Measure.restrict_mono_set volume4 hKO
  have huK (d : Fin m) (i : Fin 4) : MemLp (u d i) 4 ν := (hu d i).mono_measure hRestrict
  have hζK : MemLp (ζ c a) 4 ν := ((hζ c a).mono_measure hRestrict).mono_exponent le_top
  have hχc : HasCompactSupport χ := compact_of_tsupport_subset hK hχK
  have hχTop : MemLp χ ⊤ volume4 := hχ.continuous.memLp_of_hasCompactSupport hχc
  have hDχTop (j : Fin 4) : MemLp (directional χ j) ⊤ volume4 :=
    (directional_smooth hχ j).continuous.memLp_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hχc (basis j))
  have hCross (d : Fin m) (j i : Fin 4) : MemLp (cutoffCross χ u d j i) 4 ν :=
    ((hDχTop j).mono_measure hν).fun_mul (huK d i)
  have hZ : MemLp (linearTerm Z u c a) 4 ν := by
    apply memLp_finsetSum Finset.univ
    intro d _
    apply memLp_finsetSum Finset.univ
    intro i _
    exact ((Lp.memLp (Z c a d i)).mono_measure hν).fun_mul (huK d i)
  have hχForce : MemLp (fun x : E4 => χ x * (ζ c a x + linearTerm Z u c a x)) 4 ν :=
    (hχTop.mono_measure hν).fun_mul (hζK.add hZ)
  have hFlat : MemLp (flatCoulomb (cutoffCross χ u) c a) 4 ν := by
    apply memLp_finsetSum Finset.univ
    intro j _
    apply memLp_finsetSum Finset.univ
    intro i _
    exact (hCross c j i).const_mul (coefficient j a i)
  have hMetric : MemLp (metricTerm E (cutoffCross χ u) c a) 4 ν := by
    apply memLp_finsetSum Finset.univ
    intro d _
    apply memLp_finsetSum Finset.univ
    intro j _
    apply memLp_finsetSum Finset.univ
    intro i _
    exact ((Lp.memLp (E c a d j i)).mono_measure hν).fun_mul (hCross d j i)
  have hForceForm : cutoffForce χ u ζ E Z c a =
      (fun x : E4 => χ x * (ζ c a x + linearTerm Z u c a x)) +
        flatCoulomb (cutoffCross χ u) c a - metricTerm E (cutoffCross χ u) c a := by
    funext x
    simp only [cutoffForce, flatCoulomb, metricTerm, cutoffCross, Pi.add_apply, Pi.sub_apply, mul_assoc]
  have hForceK : MemLp (cutoffForce χ u ζ E Z c a) 4 ν := by
    rw [hForceForm]
    exact (hχForce.add hFlat).sub hMetric
  have hZero (x : E4) (hx : x ∉ K) : cutoffForce χ u ζ E Z c a x = 0 := by
    simp only [cutoffForce, zero_outside_cutoff hχK hx, directional_zero_outside_cutoff hχK hx,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  exact ⟨memLp_from_restriction hK.isClosed.measurableSet (hForceK.mono_exponent (by norm_num)) hZero,
    memLp_from_restriction hK.isClosed.measurableSet (hForceK.mono_exponent (by norm_num)) hZero, hZero⟩

run_cmd recordBoundary "ACTUAL_COMPACT_FORCE_AT_BOTH_EXPONENTS_END"


private abbrev LocalEquation {m : ℕ} (O : Set E4) (u ζ : RawField m) (J : RawJet m)
    (E : GradientCoefficient m) (Z : LinearCoefficient m ⊤) (q : QuadraticCoefficient m) : Prop :=
  ∀ c a, flatCoulomb J c a =ᵐ[volume4.restrict O]
    (fun x : E4 => ζ c a x + metricTerm E J c a x + linearTerm Z u c a x - quadraticTerm q u c a x)

private theorem metric_cutoff_expansion {m : ℕ}
    (E : GradientCoefficient m) (J dχu : RawJet m) (χ : E4 → ℝ)
    (c : Fin m) (a : Fin 4) (x : E4) :
    metricTerm E (fun d j i y => χ y * J d j i y + dχu d j i y) c a x =
      χ x * metricTerm E J c a x + metricTerm E dχu c a x := by
  have hFactor : (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
        E c a d j i x * (χ x * J d j i x)) = χ x * metricTerm E J c a x := by
    simp only [metricTerm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [metricTerm, mul_add, Finset.sum_add_distrib] at *
  rw [hFactor]

private theorem assemble_localized_equation {m : ℕ} {O : Set E4} (hO : MeasurableSet O)
    {χ : E4 → ℝ} (hχO : tsupport χ ⊆ O) (u ζ : RawField m) (J : RawJet m)
    (E : GradientCoefficient m) (Z : LinearCoefficient m ⊤) (q : QuadraticCoefficient m)
    (hOriginal : LocalEquation O u ζ J E Z q)
    (value : RawField m) (jet : RawJet m) (B : LinearCoefficient m 4) (f : RawField m)
    (hValues : ∀ d i, value d i =ᵐ[volume4] (fun x : E4 => χ x * u d i x))
    (hJet : ∀ d j i, jet d j i =ᵐ[volume4]
      (fun x : E4 => χ x * J d j i x + cutoffCross χ u d j i x))
    (hFlat : ∀ c a, flatCoulomb jet c a =ᵐ[volume4]
      (fun x : E4 => χ x * flatCoulomb J c a x +
        (∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * directional χ j x * u c i x)))
    (hPolarized : ∀ c a, (fun x : E4 => ∑ e : Fin m, ∑ i : Fin 4, B c a e i x * (χ x * u e i x))
      =ᵐ[volume4] (fun x : E4 => χ x * quadraticTerm q u c a x))
    (hForce : ∀ c a, f c a =ᵐ[volume4] cutoffForce χ u ζ E Z c a) :
    ∀ c a, flatCoulomb jet c a =ᵐ[volume4]
      (fun x : E4 => f c a x + metricTerm E jet c a x - linearTerm B value c a x) := by
  intro c a
  have hCutLocal : (fun x : E4 => χ x * flatCoulomb J c a x) =ᵐ[volume4]
      (fun x : E4 => χ x *
        (ζ c a x + metricTerm E J c a x + linearTerm Z u c a x - quadraticTerm q u c a x)) := by
    have hOn := (ae_restrict_iff' hO).1 (hOriginal c a)
    filter_upwards [hOn] with x hx
    by_cases hxO : x ∈ O
    · exact congrArg (χ x * ·) (hx hxO)
    · rw [zero_outside_cutoff hχO hxO, zero_mul, zero_mul]
  have hAllValues : ∀ᵐ x : E4 ∂volume4, ∀ d i, value d i x = χ x * u d i x :=
    ae_all_iff.2 fun d => ae_all_iff.2 fun i => hValues d i
  have hAllJets : ∀ᵐ x : E4 ∂volume4, ∀ d j i, jet d j i x = χ x * J d j i x + cutoffCross χ u d j i x :=
    ae_all_iff.2 fun d => ae_all_iff.2 fun j => ae_all_iff.2 fun i => hJet d j i
  filter_upwards [hCutLocal, hAllValues, hAllJets, hFlat c a, hPolarized c a, hForce c a]
    with x hxLocal hxValues hxJets hxFlat hxPolarized hxForce
  have hMetricAt : metricTerm E jet c a x =
      χ x * metricTerm E J c a x + metricTerm E (cutoffCross χ u) c a x := by
    calc
      _ = metricTerm E (fun d j i y => χ y * J d j i y + cutoffCross χ u d j i y) c a x := by
        simp only [metricTerm, hxJets]
      _ = _ := metric_cutoff_expansion E J (cutoffCross χ u) χ c a x
  have hPolarizedAt : linearTerm B value c a x = χ x * quadraticTerm q u c a x := by
    calc
      _ = ∑ e : Fin m, ∑ i : Fin 4, B c a e i x * (χ x * u e i x) := by
        simp only [linearTerm, hxValues]
      _ = _ := hxPolarized
  have hForceAt : cutoffForce χ u ζ E Z c a x =
      χ x * (ζ c a x + linearTerm Z u c a x) + flatCoulomb (cutoffCross χ u) c a x -
        metricTerm E (cutoffCross χ u) c a x := by
    simp only [cutoffForce, flatCoulomb, metricTerm, cutoffCross, mul_assoc]
  have hFlatAt : flatCoulomb jet c a x = χ x * flatCoulomb J c a x +
      flatCoulomb (cutoffCross χ u) c a x := by
    simpa only [flatCoulomb, cutoffCross, mul_assoc] using hxFlat
  change flatCoulomb jet c a x = f c a x + metricTerm E jet c a x - linearTerm B value c a x
  change f c a x = cutoffForce χ u ζ E Z c a x at hxForce
  rw [hxForce, hForceAt, hMetricAt, hPolarizedAt, hFlatAt, hxLocal]
  ring

run_cmd recordBoundary "ORIGINAL_SIGNS_CUTOFF_COMMUTATOR_AND_QUADRATIC_REPLACEMENT_END"

set_option linter.unusedVariables false in
theorem original_weak_coulomb_cutoff_local_forcing_with_unrestricted_principal :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      ∀ (p₂' r₄' : ENNReal)
        [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ (⊤ : ENNReal))]
        [Fact (1 ≤ p₂')] [Fact (1 ≤ r₄')] [ENNReal.HolderConjugate 2 p₂']
        [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderTriple ⊤ 4 4],
        let X := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 2 p₂' 4 r₄';
        ∀ (m : ℕ) (O K : Set E4), IsOpen O → IsCompact K → K ⊆ O →
          ∀ (χ ρ : E4 → ℝ),
            ContDiff ℝ ∞ χ → ContDiff ℝ ∞ ρ →
            tsupport χ ⊆ K → tsupport ρ ⊆ K →
            (∀ x : E4, 0 ≤ ρ x ∧ ρ x ≤ 1) →
            (∀ x : E4, χ x ≠ 0 → ρ x = 1) →
          ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
            (Z : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
            (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
            (ζ u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ)
            (M_q M_u : ℝ),
            0 ≤ M_q → 0 ≤ M_u →
            (∀ c a d j e i, ‖q c a d j e i‖ ≤ M_q) →
            (∀ c a, MemLp (ζ c a) ⊤ (μ.restrict O)) →
            ∀ h_u : ∀ c i, MemLp (u c i) 4 (μ.restrict O),
            (∀ c i, ‖(h_u c i).toLp (u c i)‖ ≤ M_u) →
            (∀ c j i, MemLp (J c j i) 2 (μ.restrict O)) →
            (∀ (c : Fin m) (i j : Fin 4) (φ : E4 → ℝ),
              ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
                Integrable (fun x : E4 => J c j i x * φ x) (μ.restrict O) ∧
                Integrable (fun x : E4 => u c i x * D φ j x) (μ.restrict O) ∧
                (∫ x : E4, J c j i x * φ x ∂(μ.restrict O)) =
                  -(∫ x : E4, u c i x * D φ j x ∂(μ.restrict O))) →
            (∀ c a, (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * J c j i x) =ᵐ[μ.restrict O]
              (fun x : E4 => ζ c a x +
                (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * J d j i x) +
                (∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x) -
                (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
                  q c a d j e i x * u d j x * u e i x))) →
            let force := fun (c : Fin m) (a : Fin 4) (x : E4) =>
              χ x * (ζ c a x + (∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x)) +
              (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * u c i x) -
              (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * D χ j x * u d i x);
            ∃ (w : Fin m → X) (B : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ 4 μ)
              (f₂ : Fin m → Fin 4 → Lp ℝ 2 μ) (f₃ : Fin m → Fin 4 → Lp ℝ 3 μ),
              (∀ c i, (fun x : E4 => (WithLp.ofLp (w c).1).1 i x) =ᵐ[μ] (fun x : E4 => χ x * u c i x)) ∧
              (∀ c j i, (fun x : E4 => (WithLp.ofLp (w c).1).2 j i x) =ᵐ[μ]
                (fun x : E4 => χ x * J c j i x + D χ j x * u c i x)) ∧
              (∀ c a d i, ‖B c a d i‖ ≤ ((4 * m : ℕ) : ℝ) * (M_q * M_u) ∧
                (fun x : E4 => B c a d i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) ∧
              (∀ c a, (fun x : E4 => f₂ c a x) =ᵐ[μ] force c a ∧
                (fun x : E4 => f₃ c a x) =ᵐ[μ] force c a ∧
                (fun x : E4 => f₃ c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) ∧
              (∀ c a,
                (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp (w c).1).2 j i x) =ᵐ[μ]
                (fun x : E4 => f₂ c a x +
                  (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
                    E c a d j i x * (WithLp.ofLp (w d).1).2 j i x) -
                  (∑ d : Fin m, ∑ i : Fin 4, B c a d i x * (WithLp.ofLp (w d).1).1 i x))) := by
  intro μ S A D p₂' r₄' h3 h4 hTop hp₂' hr₄' hpp₂ hrr₄ hHolder X m O K hO hK hKO
    χ ρ hχ hρ hχK hρK hρRange hρOne E Z q ζ u J M_q M_u hMq hMu hq hζ hu hNormU
    hJ hWeak hOriginal force
  have hχc : HasCompactSupport χ := compact_of_tsupport_subset hK hχK
  have hρc : HasCompactSupport ρ := compact_of_tsupport_subset hK hρK
  have hχO : tsupport χ ⊆ O := hχK.trans hKO
  have hρO : tsupport ρ ⊆ O := hρK.trans hKO
  obtain ⟨w, hValues, hJets, hFlat⟩ :=
    cutoff_actual_graph_colors p₂' r₄' hO χ hχ hχc hχO u J hu hJ hWeak
  obtain ⟨aGraph, hAValue, _, _⟩ :=
    cutoff_actual_graph_colors p₂' r₄' hO ρ hρ hρc hρO u J hu hJ hWeak
  let a₀ (c : Fin m) (i : Fin 4) : Scalar 4 := (WithLp.ofLp (aGraph c).1).1 i
  have hExtend (c : Fin m) (i : Fin 4) :
      (fun x : E4 => a₀ c i x) =ᵐ[μ] fun x : E4 => ρ x * u c i x := hAValue c i
  have hBound (c : Fin m) (i : Fin 4) : ‖a₀ c i‖ ≤ M_u :=
    (cutoff_value_norm_le hO.measurableSet hρ.continuous hρO hρRange (hu c i) (a₀ c i)
      (hExtend c i)).trans (hNormU c i)
  have hASupp (c : Fin m) (i : Fin 4) :
      (fun x : E4 => a₀ c i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ) := by
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae (s := Kᶜ) (hExtend c i)) ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet.compl] with x hx
    change ρ x * u c i x = 0
    rw [zero_outside_cutoff hρK hx, zero_mul]
  obtain ⟨B, hBNorm, hBSupport, _, hPolarization⟩ :=
    FourCoordinateCoulombQuadraticPolarization.original_coulomb_quadratic_cutoff_polarization
      4 m K hK q a₀ M_q M_u hMq hMu hq hBound hASupp
  have hPolarized := hPolarization χ ρ u hρOne hExtend
  have hForce (c : Fin m) (a : Fin 4) :
      MemLp (force c a) 2 μ ∧ MemLp (force c a) 3 μ ∧
        (∀ x : E4, x ∉ K → force c a x = 0) :=
    force_memLp_and_zero hK hKO χ hχ hχK u ζ E Z hu hζ c a
  let f₂ (c : Fin m) (a : Fin 4) : Scalar 2 := (hForce c a).1.toLp (force c a)
  let f₃ (c : Fin m) (a : Fin 4) : Scalar 3 := (hForce c a).2.1.toLp (force c a)
  have hF₂ (c : Fin m) (a : Fin 4) : (fun x : E4 => f₂ c a x) =ᵐ[μ] force c a :=
    (hForce c a).1.coeFn_toLp
  have hF₃ (c : Fin m) (a : Fin 4) : (fun x : E4 => f₃ c a x) =ᵐ[μ] force c a :=
    (hForce c a).2.1.coeFn_toLp
  have hF₃Supp (c : Fin m) (a : Fin 4) :
      (fun x : E4 => f₃ c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ) := by
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae (s := Kᶜ) (hF₃ c a)) ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet.compl] with x hx
    exact (hForce c a).2.2 x hx
  have hEquation := assemble_localized_equation hO.measurableSet hχO u ζ J E Z q hOriginal
    (graphValues w) (graphJet w) B (fun c a x => f₂ c a x)
    hValues hJets hFlat hPolarized hF₂
  exact ⟨w, B, f₂, f₃, hValues, hJets,
    (fun c a d i => ⟨hBNorm c a d i, hBSupport c a d i⟩),
    (fun c a => ⟨hF₂ c a, hF₃ c a, hF₃Supp c a⟩), hEquation⟩

run_cmd recordBoundary "EXACT_ACTUAL_LOCALIZED_TWO_EXPONENT_FORCING_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombCutoffPhysicalCoefficient

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
