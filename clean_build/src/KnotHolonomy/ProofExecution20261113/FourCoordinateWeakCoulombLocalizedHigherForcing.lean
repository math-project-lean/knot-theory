import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombCutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false


namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombLocalizedHigherForcing

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B396:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4b0402f5c716_B396_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B396" then
    IO.FS.withFile "B396_RESIDENT_BOUNDARIES.log" .append fun out => do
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
    (E : GradientCoefficient m) (Z : LinearCoefficient m ⊤) (q : QuadraticCoefficient m)
    (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  χ x * (ζ c a x + linearTerm Z u c a x - quadraticTerm q u c a x) +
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

run_cmd recordBoundary "ACTUAL_COORDINATES_CUTOFF_SUPPORT_AND_RESTRICTION_END"


private abbrev Graph (p₃' r₁₂' : ENNReal)
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₁₂')]
    [ENNReal.HolderConjugate 3 p₃'] [ENNReal.HolderConjugate 12 r₁₂'] :=
  ↥(FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂')

private abbrev graphValues {m : ℕ} {p₃' r₁₂' : ENNReal}
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₁₂')]
    [ENNReal.HolderConjugate 3 p₃'] [ENNReal.HolderConjugate 12 r₁₂']
    (w : Fin m → Graph p₃' r₁₂') : RawField m :=
  fun c i x => (WithLp.ofLp (w c).1).1 i x

private abbrev graphJet {m : ℕ} {p₃' r₁₂' : ENNReal}
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₁₂')]
    [ENNReal.HolderConjugate 3 p₃'] [ENNReal.HolderConjugate 12 r₁₂']
    (w : Fin m → Graph p₃' r₁₂') : RawJet m :=
  fun c j i x => (WithLp.ofLp (w c).1).2 j i x

private abbrev LocalWeakTest {m : ℕ} (O : Set E4) (u : RawField m) (J : RawJet m) : Prop :=
  ∀ (c : Fin m) (i j : Fin 4) (φ : E4 → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => J c j i x * φ x) (volume4.restrict O) ∧
      Integrable (fun x : E4 => u c i x * directional φ j x) (volume4.restrict O) ∧
      (∫ x : E4, J c j i x * φ x ∂(volume4.restrict O)) =
        -(∫ x : E4, u c i x * directional φ j x ∂(volume4.restrict O))

private theorem cutoff_actual_graph_colors (p₃' r₁₂' : ENNReal)
    [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₁₂')]
    [ENNReal.HolderConjugate 3 p₃'] [ENNReal.HolderConjugate 12 r₁₂']
    {m : ℕ} {O : Set E4} (hO : IsOpen O) (χ : E4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (u : RawField m) (J : RawJet m)
    (hu : ∀ c i, MemLp (u c i) 12 (volume4.restrict O))
    (hJ : ∀ c j i, MemLp (J c j i) 3 (volume4.restrict O)) (hLocal : LocalWeakTest O u J) :
    ∃ w : Fin m → Graph p₃' r₁₂',
      (∀ c i, graphValues w c i =ᵐ[volume4] (fun x : E4 => χ x * u c i x)) ∧
      (∀ c j i, graphJet w c j i =ᵐ[volume4]
        (fun x : E4 => χ x * J c j i x + cutoffCross χ u c j i x)) ∧
      (∀ c a, flatCoulomb (graphJet w) c a =ᵐ[volume4]
        (fun x : E4 => χ x * flatCoulomb J c a x +
          (∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * directional χ j x * u c i x))) := by
  have hEach (c : Fin m) :=
    FourCoordinateWeakCoulombCutoff.original_weak_coulomb_cutoff_graph_and_commutator
      3 p₃' 12 r₁₂' (by norm_num) O hO χ hχ hχc hχO (u c) (J c) (hu c) (hJ c) (hLocal c)
  choose w hValue hJet hFlat using hEach
  exact ⟨w, hValue, hJet, hFlat⟩

run_cmd recordBoundary "ACTUAL_B389_GRAPH_AND_CUTOFF_COMMUTATOR_FOR_EACH_COLOR_END"


private theorem higher_force_memLp_and_zero {m : ℕ} {O K : Set E4} (hK : IsCompact K) (hKO : K ⊆ O)
    [Fact (1 ≤ (6 : ENNReal))] [ENNReal.HolderTriple 12 12 6] [ENNReal.HolderTriple ⊤ 6 6]
    (χ : E4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (u ζ : RawField m) (E : GradientCoefficient m) (Z : LinearCoefficient m ⊤)
    (q : QuadraticCoefficient m)
    (hu : ∀ c i, MemLp (u c i) 12 (volume4.restrict O))
    (hζ : ∀ c a, MemLp (ζ c a) ⊤ (volume4.restrict O))
    (c : Fin m) (a : Fin 4) :
    MemLp (cutoffForce χ u ζ E Z q c a) 3 volume4 ∧
    MemLp (cutoffForce χ u ζ E Z q c a) 6 volume4 ∧
    (∀ x : E4, x ∉ K → cutoffForce χ u ζ E Z q c a x = 0) := by
  let ν := volume4.restrict K
  have hν : ν ≤ volume4 := Measure.restrict_le_self
  let : IsFiniteMeasure ν := ⟨by
    change (volume4.restrict K) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  have hRestrict : ν ≤ volume4.restrict O := Measure.restrict_mono_set volume4 hKO
  have huK₁₂ (d : Fin m) (i : Fin 4) : MemLp (u d i) 12 ν := (hu d i).mono_measure hRestrict
  have huK (d : Fin m) (i : Fin 4) : MemLp (u d i) 6 ν :=
    (huK₁₂ d i).mono_exponent (by norm_num)
  have hζK : MemLp (ζ c a) 6 ν := ((hζ c a).mono_measure hRestrict).mono_exponent le_top
  have hχc : HasCompactSupport χ := compact_of_tsupport_subset hK hχK
  have hχTop : MemLp χ ⊤ volume4 := hχ.continuous.memLp_of_hasCompactSupport hχc
  have hDχTop (j : Fin 4) : MemLp (directional χ j) ⊤ volume4 :=
    (directional_smooth hχ j).continuous.memLp_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hχc (basis j))
  have hCross (d : Fin m) (j i : Fin 4) : MemLp (cutoffCross χ u d j i) 6 ν :=
    ((hDχTop j).mono_measure hν).fun_mul (huK d i)
  have hZ : MemLp (linearTerm Z u c a) 6 ν := by
    apply memLp_finsetSum Finset.univ
    intro d _
    apply memLp_finsetSum Finset.univ
    intro i _
    exact ((Lp.memLp (Z c a d i)).mono_measure hν).fun_mul (huK d i)
  have hQ : MemLp (quadraticTerm q u c a) 6 ν := by
    apply memLp_finsetSum Finset.univ
    intro d _
    apply memLp_finsetSum Finset.univ
    intro j _
    apply memLp_finsetSum Finset.univ
    intro e _
    apply memLp_finsetSum Finset.univ
    intro i _
    have hPair : MemLp (fun x : E4 => u d j x * u e i x) 6 ν :=
      (huK₁₂ d j).fun_mul (huK₁₂ e i)
    simpa only [mul_assoc] using
      ((Lp.memLp (q c a d j e i)).mono_measure hν).fun_mul hPair
  have hχForce : MemLp
      (fun x : E4 => χ x * (ζ c a x + linearTerm Z u c a x - quadraticTerm q u c a x)) 6 ν :=
    (hχTop.mono_measure hν).fun_mul ((hζK.add hZ).sub hQ)
  have hFlat : MemLp (flatCoulomb (cutoffCross χ u) c a) 6 ν := by
    apply memLp_finsetSum Finset.univ
    intro j _
    apply memLp_finsetSum Finset.univ
    intro i _
    exact (hCross c j i).const_mul (coefficient j a i)
  have hMetric : MemLp (metricTerm E (cutoffCross χ u) c a) 6 ν := by
    apply memLp_finsetSum Finset.univ
    intro d _
    apply memLp_finsetSum Finset.univ
    intro j _
    apply memLp_finsetSum Finset.univ
    intro i _
    exact ((Lp.memLp (E c a d j i)).mono_measure hν).fun_mul (hCross d j i)
  have hForceForm : cutoffForce χ u ζ E Z q c a =
      (fun x : E4 => χ x * (ζ c a x + linearTerm Z u c a x - quadraticTerm q u c a x)) +
        flatCoulomb (cutoffCross χ u) c a - metricTerm E (cutoffCross χ u) c a := by
    funext x
    simp only [cutoffForce, flatCoulomb, metricTerm, cutoffCross, Pi.add_apply, Pi.sub_apply, mul_assoc]
  have hForceK : MemLp (cutoffForce χ u ζ E Z q c a) 6 ν := by
    rw [hForceForm]
    exact (hχForce.add hFlat).sub hMetric
  have hZero (x : E4) (hx : x ∉ K) : cutoffForce χ u ζ E Z q c a x = 0 := by
    simp only [cutoffForce, zero_outside_cutoff hχK hx, directional_zero_outside_cutoff hχK hx,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
  exact ⟨memLp_from_restriction hK.isClosed.measurableSet (hForceK.mono_exponent (by norm_num)) hZero,
    memLp_from_restriction hK.isClosed.measurableSet hForceK hZero, hZero⟩

run_cmd recordBoundary "ACTUAL_COMPACT_QUADRATIC_FORCE_AT_SIX_AND_THREE_END"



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

private theorem assemble_higher_localized_equation {m : ℕ} {O : Set E4} (hO : MeasurableSet O)
    {χ : E4 → ℝ} (hχO : tsupport χ ⊆ O) (u ζ : RawField m) (J : RawJet m)
    (E : GradientCoefficient m) (Z : LinearCoefficient m ⊤) (q : QuadraticCoefficient m)
    (hOriginal : LocalEquation O u ζ J E Z q)
    (jet : RawJet m) (f : RawField m)
    (hJet : ∀ d j i, jet d j i =ᵐ[volume4]
      (fun x : E4 => χ x * J d j i x + cutoffCross χ u d j i x))
    (hFlat : ∀ c a, flatCoulomb jet c a =ᵐ[volume4]
      (fun x : E4 => χ x * flatCoulomb J c a x +
        (∑ j : Fin 4, ∑ i : Fin 4, coefficient j a i * directional χ j x * u c i x)))
    (hForce : ∀ c a, f c a =ᵐ[volume4] cutoffForce χ u ζ E Z q c a) :
    ∀ c a, flatCoulomb jet c a =ᵐ[volume4]
      (fun x : E4 => f c a x + metricTerm E jet c a x) := by
  intro c a
  have hCutLocal : (fun x : E4 => χ x * flatCoulomb J c a x) =ᵐ[volume4]
      (fun x : E4 => χ x *
        (ζ c a x + metricTerm E J c a x + linearTerm Z u c a x - quadraticTerm q u c a x)) := by
    have hOn := (ae_restrict_iff' hO).1 (hOriginal c a)
    filter_upwards [hOn] with x hx
    by_cases hxO : x ∈ O
    · exact congrArg (χ x * ·) (hx hxO)
    · rw [zero_outside_cutoff hχO hxO, zero_mul, zero_mul]
  have hAllJets : ∀ᵐ x : E4 ∂volume4, ∀ d j i, jet d j i x = χ x * J d j i x + cutoffCross χ u d j i x :=
    ae_all_iff.2 fun d => ae_all_iff.2 fun j => ae_all_iff.2 fun i => hJet d j i
  filter_upwards [hCutLocal, hAllJets, hFlat c a, hForce c a]
    with x hxLocal hxJets hxFlat hxForce
  have hMetricAt : metricTerm E jet c a x =
      χ x * metricTerm E J c a x + metricTerm E (cutoffCross χ u) c a x := by
    calc
      _ = metricTerm E (fun d j i y => χ y * J d j i y + cutoffCross χ u d j i y) c a x := by
        simp only [metricTerm, hxJets]
      _ = _ := metric_cutoff_expansion E J (cutoffCross χ u) χ c a x
  have hForceAt : cutoffForce χ u ζ E Z q c a x =
      χ x * (ζ c a x + linearTerm Z u c a x - quadraticTerm q u c a x) + flatCoulomb (cutoffCross χ u) c a x -
        metricTerm E (cutoffCross χ u) c a x := by
    simp only [cutoffForce, flatCoulomb, metricTerm, cutoffCross, mul_assoc]
  have hFlatAt : flatCoulomb jet c a x = χ x * flatCoulomb J c a x +
      flatCoulomb (cutoffCross χ u) c a x := by
    simpa only [flatCoulomb, cutoffCross, mul_assoc] using hxFlat
  change flatCoulomb jet c a x = f c a x + metricTerm E jet c a x
  change f c a x = cutoffForce χ u ζ E Z q c a x at hxForce
  rw [hxForce, hForceAt, hMetricAt, hFlatAt, hxLocal]
  ring

run_cmd recordBoundary "ORIGINAL_NEGATIVE_QUADRATIC_AND_SIGNED_CUTOFF_EQUATION_END"

set_option linter.unusedVariables false in
theorem original_weak_coulomb_localized_three_six_forcing :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      ∀ (p₃' r₁₂' : ENNReal)
        [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (6 : ENNReal))]
        [Fact (1 ≤ (12 : ENNReal))] [Fact (1 ≤ (⊤ : ENNReal))]
        [Fact (1 ≤ p₃')] [Fact (1 ≤ r₁₂')] [ENNReal.HolderConjugate 3 p₃']
        [ENNReal.HolderConjugate 12 r₁₂'] [ENNReal.HolderTriple ⊤ 12 12]
        [ENNReal.HolderTriple 12 12 6] [ENNReal.HolderTriple ⊤ 6 6],
        let X := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂';
        ∀ (m : ℕ) (O K : Set E4), IsOpen O → IsCompact K → K ⊆ O →
          ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
          ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
            (Z : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
            (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
            (ζ u : Fin m → Fin 4 → E4 → ℝ) (J : Fin m → Fin 4 → Fin 4 → E4 → ℝ),
            (∀ c a, MemLp (ζ c a) ⊤ (μ.restrict O)) →
            (∀ c i, MemLp (u c i) 12 (μ.restrict O)) →
            (∀ c j i, MemLp (J c j i) 3 (μ.restrict O)) →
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
              χ x * (ζ c a x +
                (∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x) -
                (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
                  q c a d j e i x * u d j x * u e i x)) +
              (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * u c i x) -
              (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * D χ j x * u d i x);
            ∃ (w : Fin m → X)
              (f₃ : Fin m → Fin 4 → Lp ℝ 3 μ) (f₆ : Fin m → Fin 4 → Lp ℝ 6 μ),
              (∀ c i, (fun x : E4 => (WithLp.ofLp (w c).1).1 i x) =ᵐ[μ] (fun x : E4 => χ x * u c i x)) ∧
              (∀ c j i, (fun x : E4 => (WithLp.ofLp (w c).1).2 j i x) =ᵐ[μ]
                (fun x : E4 => χ x * J c j i x + D χ j x * u c i x)) ∧
              (∀ c a, (fun x : E4 => f₃ c a x) =ᵐ[μ] force c a ∧
                (fun x : E4 => f₆ c a x) =ᵐ[μ] force c a ∧
                (fun x : E4 => f₆ c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) ∧
              (∀ c a,
                (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp (w c).1).2 j i x) =ᵐ[μ]
                (fun x : E4 => f₃ c a x +
                  (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
                    E c a d j i x * (WithLp.ofLp (w d).1).2 j i x))) := by
  intro μ S A D p₃' r₁₂' h3 h6 h12 hTop hp₃' hr₁₂' hpp₃ hrr₁₂ hTopTwelve hTwelve hTopSix
    X m O K hO hK hKO χ hχ hχK E Z q ζ u J hζ hu hJ hWeak hOriginal force
  have hχc : HasCompactSupport χ := compact_of_tsupport_subset hK hχK
  have hχO : tsupport χ ⊆ O := hχK.trans hKO
  obtain ⟨w, hValues, hJets, hFlat⟩ :=
    cutoff_actual_graph_colors p₃' r₁₂' hO χ hχ hχc hχO u J hu hJ hWeak
  have hForce (c : Fin m) (a : Fin 4) :
      MemLp (force c a) 3 μ ∧ MemLp (force c a) 6 μ ∧
        (∀ x : E4, x ∉ K → force c a x = 0) :=
    higher_force_memLp_and_zero hK hKO χ hχ hχK u ζ E Z q hu hζ c a
  let f₃ (c : Fin m) (a : Fin 4) : Scalar 3 := (hForce c a).1.toLp (force c a)
  let f₆ (c : Fin m) (a : Fin 4) : Scalar 6 := (hForce c a).2.1.toLp (force c a)
  have hF₃ (c : Fin m) (a : Fin 4) : (fun x : E4 => f₃ c a x) =ᵐ[μ] force c a :=
    (hForce c a).1.coeFn_toLp
  have hF₆ (c : Fin m) (a : Fin 4) : (fun x : E4 => f₆ c a x) =ᵐ[μ] force c a :=
    (hForce c a).2.1.coeFn_toLp
  have hF₆Supp (c : Fin m) (a : Fin 4) :
      (fun x : E4 => f₆ c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ) := by
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae (s := Kᶜ) (hF₆ c a)) ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet.compl] with x hx
    exact (hForce c a).2.2 x hx
  have hEquation := assemble_higher_localized_equation hO.measurableSet hχO u ζ J E Z q hOriginal
    (graphJet w) (fun c a x => f₃ c a x) hJets hFlat hF₃
  exact ⟨w, f₃, f₆, hValues, hJets, (fun c a => ⟨hF₃ c a, hF₆ c a, hF₆Supp c a⟩), hEquation⟩

run_cmd recordBoundary "EXACT_COMMON_HIGHER_FORCE_AND_ORIGINAL_CUTOFF_GRAPH_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombLocalizedHigherForcing

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
