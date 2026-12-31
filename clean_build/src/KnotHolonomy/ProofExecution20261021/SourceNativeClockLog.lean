import KnotHolonomy.ProofExecution20261021.SourceNativeTubeTransition
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Compact

/-! Actual small-arc clock log on the original full source tube, including its axis.
Draft only: Root gate/official registration/atomic admission precede Native.
No normal-angle axis regularity, beta primitive or gauge/collar construction is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.ProofExecution20261021.SourceNativeClockLog
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family
open KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open KnotHolonomy.ProofExecution20261021 SourceMarkedFamilyAlignment

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceNativeClockLog.LAST.txt" "CLOCK_LOG_START_NOT_PASS")
  Lean.logInfo "CLOCK_LOG_START_NOT_PASS"

/-- The actual first component of the same fixed tube transition. -/
def clockSigma (m : ℕ) (hm : 2 ≤ m) (p : Source) : Circle :=
  (SourceNativeTubeTransition.transition m hm p).1

/-- Original Circle division by the actual original axis clock. -/
def clockDifference (m : ℕ) (hm : 2 ≤ m) (p : Source) : Circle :=
  clockSigma m hm p / TwoBoxSourceClock.sourceDiffeomorph m p.1

def clockComplex (m : ℕ) (hm : 2 ≤ m) (p : Source) : ℂ :=
  (clockDifference m hm p : ℂ)

def clockArcRegion (m : ℕ) (hm : 2 ≤ m) : Set Source :=
  SourceNativeTubeTransition.transitionRegion m hm ∩
    (clockComplex m hm) ⁻¹' {q : ℂ | 0 < q.re}

theorem clockSigma_axis (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    clockSigma m hm (s, 0) = TwoBoxSourceClock.sourceDiffeomorph m s := by
  exact congrArg Prod.fst (SourceNativeTubeTransition.transition_axis m hm s)

theorem clockDifference_axis (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    clockDifference m hm (s, 0) = 1 := by
  simp only [clockDifference, clockSigma_axis, div_self']

theorem clockComplex_axis (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    clockComplex m hm (s, 0) = 1 := by
  rw [clockComplex, clockDifference_axis, Circle.coe_one]

/-- Actual original unit-complex quotient readback, before taking the atan. -/
theorem clockComplex_eq_div (m : ℕ) (hm : 2 ≤ m) (p : Source) :
    clockComplex m hm p = (clockSigma m hm p : ℂ) /
      (TwoBoxSourceClock.sourceDiffeomorph m p.1 : ℂ) := rfl

theorem clockComplex_norm (m : ℕ) (hm : 2 ≤ m) (p : Source) :
    ‖clockComplex m hm p‖ = 1 := Circle.norm_coe _

theorem clockSigma_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel (𝓡 1) ∞ (clockSigma m hm)
      (SourceNativeTubeTransition.transitionRegion m hm) := by
  intro p hp
  have ht := (SourceNativeTubeTransition.transition_contMDiffOn m hm).contMDiffAt
    ((SourceNativeTubeTransition.transitionRegion_isOpen m hm).mem_nhds hp)
  exact (contMDiffAt_fst.comp p ht).contMDiffWithinAt

theorem clockDifference_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel (𝓡 1) ∞ (clockDifference m hm)
      (SourceNativeTubeTransition.transitionRegion m hm) := by
  have hf : ContMDiff sourceModel (𝓡 1) ∞
      (fun p : Source => TwoBoxSourceClock.sourceDiffeomorph m p.1) :=
    (TwoBoxSourceClock.sourceDiffeomorph m).contMDiff.comp contMDiff_fst
  intro p hp
  exact (clockSigma_contMDiffOn m hm p hp).div (hf p).contMDiffWithinAt

private theorem circleCoe_contMDiff :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun q : Circle => (q : ℂ)) := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  change ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ)
  exact contMDiff_coe_sphere

theorem clockComplex_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel 𝓘(ℝ, ℂ) ∞ (clockComplex m hm)
      (SourceNativeTubeTransition.transitionRegion m hm) := by
  intro p hp
  have hq := (clockDifference_contMDiffOn m hm).contMDiffAt
    ((SourceNativeTubeTransition.transitionRegion_isOpen m hm).mem_nhds hp)
  exact (circleCoe_contMDiff.contMDiffAt.comp p hq).contMDiffWithinAt

theorem clockArcRegion_isOpen (m : ℕ) (hm : 2 ≤ m) : IsOpen (clockArcRegion m hm) := by
  have ho : IsOpen {q : ℂ | 0 < q.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (clockComplex_contMDiffOn m hm).continuousOn.isOpen_inter_preimage
    (SourceNativeTubeTransition.transitionRegion_isOpen m hm) ho

theorem clockArcRegion_axis (m : ℕ) (hm : 2 ≤ m) (s : Circle) :
    (s, (0 : E2)) ∈ clockArcRegion m hm := by
  obtain ⟨r, hr, _, hregion⟩ := SourceNativeTubeTransition.exists_uniform_transition_radius m hm
  change (s, (0 : E2)) ∈ SourceNativeTubeTransition.transitionRegion m hm ∧
    0 < (clockComplex m hm (s, 0)).re
  constructor
  · exact hregion (s, 0) (by simpa only [norm_zero] using hr.le)
  · rw [clockComplex_axis]
    norm_num

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeClockLog.LAST.txt" "CLOCK_LOG_ACTUAL_CLOCK_SMOOTH_NOT_PASS")
  Lean.logInfo "CLOCK_LOG_ACTUAL_CLOCK_SMOOTH_NOT_PASS"

/-- Actual compact-circle uniform radius, with no extra small-arc supplier hypothesis. -/
theorem exists_uniform_clock_arc (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius (sourceRepresentative m) ∧
      ∀ p : Source, ‖p.2‖ < r → p ∈ clockArcRegion m hm := by
  have haxis : (univ : Set Circle) ×ˢ ({0} : Set E2) ⊆ clockArcRegion m hm := by
    rintro ⟨s, z⟩ ⟨_, hz⟩
    have hz0 : z = 0 := Set.mem_singleton_iff.mp hz
    simpa only [hz0] using clockArcRegion_axis m hm s
  obtain ⟨U, V, _, hV, hUall, hVzero, hUV⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set Circle))
      (isCompact_singleton : IsCompact ({0} : Set E2)) (clockArcRegion_isOpen m hm) haxis
  have hzero : (0 : E2) ∈ V := hVzero (Set.mem_singleton 0)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzero)
  refine ⟨min δ (tubeRadius (sourceRepresentative m)),
    lt_min hδ (tubeRadius_pos _), min_le_right _ _, ?_⟩
  intro p hp
  apply hUV
  refine ⟨hUall (Set.mem_univ p.1), hδV ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hp.trans_le (min_le_left _ _)

/-- Radius is selected from the proved actual existence statement. -/
def clockRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  Classical.choose (exists_uniform_clock_arc m hm)

def clockSourceOpen (m : ℕ) (hm : 2 ≤ m) : TopologicalSpace.Opens Source :=
  ⟨{p : Source | ‖p.2‖ < clockRadius m hm},
    isOpen_lt continuous_snd.norm continuous_const⟩

/-- The real log is the principal atan of the actual original Circle difference. -/
def clockLog (m : ℕ) (hm : 2 ≤ m) (p : Source) : ℝ :=
  Real.arctan ((clockComplex m hm p).im / (clockComplex m hm p).re)

theorem clockRadius_pos (m : ℕ) (hm : 2 ≤ m) : 0 < clockRadius m hm :=
  (Classical.choose_spec (exists_uniform_clock_arc m hm)).1

theorem clockRadius_le (m : ℕ) (hm : 2 ≤ m) :
    clockRadius m hm ≤ tubeRadius (sourceRepresentative m) :=
  (Classical.choose_spec (exists_uniform_clock_arc m hm)).2.1

theorem clockSource_subset_arcRegion (m : ℕ) (hm : 2 ≤ m) :
    (clockSourceOpen m hm : Set Source) ⊆ clockArcRegion m hm := by
  intro p hp
  exact (Classical.choose_spec (exists_uniform_clock_arc m hm)).2.2 p hp

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeClockLog.LAST.txt" "CLOCK_LOG_ACTUAL_UNIFORM_ARC_NOT_PASS")
  Lean.logInfo "CLOCK_LOG_ACTUAL_UNIFORM_ARC_NOT_PASS"

theorem clockLog_axis (m : ℕ) (hm : 2 ≤ m) (s : Circle) : clockLog m hm (s, 0) = 0 := by
  simp only [clockLog, clockComplex_axis, Complex.one_im, Complex.one_re,
    zero_div, Real.arctan_zero]

theorem clockLog_contMDiffOn (m : ℕ) (hm : 2 ≤ m) :
    ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ (clockLog m hm) (clockSourceOpen m hm) := by
  intro p hp
  have ha := clockSource_subset_arcRegion m hm hp
  have hQ := (clockComplex_contMDiffOn m hm).contMDiffAt
    ((SourceNativeTubeTransition.transitionRegion_isOpen m hm).mem_nhds ha.1)
  have hx := Complex.reCLM.contMDiff.contMDiffAt.comp p hQ
  have hy := Complex.imCLM.contMDiff.contMDiffAt.comp p hQ
  have hi : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹) (clockComplex m hm p).re :=
    contDiffAt_id.inv (ne_of_gt ha.2)
  have ht := hy.mul (hi.contMDiffAt.comp p hx)
  have harctan : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.arctan :=
    (Real.contDiff_arctan : ContDiff ℝ ∞ Real.arctan).contMDiff
  have hu := harctan.contMDiffAt.comp p ht
  have heq : clockLog m hm = (fun q : Source => Real.arctan
      (Complex.imCLM (clockComplex m hm q) * (Complex.reCLM (clockComplex m hm q))⁻¹)) := by
    funext q
    exact congrArg Real.arctan (div_eq_mul_inv (clockComplex m hm q).im (clockComplex m hm q).re)
  rw [heq]
  exact hu.contMDiffWithinAt

/-- A finite unit-circle value lemma. No argument function is selected as clockLog. -/
private theorem circle_exp_arctan (q : Circle) (hq : 0 < (q : ℂ).re) :
    Circle.exp (Real.arctan ((q : ℂ).im / (q : ℂ).re)) = q := by
  have hn := Circle.normSq_coe q
  rw [Complex.normSq_apply] at hn
  have hy : (q : ℂ).im ∈ Ioo (-(1 : ℝ)) 1 := by
    constructor <;> nlinarith [sq_pos_of_pos hq]
  have hsquare : 1 - (q : ℂ).im ^ 2 = (q : ℂ).re ^ 2 := by nlinarith
  have hroot : Real.sqrt (1 - (q : ℂ).im ^ 2) = (q : ℂ).re := by
    rw [hsquare, Real.sqrt_sq_eq_abs, abs_of_pos hq]
  have harg : Complex.arg (q : ℂ) = Real.arctan ((q : ℂ).im / (q : ℂ).re) := by
    rw [Complex.arg, if_pos hq.le, Circle.norm_coe, div_one]
    rw [Real.arcsin_eq_arctan hy, hroot]
  simpa only [harg] using Circle.exp_arg q

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeClockLog.LAST.txt" "CLOCK_LOG_AXIS_SMOOTH_REAL_LOG_NOT_PASS")
  Lean.logInfo "CLOCK_LOG_AXIS_SMOOTH_REAL_LOG_NOT_PASS"

/-- Exact reconstruction in the ORIGINAL Circle group, on the actual full source tube. -/
theorem clockLog_reconstruct (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (clockSourceOpen m hm : Set Source)) :
    clockSigma m hm p = TwoBoxSourceClock.sourceDiffeomorph m p.1 * Circle.exp (clockLog m hm p) := by
  have he : Circle.exp (clockLog m hm p) = clockDifference m hm p :=
    circle_exp_arctan (clockDifference m hm p) (clockSource_subset_arcRegion m hm hp).2
  rw [he]
  change clockSigma m hm p = TwoBoxSourceClock.sourceDiffeomorph m p.1 *
    (clockSigma m hm p / TwoBoxSourceClock.sourceDiffeomorph m p.1)
  rw [mul_comm, div_mul_cancel]

theorem clockLog_reconstruct_complex (m : ℕ) (hm : 2 ≤ m) (p : Source)
    (hp : p ∈ (clockSourceOpen m hm : Set Source)) :
    (clockSigma m hm p : ℂ) = (TwoBoxSourceClock.sourceDiffeomorph m p.1 : ℂ) *
      Complex.exp ((clockLog m hm p : ℂ) * Complex.I) := by
  simpa only [Circle.coe_mul, Circle.coe_exp] using
    congrArg (fun q : Circle => (q : ℂ)) (clockLog_reconstruct m hm p hp)

/-- The actual existence conclusion, with both witnesses supplied by the definitions above. -/
theorem actual_uniform_clock_log (m : ℕ) (hm : 2 ≤ m) :
    ∃ (r : ℝ) (v : Source → ℝ), 0 < r ∧ r ≤ tubeRadius (sourceRepresentative m) ∧
      ContMDiffOn sourceModel 𝓘(ℝ, ℝ) ∞ v {p : Source | ‖p.2‖ < r} ∧
      (∀ s : Circle, v (s, 0) = 0) ∧
      (∀ p : Source, ‖p.2‖ < r → clockSigma m hm p =
        TwoBoxSourceClock.sourceDiffeomorph m p.1 * Circle.exp (v p)) := by
  exact ⟨clockRadius m hm, clockLog m hm, clockRadius_pos m hm, clockRadius_le m hm,
    clockLog_contMDiffOn m hm, clockLog_axis m hm, fun p hp => clockLog_reconstruct m hm p hp⟩

/- Actual Data compile-time ascriptions are appended below before the final marker. -/
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSigma : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  Circle)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockDifference : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  Circle)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockComplex : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  ℂ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockArcRegion : ∀ (m : ℕ) (hm : 2 ≤ m),
  Set Source)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockRadius : ∀ (m : ℕ) (hm : 2 ≤ m),
  ℝ)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockSourceOpen : ∀ (m : ℕ) (hm : 2 ≤ m),
  TopologicalSpace.Opens Source)
#check (@KnotHolonomy.ProofExecution20261021.SourceNativeClockLog.clockLog : ∀ (m : ℕ) (hm : 2 ≤ m) (p : Source),
  ℝ)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceNativeClockLog.LAST.txt" "CLOCK_LOG_ACTUAL_FULL_AXIS_LOG_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "CLOCK_LOG_ACTUAL_FULL_AXIS_LOG_SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261021.SourceNativeClockLog
