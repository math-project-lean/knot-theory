import Mathlib.Geometry.Manifold.PartitionOfUnity
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasItsEquivariantNativeTubeCharts

noncomputable section
open Set Filter Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise _root_.Topology BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsLocallySmoothTimeCoefficient

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B861:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_aed4ea4b23f6_B861_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B861" then
    IO.FS.withFile "B861_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := S4StereographicMetric.E4
private abbrev K := Matrix (Fin 2) (Fin 2) ℂ
private abbrev OneForm := Fin 4 → E4 → K

private def normal (x : E4) : ℂ := (x 2 : ℂ) + (x 3 : ℂ) * Complex.I

private def scale (s : ℝ) (x : E4) : E4 := !₂[x 0, x 1, s * x 2, s * x 3]

private def radial (x : E4) : E4 := !₂[0, 0, x 2, x 3]

private def coefficient (A : OneForm) (p : ℝ × E4) : K :=
  -(∑ i : Fin 4, radial p.2 i • A i (scale p.1 p.2))

private def radius (p : ℝ × E4) : ℝ := ‖normal (scale p.1 p.2)‖

private theorem coord_smooth (i : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => x i) :=
  contDiff_piLp_apply 2

private theorem normal_continuous : Continuous normal :=
  (Complex.continuous_ofReal.comp (coord_smooth 2).continuous).add
    ((Complex.continuous_ofReal.comp (coord_smooth 3).continuous).mul continuous_const)

private theorem scale_smooth : ContDiff ℝ ∞ (fun p : ℝ × E4 => scale p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have h (j : Fin 4) : ContDiff ℝ ∞ (fun p : ℝ × E4 => p.2 j) :=
    (coord_smooth j).comp contDiff_snd
  fin_cases i
  · exact h 0
  · exact h 1
  · exact contDiff_fst.mul (h 2)
  · exact contDiff_fst.mul (h 3)

private theorem radial_coord_smooth (i : Fin 4) :
    ContDiff ℝ ∞ (fun p : ℝ × E4 => radial p.2 i) := by
  have h (j : Fin 4) : ContDiff ℝ ∞ (fun p : ℝ × E4 => p.2 j) :=
    (coord_smooth j).comp contDiff_snd
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact h 2
  · exact h 3

private theorem radius_continuous : Continuous radius :=
  (normal_continuous.comp scale_smooth.continuous).norm

private theorem normal_scale (s : ℝ) (x : E4) :
    normal (scale s x) = (s : ℂ) * normal x := by
  change ((s * x 2 : ℝ) : ℂ) + ((s * x 3 : ℝ) : ℂ) * Complex.I =
    (s : ℂ) * ((x 2 : ℂ) + (x 3 : ℂ) * Complex.I)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_add, mul_assoc]

private theorem radius_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : E4) :
    radius (s, x) ≤ ‖normal x‖ := by
  change ‖normal (scale s x)‖ ≤ ‖normal x‖
  rw [normal_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

private theorem coefficient_smooth (ε : ℝ) (A : OneForm)
    (hA : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) {x | ‖normal x‖ < ε}) :
    ContDiffOn ℝ ∞ (coefficient A) {p | radius p < ε} := by
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  exact (radial_coord_smooth i).contDiffOn.smul
    ((hA i).comp scale_smooth.contDiffOn (fun _ hp => hp))

private theorem coefficient_skew_trace (ε : ℝ) (A : OneForm)
    (hA : ∀ x : E4, ‖normal x‖ < ε → ∀ i : Fin 4,
      (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0)
    (p : ℝ × E4) (hp : radius p < ε) :
    (coefficient A p).conjTranspose = -(coefficient A p) ∧
      Matrix.trace (coefficient A p) = 0 := by
  have hAt (i : Fin 4) := hA (scale p.1 p.2) hp i
  constructor
  · simp only [coefficient, Matrix.conjTranspose_neg, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, star_trivial, (hAt _).1, smul_neg, Finset.sum_neg_distrib]
  · simp only [coefficient, Matrix.trace_neg, Matrix.trace_sum, Matrix.trace_smul,
      (hAt _).2, smul_zero, Finset.sum_const_zero, neg_zero]

run_cmd recordBoundary "SAME_PHYSICAL_SCALE_AND_SMOOTH_SKEW_COEFFICIENT"

private theorem time_strip_cutoff (ε : ℝ) (A : OneForm)
    (hA : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) {x | ‖normal x‖ < ε})
    (x : E4) (hx : ‖normal x‖ < ε) :
    ∃ (U : Set E4) (A₀ : ℝ × E4 → K),
      IsOpen U ∧ x ∈ U ∧ U ⊆ {x | ‖normal x‖ < ε} ∧ ContDiff ℝ ∞ A₀ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, A₀ (t, y) = coefficient A (t, y) := by
  obtain ⟨a, hxa, haε⟩ := exists_between hx
  obtain ⟨b, hab, hbε⟩ := exists_between haε
  let U : Set E4 := (fun y => ‖normal y‖) ⁻¹' Iio a
  let Z : Set (ℝ × E4) := radius ⁻¹' Iic a
  let W : Set (ℝ × E4) := radius ⁻¹' Iio b
  let Ω : Set (ℝ × E4) := radius ⁻¹' Iio ε
  have hZ : IsClosed Z := isClosed_Iic.preimage radius_continuous
  have hW : IsOpen W := isOpen_Iio.preimage radius_continuous
  have hΩ : IsOpen Ω := isOpen_Iio.preimage radius_continuous
  have hZW : Z ⊆ W := fun _ hp => lt_of_le_of_lt hp hab
  have hWclosed : closure W ⊆ Ω := by
    have hSub : W ⊆ radius ⁻¹' Iic b := by
      intro q hq
      show radius q ≤ b
      exact le_of_lt (show radius q < b from hq)
    have h : closure W ⊆ radius ⁻¹' Iic b :=
      closure_minimal hSub (isClosed_Iic.preimage radius_continuous)
    exact fun _ hp => lt_of_le_of_lt (h hp) hbε
  obtain ⟨χ, hχ, _, hSupport, hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW hZ hZW
  let A₀ : ℝ × E4 → K := fun p => χ p • coefficient A p
  have hAg : ContDiff ℝ ∞ A₀ := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ Ω
    · have hOn : ContDiffOn ℝ ∞ A₀ Ω := hχ.contDiffOn.smul (coefficient_smooth ε A hA)
      exact hOn.contDiffAt (hΩ.mem_nhds hp)
    · have hOut : p ∈ (closure W)ᶜ := fun h => hp (hWclosed h)
      apply ContDiffAt.congr_of_eventuallyEq
        (contDiff_const.contDiffAt : ContDiffAt ℝ ∞ (fun _ : ℝ × E4 => (0 : K)) p)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hOut] with q hq
      have hZero : χ q = 0 := by
        by_contra hn
        have hqSupport : q ∈ Function.support χ := hn
        rw [hSupport] at hqSupport
        exact hq (subset_closure hqSupport)
      change χ q • coefficient A q = 0
      rw [hZero, zero_smul]
  refine ⟨U, A₀, isOpen_Iio.preimage normal_continuous.norm, hxa,
    (fun _ hy => lt_trans hy haε), hAg, ?_⟩
  intro t ht y hy
  have hty : (t, y) ∈ Z := le_trans (radius_bound ht y) (le_of_lt hy)
  change χ (t, y) • coefficient A (t, y) = coefficient A (t, y)
  rw [(hOne _).mp hty, one_smul]

run_cmd recordBoundary "GLOBAL_SMOOTH_CUTOFF_IS_EXACT_ON_THE_CLOSED_TIME_STRIP"

private theorem coefficient_properties (ε : ℝ) (A : OneForm)
    (hA : ∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) {x | ‖normal x‖ < ε})
    (hLie : ∀ x : E4, ‖normal x‖ < ε → ∀ i : Fin 4,
      (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0) :
    (∀ x : E4, ‖normal x‖ < ε →
      ContinuousOn (fun t => coefficient A (t, x)) (Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, radius (t, x) < ε ∧
        (coefficient A (t, x)).conjTranspose = -(coefficient A (t, x)) ∧
        Matrix.trace (coefficient A (t, x)) = 0) ∧
    ∀ x : E4, ‖normal x‖ < ε → ∃ (U : Set E4) (A₀ : ℝ × E4 → K),
      IsOpen U ∧ x ∈ U ∧ U ⊆ {x | ‖normal x‖ < ε} ∧ ContDiff ℝ ∞ A₀ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, A₀ (t, y) = coefficient A (t, y) := by
  constructor
  · intro x hx
    have hRad (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : radius (t, x) < ε :=
      lt_of_le_of_lt (radius_bound ht x) hx
    constructor
    · have hCurve : Continuous (fun t : ℝ => (t, x)) := continuous_id.prodMk continuous_const
      exact (coefficient_smooth ε A hA).continuousOn.comp hCurve.continuousOn hRad
    · intro t ht
      exact ⟨hRad t ht, coefficient_skew_trace ε A hLie (t, x) (hRad t ht)⟩
  · intro x hx
    exact time_strip_cutoff ε A hA x hx

run_cmd recordBoundary "CANONICAL_COEFFICIENT_AND_TIME_STRIP_ASSEMBLED"


theorem the_original_normal_connection_has_its_locally_smooth_time_coefficient :
let E4 := S4StereographicMetric.E4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let OneForm := Fin 4 → E4 → K;
let z4 := fun x : E4 => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I;
let scale := fun (s : ℝ) (x : E4) => (!₂[x 0,x 1,s * x 2,s * x 3] : E4);
let radial := fun (x : E4) => (!₂[0,0,x 2,x 3] : E4);
let read := fun (A : OneForm) (x v : E4) => ∑ i : Fin 4, v i • A i x;
let time := Set.Icc (0 : ℝ) 1;
∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
  let D : Set E4 := {x | ‖z4 x‖ < ε};
  ∀ A : OneForm,
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) D) →
    (∀ (x : E4), x ∈ D → ∀ i : Fin 4,
      (A i x).conjTranspose = -(A i x) ∧ Matrix.trace (A i x) = 0) →
    let C := fun (s : ℝ) (x : E4) => -(read A (scale s x) (radial x));
    (∀ x ∈ D, ContinuousOn (fun t => C t x) time ∧
      ∀ t ∈ time, scale t x ∈ D ∧
        (C t x).conjTranspose = -(C t x) ∧ Matrix.trace (C t x) = 0) ∧
    ∀ x ∈ D, ∃ (U : Set E4) (A₀ : ℝ × E4 → K),
      IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ ContDiff ℝ ∞ A₀ ∧
        ∀ t ∈ time, ∀ y ∈ U, A₀ (t, y) = C t y := by
  intro E4₀ K₀ OneForm₀ z4 scale₀ radial₀ read time ε _hε _hεlt D A hA hLie C
  dsimp only [E4₀, K₀, OneForm₀, z4, scale₀, radial₀, read, time, D, C] at hA hLie ⊢
  exact coefficient_properties ε A hA hLie

run_cmd recordBoundary "ORIGINAL_TRANSPORT_COEFFICIENT_ASSEMBLED"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNormalConnectionHasItsLocallySmoothTimeCoefficient
