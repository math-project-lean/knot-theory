import KnotHolonomy.ProofExecution20261113.S4FixedSurfaceNormalHeatLocalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section
open Set Function KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase


private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B727:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_59ba4d42a2a6_B727_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B727" then
    IO.FS.withFile "B727_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Ambient5 := RoundS4CyclicGeometry.E5
private abbrev UnitSphere := RoundS4CyclicGeometry.S4
private abbrev FixedAxis := ↥RoundS4CyclicGeometry.axis

private def radius (z : ℝ × ℝ) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

private def normal (z : ℝ × ℝ) : Ambient5 :=
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : Ambient5) + z.2 • EuclideanSpace.single 4 (1 : ℝ)

private def readNormal (p : Ambient5) : ℝ × ℝ := (p 3, p 4)

private def basePart (p : Ambient5) : Ambient5 := p - normal (readNormal p)

private theorem radius_nonneg (z : ℝ × ℝ) : 0 ≤ radius z := Real.sqrt_nonneg _

private theorem radius_sq (z : ℝ × ℝ) : radius z ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_smul (a : ℝ) (z : ℝ × ℝ) : radius (a • z) = |a| * radius z := by
  apply (sq_eq_sq₀ (radius_nonneg _) (mul_nonneg (abs_nonneg _) (radius_nonneg _))).mp
  rw [radius_sq, mul_pow, sq_abs, radius_sq]
  change (a * z.1) ^ 2 + (a * z.2) ^ 2 = _
  ring

private theorem normal_zero : normal (0 : ℝ × ℝ) = 0 := by simp [normal]

private theorem normal_smul (a : ℝ) (z : ℝ × ℝ) : normal (a • z) = a • normal z := by
  change (a * z.1) • (EuclideanSpace.single 3 (1 : ℝ) : Ambient5) +
    (a * z.2) • EuclideanSpace.single 4 (1 : ℝ) = _
  simp only [normal, smul_add, smul_smul]

private theorem read_normal (z : ℝ × ℝ) : readNormal (normal z) = z := by
  apply Prod.ext <;> norm_num [readNormal, normal, PiLp.single_apply]

private theorem read_add (p q : Ambient5) : readNormal (p + q) = readNormal p + readNormal q := rfl

private theorem read_smul (a : ℝ) (p : Ambient5) : readNormal (a • p) = a • readNormal p := rfl

private theorem read_axis (p : FixedAxis) : readNormal ((p : UnitSphere) : Ambient5) = 0 :=
  Prod.ext p.property.1 p.property.2

private theorem read_base (p : Ambient5) : readNormal (basePart p) = 0 := by
  change readNormal p - readNormal (normal (readNormal p)) = 0
  rw [read_normal, sub_self]

private theorem norm_split (p : Ambient5) : ‖basePart p‖ ^ 2 + radius (readNormal p) ^ 2 = ‖p‖ ^ 2 := by
  rw [radius_sq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [basePart, readNormal, normal, PiLp.single_apply]
  ring

private theorem continuous_radius : Continuous radius :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

private theorem continuous_read : Continuous readNormal := by
  exact (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) 3).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) 4)

private theorem continuous_normal : Continuous normal := by
  unfold normal
  fun_prop

private theorem continuous_base : Continuous basePart :=
  continuous_id.sub (continuous_normal.comp continuous_read)

private theorem sphere_unit (p : UnitSphere) : ‖(p : Ambient5)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.property

private theorem rN_bound (p : UnitSphere) : radius (readNormal p) ≤ 1 := by
  have h := norm_split (p : Ambient5)
  rw [sphere_unit p, one_pow] at h
  nlinarith [sq_nonneg ‖basePart (p : Ambient5)‖, radius_nonneg (readNormal p)]

private theorem sinc_mul_radius (r : ℝ) : Real.sinc r * r = Real.sin r := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [Real.sinc_of_ne_zero hr, div_mul_cancel₀ _ hr]

private theorem sinc_pos_on_normal_radius {r : ℝ} (hr : 0 ≤ r) (hπ : r < Real.pi / 2) :
    0 < Real.sinc r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · rw [Real.sinc_of_ne_zero hr0]
    have hn : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hn (by linarith [Real.pi_pos])) hn

private def tubeVector (q : FixedAxis × (ℝ × ℝ)) : Ambient5 :=
  Real.cos (radius q.2) • ((q.1 : UnitSphere) : Ambient5) + Real.sinc (radius q.2) • normal q.2

private theorem read_tubeVector (q : FixedAxis × (ℝ × ℝ)) :
    readNormal (tubeVector q) = Real.sinc (radius q.2) • q.2 := by
  rw [tubeVector, read_add, read_smul, read_smul, read_axis, read_normal, smul_zero, zero_add]

private theorem base_tubeVector (q : FixedAxis × (ℝ × ℝ)) :
    basePart (tubeVector q) = Real.cos (radius q.2) • ((q.1 : UnitSphere) : Ambient5) := by
  unfold basePart
  rw [read_tubeVector, normal_smul]
  unfold tubeVector
  exact add_sub_cancel_right _ _

private theorem tubeVector_unit (q : FixedAxis × (ℝ × ℝ)) : ‖tubeVector q‖ = 1 := by
  have h := norm_split (tubeVector q)
  rw [read_tubeVector, base_tubeVector, norm_smul, sphere_unit, mul_one, Real.norm_eq_abs,
    sq_abs, radius_smul, mul_pow, sq_abs, ← mul_pow, sinc_mul_radius] at h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← h, one_pow]
  linarith [Real.sin_sq_add_cos_sq (radius q.2)]

private def tubeMap (q : FixedAxis × (ℝ × ℝ)) : UnitSphere :=
  ⟨tubeVector q, mem_sphere_zero_iff_norm.mpr (tubeVector_unit q)⟩

private theorem continuous_tubeMap : Continuous tubeMap := by
  have hR : Continuous (fun q : FixedAxis × (ℝ × ℝ) => radius q.2) :=
    continuous_radius.comp continuous_snd
  have hY : Continuous (fun q : FixedAxis × (ℝ × ℝ) => ((q.1 : UnitSphere) : Ambient5)) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hZ : Continuous (fun q : FixedAxis × (ℝ × ℝ) => normal q.2) :=
    continuous_normal.comp continuous_snd
  exact (((Real.continuous_cos.comp hR).smul hY).add
    ((Real.continuous_sinc.comp hR).smul hZ)).subtype_mk _

private theorem read_tube_radius (q : FixedAxis × (ℝ × ℝ)) {ε : ℝ}
    (hq : radius q.2 < ε) (hε : ε < Real.pi / 2) :
    radius (readNormal (tubeMap q)) = Real.sin (radius q.2) := by
  change radius (readNormal (tubeVector q)) = _
  rw [read_tubeVector, radius_smul,
    abs_of_pos (sinc_pos_on_normal_radius (radius_nonneg _) (hq.trans hε)), sinc_mul_radius]

private theorem polar_coordinates (z : ℝ × ℝ) :
    ∃ φ : ℝ, z = (radius z * Real.cos φ, radius z * Real.sin φ) := by
  let w : ℂ := ⟨z.1, z.2⟩
  have h : ‖w‖ = radius z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (radius_nonneg _)).mp
    rw [Complex.sq_norm, radius_sq]
    change z.1 * z.1 + z.2 * z.2 = _
    ring
  refine ⟨Complex.arg w, Prod.ext ?_ ?_⟩
  · exact (Complex.norm_mul_cos_arg w).symm.trans (congrArg (· * Real.cos (Complex.arg w)) h)
  · exact (Complex.norm_mul_sin_arg w).symm.trans (congrArg (· * Real.sin (Complex.arg w)) h)

private theorem angle_of_unit_chord {p q : Ambient5} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    InnerProductGeometry.angle p q = 2 * Real.arcsin (‖p - q‖ / 2) := by
  let α := InnerProductGeometry.angle p q
  have ha0 : 0 ≤ α := InnerProductGeometry.angle_nonneg _ _
  have haπ : α ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hcos : Real.cos α = inner ℝ p q :=
    (InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hp hq).symm
  have hn := norm_sub_sq_real p q
  rw [hp, hq, one_pow] at hn
  have hs := Real.sin_sq_eq_half_sub (α / 2)
  rw [show 2 * (α / 2) = α by ring, hcos] at hs
  have hs0 : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hchord : ‖p - q‖ / 2 = Real.sin (α / 2) := by
    apply (sq_eq_sq₀ (by positivity) hs0).mp
    rw [div_pow]
    linarith
  rw [hchord, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
  ring

private theorem actual_phase
    (R : ℝ → UnitSphere → UnitSphere)
    (hChord : ∀ (θ : ℝ) (p : UnitSphere), ‖(p : Ambient5) - (R (-θ) p : Ambient5)‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 * ((p.1 3)^2 + (p.1 4)^2))
    (θ : ℝ) (p : UnitSphere) :
    InnerProductGeometry.angle (p : Ambient5) (R (-θ) p : Ambient5) =
      2 * Real.arcsin (|Real.sin (θ / 2)| * radius (readNormal p)) ∧
    InnerProductGeometry.angle (p : Ambient5) (R (-θ) p : Ambient5) =
      2 * Real.arcsin (‖(p : Ambient5) - (R (-θ) p : Ambient5)‖ / 2) := by
  have ha := angle_of_unit_chord (sphere_unit p) (sphere_unit (R (-θ) p))
  have hread : ‖(p : Ambient5) - (R (-θ) p : Ambient5)‖ / 2 =
      |Real.sin (θ / 2)| * radius (readNormal p) := by
    apply (sq_eq_sq₀ (by positivity) (mul_nonneg (abs_nonneg _) (radius_nonneg _))).mp
    rw [div_pow, hChord, mul_pow, sq_abs, radius_sq]
    change (4 * Real.sin (θ / 2)^2 * ((p.1 3)^2 + (p.1 4)^2)) / 2^2 =
      Real.sin (θ / 2)^2 * ((p.1 3)^2 + (p.1 4)^2)
    ring
  exact ⟨ha.trans (congrArg (fun x => 2 * Real.arcsin x) hread), ha⟩

run_cmd recordBoundary "SAME_COORDINATE_SPLIT_SINC_AND_AGY04_CHORD_PHASE"

private def normalDisk (ε : ℝ) : Set (FixedAxis × (ℝ × ℝ)) := {q | radius q.2 < ε}

private def sphereTube (ε : ℝ) : Set UnitSphere := {p | radius (readNormal p) < Real.sin ε}

private def inverseRadius (p : UnitSphere) : ℝ := Real.arcsin (radius (readNormal p))

private theorem open_normalDisk (ε : ℝ) : IsOpen (normalDisk ε) :=
  isOpen_lt (continuous_radius.comp continuous_snd) continuous_const

private theorem open_sphereTube (ε : ℝ) : IsOpen (sphereTube ε) :=
  isOpen_lt (continuous_radius.comp (continuous_read.comp continuous_subtype_val)) continuous_const

private theorem tubeMap_mem {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    {q : FixedAxis × (ℝ × ℝ)} (hq : q ∈ normalDisk ε) : tubeMap q ∈ sphereTube ε := by
  change radius (readNormal (tubeMap q)) < Real.sin ε
  rw [read_tube_radius q hq hπ]
  exact Real.strictMonoOn_sin
    ⟨by linarith [radius_nonneg q.2, Real.pi_pos], hq.le.trans hπ.le⟩
    ⟨by linarith [Real.pi_pos], hπ.le⟩ hq

private theorem inverseRadius_tube {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    (p : ↥(sphereTube ε)) : 0 ≤ inverseRadius p ∧ inverseRadius p < ε ∧
      Real.sin (inverseRadius p) = radius (readNormal (p : UnitSphere)) := by
  have hR0 := radius_nonneg (readNormal (p : UnitSphere))
  have hR1 := rN_bound (p : UnitSphere)
  have hE : Real.arcsin (Real.sin ε) = ε :=
    Real.arcsin_sin (by linarith [Real.pi_pos]) hπ.le
  refine ⟨Real.arcsin_nonneg.mpr hR0, ?_, Real.sin_arcsin (by linarith) hR1⟩
  change Real.arcsin (radius (readNormal (p : UnitSphere))) < ε
  exact (Real.strictMonoOn_arcsin ⟨by linarith, hR1⟩
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩ p.property).trans_le hE.le

private theorem inverse_cos_pos {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    (p : ↥(sphereTube ε)) : 0 < Real.cos (inverseRadius p) := by
  obtain ⟨h0, hlt, _⟩ := inverseRadius_tube hε hπ p
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt.trans hπ⟩

private theorem inverse_sinc_pos {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    (p : ↥(sphereTube ε)) : 0 < Real.sinc (inverseRadius p) :=
  sinc_pos_on_normal_radius (inverseRadius_tube hε hπ p).1 ((inverseRadius_tube hε hπ p).2.1.trans hπ)

private theorem norm_base_on_tube {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    (p : ↥(sphereTube ε)) :
    ‖basePart ((p : UnitSphere) : Ambient5)‖ = Real.cos (inverseRadius p) := by
  have h := norm_split ((p : UnitSphere) : Ambient5)
  rw [sphere_unit (p : UnitSphere), one_pow, ← (inverseRadius_tube hε hπ p).2.2] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (inverse_cos_pos hε hπ p).le).mp
  linarith [Real.sin_sq_add_cos_sq (inverseRadius p)]

private def inverseVector {ε : ℝ} (p : ↥(sphereTube ε)) : Ambient5 :=
  (Real.cos (inverseRadius p))⁻¹ • basePart ((p : UnitSphere) : Ambient5)

private def inverseAxis {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2) (p : ↥(sphereTube ε)) :
    FixedAxis := by
  have hCos := inverse_cos_pos hε hπ p
  have hUnit : ‖inverseVector p‖ = 1 := by
    unfold inverseVector
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCos), norm_base_on_tube hε hπ p,
      inv_mul_cancel₀ hCos.ne']
  refine ⟨⟨inverseVector p, mem_sphere_zero_iff_norm.mpr hUnit⟩, ?_⟩
  have hZ : readNormal (inverseVector p) = 0 := by
    simp only [inverseVector, read_smul, read_base, smul_zero]
  exact ⟨congrArg Prod.fst hZ, congrArg Prod.snd hZ⟩

private def inverseNormal {ε : ℝ} (p : ↥(sphereTube ε)) : ℝ × ℝ :=
  (Real.sinc (inverseRadius p))⁻¹ • readNormal (p : UnitSphere)

private theorem inverseNormal_radius {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    (p : ↥(sphereTube ε)) : radius (inverseNormal p) = inverseRadius p := by
  have hS := inverse_sinc_pos hε hπ p
  unfold inverseNormal
  rw [radius_smul, abs_of_pos (inv_pos.mpr hS), ← (inverseRadius_tube hε hπ p).2.2,
    ← sinc_mul_radius, ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul]

private theorem continuous_inverseRadius {ε : ℝ} :
    Continuous (fun p : ↥(sphereTube ε) => inverseRadius p) :=
  Real.continuous_arcsin.comp (continuous_radius.comp
    (continuous_read.comp (continuous_subtype_val.comp continuous_subtype_val)))

private theorem continuous_inverseAxis {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2) :
    Continuous (inverseAxis hε hπ) := by
  have hBase : Continuous (fun p : ↥(sphereTube ε) => basePart ((p : UnitSphere) : Ambient5)) :=
    continuous_base.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hInv : Continuous (fun p : ↥(sphereTube ε) => (Real.cos (inverseRadius p))⁻¹) :=
    (Real.continuous_cos.comp continuous_inverseRadius).inv₀ (fun p => (inverse_cos_pos hε hπ p).ne')
  exact ((hInv.smul hBase).subtype_mk _).subtype_mk _

private theorem continuous_inverseNormal {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2) :
    Continuous (inverseNormal (ε := ε)) := by
  have hRead : Continuous (fun p : ↥(sphereTube ε) => readNormal (p : UnitSphere)) :=
    continuous_read.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hInv : Continuous (fun p : ↥(sphereTube ε) => (Real.sinc (inverseRadius p))⁻¹) :=
    (Real.continuous_sinc.comp continuous_inverseRadius).inv₀ (fun p => (inverse_sinc_pos hε hπ p).ne')
  exact hInv.smul hRead

private def tubeForward {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2) (q : ↥(normalDisk ε)) :
    ↥(sphereTube ε) := ⟨tubeMap q.1, tubeMap_mem hε hπ q.property⟩

private def tubeBackward {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2) (p : ↥(sphereTube ε)) :
    ↥(normalDisk ε) :=
  ⟨(inverseAxis hε hπ p, inverseNormal p),
    (inverseNormal_radius hε hπ p).trans_lt (inverseRadius_tube hε hπ p).2.1⟩

private theorem backward_forward {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    (q : ↥(normalDisk ε)) : tubeBackward hε hπ (tubeForward hε hπ q) = q := by
  have hq : radius q.1.2 < ε := q.property
  have h0 := radius_nonneg q.1.2
  let p := tubeForward hε hπ q
  have hr : inverseRadius p = radius q.1.2 := by
    change Real.arcsin (radius (readNormal (tubeMap q.1))) = _
    rw [read_tube_radius q.1 hq hπ]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (hq.le.trans hπ.le)
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    change (Real.cos (inverseRadius p))⁻¹ • basePart (tubeVector q.1) = ((q.1.1 : UnitSphere) : Ambient5)
    have hc : Real.cos (radius q.1.2) ≠ 0 := by
      rw [← hr]
      exact (inverse_cos_pos hε hπ p).ne'
    rw [hr, base_tubeVector, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · change (Real.sinc (inverseRadius p))⁻¹ • readNormal (tubeVector q.1) = q.1.2
    have hs : Real.sinc (radius q.1.2) ≠ 0 := (sinc_pos_on_normal_radius h0 (hq.trans hπ)).ne'
    rw [hr, read_tubeVector, smul_smul, inv_mul_cancel₀ hs, one_smul]

private theorem forward_backward {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2)
    (p : ↥(sphereTube ε)) : tubeForward hε hπ (tubeBackward hε hπ p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  change tubeVector (inverseAxis hε hπ p, inverseNormal p) = ((p : UnitSphere) : Ambient5)
  unfold tubeVector
  change Real.cos (radius (inverseNormal p)) • inverseVector p +
    Real.sinc (radius (inverseNormal p)) • normal (inverseNormal p) = _
  rw [inverseNormal_radius hε hπ p]
  have hBase : Real.cos (inverseRadius p) • inverseVector p = basePart ((p : UnitSphere) : Ambient5) := by
    rw [inverseVector, smul_smul, mul_inv_cancel₀ (inverse_cos_pos hε hπ p).ne', one_smul]
  have hNormal : Real.sinc (inverseRadius p) • normal (inverseNormal p) = normal (readNormal (p : UnitSphere)) := by
    rw [inverseNormal, normal_smul, smul_smul, mul_inv_cancel₀ (inverse_sinc_pos hε hπ p).ne', one_smul]
  rw [hBase, hNormal]
  exact sub_add_cancel _ _

private def tubeHomeomorph {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi / 2) :
    ↥(normalDisk ε) ≃ₜ ↥(sphereTube ε) where
  toFun := tubeForward hε hπ
  invFun := tubeBackward hε hπ
  left_inv := backward_forward hε hπ
  right_inv := forward_backward hε hπ
  continuous_toFun := (continuous_tubeMap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_inverseAxis hε hπ).prodMk (continuous_inverseNormal hε hπ)).subtype_mk _

run_cmd recordBoundary "TUBE_HOMEOMORPH_BOTH_EXACT_INVERSES"

private theorem tube_and_phase
    (R : ℝ → UnitSphere → UnitSphere)
    (hChord : ∀ (θ : ℝ) (p : UnitSphere),
      ‖(p : Ambient5) - (R (-θ) p : Ambient5)‖ ^ 2 =
        4 * Real.sin (θ / 2) ^ 2 * ((p.1 3)^2 + (p.1 4)^2)) :
let E5 := RoundS4CyclicGeometry.E5;
let S4 := RoundS4CyclicGeometry.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let radius := fun (z : W) => Real.sqrt (z.1^2 + z.2^2);
let normal := fun (z : W) =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let normalRead := fun (p : S4) => ((p : E5) 3, (p : E5) 4);
let rN := fun (p : S4) => radius (normalRead p);
let basePart := fun (p : S4) => (p : E5) - normal (normalRead p);
let angle := fun (θ : ℝ) (p : S4) =>
  InnerProductGeometry.angle (p : E5) (R (-θ) p : E5);
(∀ (θ : ℝ) (p : S4),
  rN p ≤ 1 ∧
  angle θ p = 2 * Real.arcsin (|Real.sin (θ/2)| * rN p) ∧
  angle θ p = 2 * Real.arcsin
    (‖(p : E5) - (R (-θ) p : E5)‖ / 2)) ∧
∃ F : Axis × W → S4,
  Continuous F ∧
  (∀ (y : Axis) (z : W), (F (y,z) : E5) =
    Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z) ∧
  (∀ y : Axis, F (y,(0 : W)) = (y : S4)) ∧
  (∀ z : W, ∃ φ : ℝ, z = (radius z * Real.cos φ,radius z * Real.sin φ)) ∧
  ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
    let B := {q : Axis × W | radius q.2 < ε};
    let tube := {p : S4 | rN p < Real.sin ε};
    IsOpen B ∧ IsOpen tube ∧
    (∀ (y : Axis) (z : W), radius z < ε →
      rN (F (y,z)) = Real.sin (radius z) ∧
      ∀ θ : ℝ, angle θ (F (y,z)) =
        2 * Real.arcsin (|Real.sin (θ/2)| * Real.sin (radius z))) ∧
    (∀ (θ : ℝ) (p : S4), p ∉ tube →
      Real.sin ε ≤ rN p ∧
      2 * Real.arcsin (|Real.sin (θ/2)| * Real.sin ε) ≤ angle θ p) ∧
    ∃ e : ↥B ≃ₜ ↥tube,
      (∀ q : ↥B, (e q : S4) = F q.1) ∧
      (∀ q : ↥tube, let p := (q : S4);
        let r := Real.arcsin (rN p);
        (((e.symm q).1.1 : S4) : E5) = (Real.cos r)⁻¹ • basePart p ∧
        (e.symm q).1.2 = (Real.sinc r)⁻¹ • normalRead p) := by
  intro E S Y W rad normal rd rN base angle
  have phase (θ : ℝ) (p : UnitSphere) := actual_phase R hChord θ p
  refine ⟨fun θ p => ⟨rN_bound p, (phase θ p).1, (phase θ p).2⟩, tubeMap, continuous_tubeMap,
    fun _ _ => rfl, ?_, polar_coordinates, ?_⟩
  · intro y
    apply Subtype.ext
    change tubeVector (y, (0 : ℝ × ℝ)) = ((y : UnitSphere) : Ambient5)
    have hz : radius (0 : ℝ × ℝ) = 0 := by norm_num [radius]
    simp only [tubeVector, hz, Real.cos_zero, Real.sinc_zero, one_smul, normal_zero, add_zero]
  intro ε hε hπ B tube
  refine ⟨open_normalDisk ε, open_sphereTube ε, ?_, ?_, tubeHomeomorph hε hπ,
    fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro y z hz
    have hrad := read_tube_radius (y,z) hz hπ
    refine ⟨hrad, ?_⟩
    intro θ
    exact (phase θ (tubeMap (y,z))).1.trans
      (congrArg (fun r : ℝ => 2 * Real.arcsin (|Real.sin (θ/2)| * r)) hrad)
  · intro θ p hp
    have hle : Real.sin ε ≤ rN p := le_of_not_gt hp
    refine ⟨hle, ?_⟩
    calc
      _ ≤ 2 * Real.arcsin (|Real.sin (θ/2)| * rN p) :=
        mul_le_mul_of_nonneg_left
          (Real.arcsin_le_arcsin (mul_le_mul_of_nonneg_left hle (abs_nonneg _))) (by norm_num)
      _ = _ := (phase θ p).1.symm

run_cmd recordBoundary "TUBE_AND_COMPLEMENT_PHASE_BOUNDS"

theorem the_original_fixed_axis_has_its_actual_normal_tube_and_phase :
let E5 := RoundS4CyclicGeometry.E5;
let S4 := RoundS4CyclicGeometry.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
let radius := fun (z : W) => Real.sqrt (z.1^2 + z.2^2);
let normal := fun (z : W) =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let normalRead := fun (p : S4) => ((p : E5) 3, (p : E5) 4);
let rN := fun (p : S4) => radius (normalRead p);
let basePart := fun (p : S4) => (p : E5) - normal (normalRead p);
let angle := fun (θ : ℝ) (p : S4) =>
  InnerProductGeometry.angle (p : E5) (RoundS4CyclicGeometry.sphereRotate (-θ) p : E5);
(∀ (θ : ℝ) (p : S4),
  rN p ≤ 1 ∧
  angle θ p = 2 * Real.arcsin (|Real.sin (θ/2)| * rN p) ∧
  angle θ p = 2 * Real.arcsin
    (‖(p : E5) - (RoundS4CyclicGeometry.sphereRotate (-θ) p : E5)‖ / 2)) ∧
∃ F : Axis × W → S4,
  Continuous F ∧
  (∀ (y : Axis) (z : W), (F (y,z) : E5) =
    Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z) ∧
  (∀ y : Axis, F (y,(0 : W)) = (y : S4)) ∧
  (∀ z : W, ∃ φ : ℝ, z = (radius z * Real.cos φ,radius z * Real.sin φ)) ∧
  ∀ ε : ℝ, 0 < ε → ε < Real.pi / 2 →
    let B := {q : Axis × W | radius q.2 < ε};
    let tube := {p : S4 | rN p < Real.sin ε};
    IsOpen B ∧ IsOpen tube ∧
    (∀ (y : Axis) (z : W), radius z < ε →
      rN (F (y,z)) = Real.sin (radius z) ∧
      ∀ θ : ℝ, angle θ (F (y,z)) =
        2 * Real.arcsin (|Real.sin (θ/2)| * Real.sin (radius z))) ∧
    (∀ (θ : ℝ) (p : S4), p ∉ tube →
      Real.sin ε ≤ rN p ∧
      2 * Real.arcsin (|Real.sin (θ/2)| * Real.sin ε) ≤ angle θ p) ∧
    ∃ e : ↥B ≃ₜ ↥tube,
      (∀ q : ↥B, (e q : S4) = F q.1) ∧
      (∀ q : ↥tube, let p := (q : S4);
        let r := Real.arcsin (rN p);
        (((e.symm q).1.1 : S4) : E5) = (Real.cos r)⁻¹ • basePart p ∧
        (e.symm q).1.2 = (Real.sinc r)⁻¹ • normalRead p) :=
  tube_and_phase RoundS4CyclicGeometry.sphereRotate
    S4FixedSurfaceNormalHeatLocalization.round_inverse_rotation_chord

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisNormalTubeAndGaussianPhase
