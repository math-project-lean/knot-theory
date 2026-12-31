import KnotHolonomy.ProofExecution20261113.S4IdentityFilteredHeatCoefficient
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.RepresentationTheory.Basic

noncomputable section
open Manifold MeasureTheory Filter KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold Matrix ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open scoped _root_.Topology

private def b574Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B574:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_76d302c200d9_B574_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B574" then
    IO.FS.withFile "B574_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b574Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4IdentityHeatIndexGluing

private abbrev GaugeMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def wedgeTrace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V →ₗ[ℝ] V →ₗ[ℝ] GaugeMatrix) (e : Fin 4 → V) : ℂ :=
  2 * (Matrix.trace (F (e 0) (e 1) * F (e 2) (e 3)) -
    Matrix.trace (F (e 0) (e 2) * F (e 1) (e 3)) +
    Matrix.trace (F (e 0) (e 3) * F (e 1) (e 2)))

private theorem skew_diag {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V →ₗ[ℝ] V →ₗ[ℝ] GaugeMatrix) (hF : ∀ x y, F x y = -F y x)
    (x : V) : F x x = 0 := by
  ext i j
  have hz := congrArg (fun A : GaugeMatrix => A i j) (hF x x).symm
  exact CharZero.neg_eq_self_iff.mp hz

private theorem wedgeTrace_repeated {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V →ₗ[ℝ] V →ₗ[ℝ] GaugeMatrix) (hF : ∀ x y, F x y = -F y x)
    (m : Fin 4 → V) (i j : Fin 4) (he : m i = m j) (hne : i ≠ j) :
    wedgeTrace F m = 0 := by
  have hD := skew_diag F hF
  suffices ordered : ∀ a b : Fin 4, a < b → m a = m b → wedgeTrace F m = 0 by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ordered i j h he
    · exact ordered j i h he.symm
  intro a b hab h
  fin_cases a <;> fin_cases b <;> norm_num [Fin.lt_def] at hab
  · change m 0 = m 1 at h
    rw [wedgeTrace, ← h]
    simp only [hD, zero_mul, Matrix.trace_zero]
    rw [Matrix.trace_mul_comm (F (m 0) (m 3)) (F (m 0) (m 2))]
    ring
  · change m 0 = m 2 at h
    rw [wedgeTrace, ← h, hF (m 1) (m 0)]
    simp only [hD, zero_mul, mul_neg, Matrix.trace_neg, Matrix.trace_zero]
    rw [Matrix.trace_mul_comm (F (m 0) (m 3)) (F (m 0) (m 1))]
    ring
  · change m 0 = m 3 at h
    rw [wedgeTrace, ← h, hF (m 2) (m 0), hF (m 1) (m 0)]
    simp only [hD, zero_mul, mul_neg, Matrix.trace_neg, Matrix.trace_zero]
    rw [Matrix.trace_mul_comm (F (m 0) (m 2)) (F (m 0) (m 1))]
    ring
  · change m 1 = m 2 at h
    rw [wedgeTrace, ← h]
    simp only [hD, mul_zero, Matrix.trace_zero, sub_self, add_zero, mul_zero]
  · change m 1 = m 3 at h
    rw [wedgeTrace, ← h, hF (m 2) (m 1)]
    simp only [hD, mul_zero, mul_neg, Matrix.trace_neg, Matrix.trace_zero]
    ring
  · change m 2 = m 3 at h
    rw [wedgeTrace, ← h]
    simp only [hD, mul_zero, Matrix.trace_zero]
    ring

private def frameDecidableEq : DecidableEq (Fin 4) := inferInstance

private def wedgeAlternating {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : V →ₗ[ℝ] V →ₗ[ℝ] GaugeMatrix) (hF : ∀ x y, F x y = -F y x) :
    AlternatingMap ℝ V ℂ (Fin 4) where
  toFun := wedgeTrace F
  map_update_add' := by
    intro inst m i x y
    have hInst : inst = frameDecidableEq := Subsingleton.elim _ _
    subst inst
    fin_cases i <;>
      simp (config := {decide := true})
        [wedgeTrace, Function.update, LinearMap.add_apply, add_mul, mul_add,
          Matrix.trace_add] <;> ring
  map_update_smul' := by
    intro inst m i r x
    have hInst : inst = frameDecidableEq := Subsingleton.elim _ _
    subst inst
    fin_cases i <;>
      simp (config := {decide := true})
        [wedgeTrace, Function.update, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm,
          Matrix.trace_smul, Complex.real_smul] <;> ring
  map_eq_zero_of_eq' := wedgeTrace_repeated F hF

private theorem conjugated_trace_pair (L Q A B : GaugeMatrix) (hQL : Q * L = 1) :
    Matrix.trace ((L * A * Q) * (L * B * Q)) = Matrix.trace (A * B) := by
  have hProduct : (L * A * Q) * (L * B * Q) = (L * (A * B)) * Q := by
    calc
      _ = (L * (A * ((Q * L) * B))) * Q := by simp only [mul_assoc]
      _ = _ := by rw [hQL, one_mul]
  rw [hProduct, Matrix.trace_mul_comm (L * (A * B)) Q, ← mul_assoc, hQL, one_mul]

private theorem alternating_basis_value {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : AlternatingMap ℝ V ℂ (Fin 4)) (b : Module.Basis (Fin 4) ℝ V) (e : Fin 4 → V) :
    a e = (b.det e : ℂ) * a b := by
  classical
  let m : ℝ →ₗ[ℝ] ℂ := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (a b)
  have hBasis : a b = (m.compAlternatingMap b.det) b := by simp [m, b.det_self]
  have hAll : a = m.compAlternatingMap b.det := by
    refine b.ext_alternating (fun i hi => ?_)
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change a (b ∘ σ) = (m.compAlternatingMap b.det) (b ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, hBasis]
  calc
    a e = (m.compAlternatingMap b.det) e := DFunLike.congr_fun hAll e
    _ = _ := by simp [m, Complex.real_smul]

run_cmd b574Boundary "ALTERNATING_WEDGE_HELPERS"

theorem round_original_wedge_trace_covariant_on_all_frames :
let S4 := S4StereographicMetric.S4;
let K := Matrix (Fin 2) (Fin 2) ℂ;
∀ (p : S4),
  let V := TangentSpace (𝓡 4) p;
  ∀ (F : V →ₗ[ℝ] V →ₗ[ℝ] K),
    (∀ x y : V, F x y = -F y x) →
    ∃ a : AlternatingMap ℝ V ℂ (Fin 4),
      (∀ e : Fin 4 → V, a e = (2 : ℂ) * Matrix.trace
      (F (e 0) (e 1) * F (e 2) (e 3) -
        F (e 0) (e 2) * F (e 1) (e 3) +
        F (e 0) (e 3) * F (e 1) (e 2))) ∧
      (∀ (L Q : K), Q * L = 1 → ∀ e : Fin 4 → V,
        a e = (2 : ℂ) * Matrix.trace
      ((fun x y : V => L * F x y * Q) (e 0) (e 1) * (fun x y : V => L * F x y * Q) (e 2) (e 3) -
        (fun x y : V => L * F x y * Q) (e 0) (e 2) * (fun x y : V => L * F x y * Q) (e 1) (e 3) +
        (fun x y : V => L * F x y * Q) (e 0) (e 3) * (fun x y : V => L * F x y * Q) (e 1) (e 2))) ∧
      (∀ (b : Module.Basis (Fin 4) ℝ V),
        b.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p →
        (∀ i j, S4StereographicMetric.roundInner p (b i) (b j) = if i = j then 1 else 0) →
        ∀ e : Fin 4 → V,
          a e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * a b)
 := by
  intro S4 K p V F hF
  let a : AlternatingMap ℝ V ℂ (Fin 4) := wedgeAlternating F hF
  refine ⟨a, ?_, ?_, ?_⟩
  · intro e
    change wedgeTrace F e = _
    simp only [wedgeTrace, Matrix.trace_add, Matrix.trace_sub] <;> rfl
  · intro L Q hQL e
    change wedgeTrace F e = _
    simp only [wedgeTrace, Matrix.trace_add, Matrix.trace_sub, conjugated_trace_pair L Q _ _ hQL] <;> rfl
  · intro b ho hb e
    have hVol := (S4OutwardRoundVolume.outwardRoundVolume_exact p).2 b ho hb
    calc
      a e = (b.det e : ℂ) * a b := alternating_basis_value a b e
      _ = _ := by
        change (b.det e : ℂ) * a b =
          ((S4OutwardRoundVolume.outwardRoundVolume p).toAlternatingMap e : ℂ) * a b
        rw [hVol]

run_cmd b574Boundary "DECLARATION_1"

private theorem trace_mul_norm_bound {I : Type*} [Fintype I]
    (G R : Matrix I I ℂ) (A B : ℝ) (hA : 0 ≤ A)
    (hG : ∀ i j, ‖G i j‖ ≤ A) (hR : ∀ i j, ‖R i j‖ ≤ B) :
    ‖Matrix.trace (G * R)‖ ≤ (Fintype.card I : ℝ) ^ 2 * A * B := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc
    ‖∑ i : I, ∑ j : I, G i j * R j i‖ ≤ ∑ i : I, ‖∑ j : I, G i j * R j i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i : I, ∑ _j : I, A * B := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hG i j) (hR j i) (norm_nonneg _) hA
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

private theorem heat_trace_remainder {I : Type*} [Fintype I] [DecidableEq I]
    (G U0 U1 U2 H R : Matrix I I ℂ) (t : ℝ)
    (ht : 0 < t)
    (h0 : Matrix.trace (G * U0) = 0) (h1 : Matrix.trace (G * U1) = 0)
    (hH : H = (((4 * (Real.pi : ℂ) * (t : ℂ)) ^ 2)⁻¹) •
      (U0 + (t : ℂ) • U1 + (t : ℂ) ^ 2 • U2 + R)) :
    Matrix.trace (G * H) - Matrix.trace (G * U2) / ((4 * (Real.pi : ℂ)) ^ 2) =
      (((4 * (Real.pi : ℂ) * (t : ℂ)) ^ 2)⁻¹) * Matrix.trace (G * R) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  rw [hH]
  simp only [mul_smul_comm, mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
    h0, h1, mul_zero, zero_add]
  field_simp [hπ, ht'] <;> ring

theorem round_identity_pointwise_matrix_remainder :
let K := Matrix (Fin 2) (Fin 2) ℂ;
let I := (Fin 2 ⊕ Fin 2) × Fin 2;
let M := Matrix I I ℂ;
∀ (p : S4StereographicMetric.S4) (e : Fin 4 → TangentSpace (𝓡 4) p),
  (∀ i j, S4StereographicMetric.roundInner p (e i) (e j) = if i = j then 1 else 0) →
  ∀ (F : TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] K),
    (∀ x y, F x y = -F y x) →
    let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (e i);
    let G := Matrix.kronecker (-(c 0 * c 1 * c 2 * c 3)) (1 : K);
    let str := fun Z : M => Matrix.trace (G * Z);
    let Ω := fun i j : Fin 4 =>
      (if i = j then (0 : M) else (-1 / 2 : ℂ) • Matrix.kronecker (c i * c j) (1 : K)) +
        Matrix.kronecker 1 (F (e i) (e j));
    let E := ∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then Matrix.kronecker (c i * c j) (F (e i) (e j)) else (0 : M);
    let V := (3 : ℂ) • (1 : M) + E;
    let w := (2 : ℂ) * Matrix.trace
      (F (e 0) (e 1) * F (e 2) (e 3) -
        F (e 0) (e 2) * F (e 1) (e 3) +
        F (e 0) (e 3) * F (e 1) (e 2));
    ∀ (U0 U1 U2 LV LL H R : M) (C Gmax B t : ℝ), 0 < t → 0 ≤ Gmax → 0 ≤ B →
      (U0 = 1 ∧ U1 = (2 : ℝ) • (1 : M) - V ∧
       str LV = 0 ∧ str LL = 0 ∧
       U2 = (1 / 2 : ℝ) • (V * V) - (2 : ℝ) • V - (1 / 6 : ℝ) • LV +
         (1 / 12 : ℝ) • (∑ a : Fin 4, ∑ i : Fin 4, Ω a i * Ω a i) +
         C • (1 : M) + (1 / 6 : ℝ) • LL) →
      H = (((4 * (Real.pi : ℂ) * (t : ℂ)) ^ 2)⁻¹) •
        (U0 + (t : ℂ) • U1 + (t : ℂ) ^ 2 • U2 + R) →
      (∀ i j : I, ‖G i j‖ ≤ Gmax) →
      (∀ i j : I, ‖R i j‖ ≤ B * t ^ 3) →
      ‖str H - (-w / (8 * (Real.pi : ℂ) ^ 2))‖ ≤
        (64 * Gmax * B / (4 * Real.pi) ^ 2) * t
 := by
  intro K I M p e he F hF c G str Ω E V w U0 U1 U2 LV LL H R C Gmax B t ht hGmax hB
    hData hH hG hR
  obtain ⟨hU0, hU1, hLV, hLL, hU2⟩ := hData
  have hSkew (i j : Fin 4) : F (e i) (e j) = -F (e j) (e i) := hF (e i) (e j)
  obtain ⟨h0, h1, hCoeff⟩ :=
    S4IdentityFilteredHeatCoefficient.native_identity_heat_density p e he
      (fun i j => F (e i) (e j)) hSkew U0 U1 U2 LV LL C hU0 hU1 hLV hLL hU2
  run_tac do
    liftM (b574Boundary "SAME_AGY05_TRACE_COEFFICIENT")
  have hDiff : str H - (-w / (8 * (Real.pi : ℂ) ^ 2)) =
      (((4 * (Real.pi : ℂ) * (t : ℂ)) ^ 2)⁻¹) * str R := by
    rw [← hCoeff]
    exact heat_trace_remainder G U0 U1 U2 H R t ht h0 h1 hH
  have hCard : Fintype.card I = 8 := by simp [I]
  have hTraceBound : ‖str R‖ ≤ 64 * Gmax * (B * t ^ 3) := by
    have hbound := trace_mul_norm_bound G R Gmax (B * t ^ 3) hGmax hG hR
    norm_num [hCard] at hbound
    exact hbound
  have hScale : ‖(((4 * (Real.pi : ℂ) * (t : ℂ)) ^ 2)⁻¹)‖ =
      (((4 * Real.pi) * t) ^ 2)⁻¹ := by
    norm_num [norm_inv, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos ht]
  rw [hDiff, norm_mul, hScale]
  calc
    _ ≤ (((4 * Real.pi) * t) ^ 2)⁻¹ * (64 * Gmax * (B * t ^ 3)) :=
      mul_le_mul_of_nonneg_left hTraceBound (by positivity)
    _ = _ := by
      field_simp [Real.pi_ne_zero, ne_of_gt ht] <;> ring

run_cmd b574Boundary "DECLARATION_2"

theorem round_identity_integral_right_limit :
let S4 := S4StereographicMetric.S4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
let μ := S4RoundVolume.roundVolume;
∀ (h : ℝ → S4 → ℂ) (g : S4 → ℂ) (C δ : ℝ), 0 ≤ C → 0 < δ →
  Integrable g μ →
  (∀ t : ℝ, 0 < t → t < δ → Integrable (h t) μ) →
  (∀ (t : ℝ) (p : S4), 0 < t → t < δ → ‖h t p - g p‖ ≤ C * t) →
  (∀ t : ℝ, 0 < t → t < δ →
    ‖(∫ p, h t p ∂μ) - (∫ p, g p ∂μ)‖ ≤ (μ Set.univ).toReal * (C * t)) ∧
  Tendsto (fun t : ℝ => ∫ p, h t p ∂μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ p, g p ∂μ))
 := by
  intro S4 μ h g C δ hC hδ hg hh hPoint
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : IsFiniteMeasure μ :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  have hBound (t : ℝ) (ht : 0 < t) (htδ : t < δ) :
      ‖(∫ p, h t p ∂μ) - (∫ p, g p ∂μ)‖ ≤ (μ Set.univ).toReal * (C * t) := by
    rw [← integral_sub (hh t ht htδ) hg]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun p => h t p - g p)
      (Filter.Eventually.of_forall fun p => hPoint t p ht htδ)
    simpa only [Measure.real, mul_comm] using h
  refine ⟨hBound, ?_⟩
  have hPos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have hLt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hUpper : Continuous (fun t : ℝ => (μ Set.univ).toReal * (C * t)) :=
    continuous_const.mul (continuous_const.mul continuous_id)
  have hUpper0 : Tendsto (fun t : ℝ => (μ Set.univ).toReal * (C * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [mul_zero] using
      (hUpper.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper0
  · exact Filter.Eventually.of_forall fun t => norm_nonneg _
  · filter_upwards [hPos, hLt] with t htp htδ
    exact hBound t htp htδ

run_cmd b574Boundary "DECLARATION_3"

theorem round_identity_same_kernel_dimension_from_curvature.{u} :
let S4 := S4StereographicMetric.S4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
let μ := S4RoundVolume.roundVolume;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let I := (Fin 2 ⊕ Fin 2) × Fin 2;
let M := Matrix I I ℂ;
∀ (b : (p : S4) → Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)),
  (∀ p, (b p).orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p) →
  (∀ (p : S4) (i j : Fin 4),
    S4StereographicMetric.roundInner p (b p i) (b p j) = if i = j then 1 else 0) →
  ∀ (F : (p : S4) → TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] K),
    (∀ p x y, F p x y = -F p y x) →
    let w := fun p : S4 => (2 : ℂ) * Matrix.trace
      ((F p) ((b p) 0) ((b p) 1) * (F p) ((b p) 2) ((b p) 3) -
        (F p) ((b p) 0) ((b p) 2) * (F p) ((b p) 1) ((b p) 3) +
        (F p) ((b p) 0) ((b p) 3) * (F p) ((b p) 1) ((b p) 2));
    let G := fun p : S4 =>
      let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (b p i);
      Matrix.kronecker (-(c 0 * c 1 * c 2 * c 3)) (1 : K);
    ∀ (U0 U1 U2 LV LL : S4 → M) (C : S4 → ℝ)
      (H R : ℝ → S4 → M) (Gmax B δ : ℝ), 0 ≤ Gmax → 0 ≤ B → 0 < δ →
      (∀ p : S4,
        let c := fun i : Fin 4 => S4NativeClifford.nativeClifford p (b p i);
        let G := Matrix.kronecker (-(c 0 * c 1 * c 2 * c 3)) (1 : K);
        let str := fun Z : M => Matrix.trace (G * Z);
        let Ω := fun i j : Fin 4 =>
          (if i = j then (0 : M) else (-1 / 2 : ℂ) • Matrix.kronecker (c i * c j) (1 : K)) +
            Matrix.kronecker 1 (F p (b p i) (b p j));
        let E := ∑ i : Fin 4, ∑ j : Fin 4,
          if i < j then Matrix.kronecker (c i * c j) (F p (b p i) (b p j)) else (0 : M);
        let V := (3 : ℂ) • (1 : M) + E;
        U0 p = 1 ∧ U1 p = (2 : ℝ) • (1 : M) - V ∧
        str (LV p) = 0 ∧ str (LL p) = 0 ∧
        U2 p = (1 / 2 : ℝ) • (V * V) - (2 : ℝ) • V - (1 / 6 : ℝ) • LV p +
          (1 / 12 : ℝ) • (∑ a : Fin 4, ∑ i : Fin 4, Ω a i * Ω a i) +
          C p • (1 : M) + (1 / 6 : ℝ) • LL p) →
      (∀ (t : ℝ) (p : S4), 0 < t → t < δ →
        H t p = (((4 * (Real.pi : ℂ) * (t : ℂ)) ^ 2)⁻¹) •
          (U0 p + (t : ℂ) • U1 p + (t : ℂ) ^ 2 • U2 p + R t p)) →
      (∀ (p : S4) (i j : I), ‖G p i j‖ ≤ Gmax) →
      (∀ (t : ℝ) (p : S4) (i j : I), 0 < t → t < δ → ‖R t p i j‖ ≤ B * t ^ 3) →
      Integrable w μ →
      (∀ t : ℝ, 0 < t → t < δ →
        Integrable (fun p => Matrix.trace (G p * H t p)) μ) →
      ∀ (ν : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) V) (spectral : ℝ → ℂ),
        (∀ t : ℝ, 0 < t →
          (∫ p, Matrix.trace (G p * H t p) ∂μ) = spectral t) →
        (∀ t : ℝ, 0 < t →
          spectral t = -LinearMap.trace ℂ V (ρ (Multiplicative.ofAdd (0 : ZMod (2 * ν))))) →
        ∃ a : (p : S4) → AlternatingMap ℝ (TangentSpace (𝓡 4) p) ℂ (Fin 4),
          (∀ (p : S4) (e : Fin 4 → TangentSpace (𝓡 4) p),
            a p e = (2 : ℂ) * Matrix.trace
      ((F p) (e 0) (e 1) * (F p) (e 2) (e 3) -
        (F p) (e 0) (e 2) * (F p) (e 1) (e 3) +
        (F p) (e 0) (e 3) * (F p) (e 1) (e 2))) ∧
          (∀ (p : S4) (e : Fin 4 → TangentSpace (𝓡 4) p),
            a p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * w p) ∧
          (Module.finrank ℂ V : ℂ) = (∫ p, w p ∂μ) / (8 * (Real.pi : ℂ) ^ 2) ∧
          (∀ t : ℝ, 0 < t →
            (∫ p, Matrix.trace (G p * H t p) ∂μ) = -(Module.finrank ℂ V : ℂ))
 := by
  classical
  intro S4 μ K I M b hOriented hBasis F hF w G U0 U1 U2 LV LL C H R Gmax B δ
    hGmax hB hδ hData hH hG hR hw hIntegrable ν V addV modV finiteV ρ spectral hSpectral hChar
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : AddCommGroup V := addV
  letI : Module ℂ V := modV
  letI : FiniteDimensional ℂ V := finiteV
  let f (t : ℝ) (p : S4) : ℂ := Matrix.trace (G p * H t p)
  let g (p : S4) : ℂ := -w p / (8 * (Real.pi : ℂ) ^ 2)
  let cBound : ℝ := 64 * Gmax * B / (4 * Real.pi) ^ 2
  have hcBound : 0 ≤ cBound := by dsimp [cBound]; positivity
  have hg : Integrable g μ := by
    simpa only [g, div_eq_mul_inv, Pi.neg_apply] using hw.neg.mul_const ((8 * (Real.pi : ℂ) ^ 2)⁻¹)
  have hPoint (t : ℝ) (p : S4) (ht : 0 < t) (htδ : t < δ) :
      ‖f t p - g p‖ ≤ cBound * t :=
    round_identity_pointwise_matrix_remainder p (b p) (hBasis p) (F p) (hF p)
      (U0 p) (U1 p) (U2 p) (LV p) (LL p) (H t p) (R t p) (C p)
      Gmax B t ht hGmax hB (hData p) (hH t p ht htδ) (hG p) (fun i j => hR t p i j ht htδ)
  have hLimit := (round_identity_integral_right_limit f g cBound δ hcBound hδ hg hIntegrable hPoint).2
  run_tac do
    liftM (b574Boundary "SAME_CURVATURE_RIGHT_LIMIT")
  have hTrace (t : ℝ) (ht : 0 < t) :
      (∫ p, f t p ∂μ) = -(Module.finrank ℂ V : ℂ) := by
    have h := (hSpectral t ht).trans (hChar t ht)
    change (∫ p, f t p ∂μ) = -LinearMap.trace ℂ V (ρ 1) at h
    simpa only [map_one, LinearMap.trace_one] using h
  have hPos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have hEventually : (fun t : ℝ => -(Module.finrank ℂ V : ℂ)) =ᶠ[
      nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun t : ℝ => ∫ p, f t p ∂μ) :=
    hPos.mono fun t ht => (hTrace t ht).symm
  have hConstant : Tendsto (fun t : ℝ => ∫ p, f t p ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Module.finrank ℂ V : ℂ))) :=
    tendsto_const_nhds.congr' hEventually
  haveI : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hComparison : (∫ p, g p ∂μ) = -(Module.finrank ℂ V : ℂ) :=
    tendsto_nhds_unique hLimit hConstant
  have hgInt : (∫ p, g p ∂μ) = -(∫ p, w p ∂μ) / (8 * (Real.pi : ℂ) ^ 2) := by
    dsimp only [g]
    rw [integral_div, integral_neg]
  have hDim : (Module.finrank ℂ V : ℂ) = (∫ p, w p ∂μ) / (8 * (Real.pi : ℂ) ^ 2) := by
    rw [hgInt, neg_div] at hComparison
    exact (neg_injective hComparison).symm
  have hAlt (p : S4) := round_original_wedge_trace_covariant_on_all_frames p (F p) (hF p)
  choose a ha hGauge hVolume using hAlt
  refine ⟨a, ha, ?_, hDim, hTrace⟩
  intro p e
  rw [hVolume p (b p) (hOriented p) (hBasis p) e, ha p (b p)]

run_cmd b574Boundary "DECLARATION_4"

run_cmd b574Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4IdentityHeatIndexGluing
