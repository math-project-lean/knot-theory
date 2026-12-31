import KnotHolonomy.ProofExecution20261113.OriginalSmoothMatrixTransportHasItsActualParametricTimePath
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise unitInterval Classical
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open OriginalSmoothMatrixTransportHasItsActualParametricTimePath
open OriginalNativeCompactJointBoundarySlotPrefixTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalOneRescaledTransportSolvesTheActualSmoothTemporalEquation

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {V : Set ℝ} {a b : ℝ}

private theorem segment_mem {t s : ℝ} (ht : t ∈ Icc a b)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    a + (t - a) * s ∈ Icc a b := by
  have hd : 0 ≤ t - a := sub_nonneg.mpr ht.1
  refine ⟨le_add_of_nonneg_right (mul_nonneg hd hs.1), ?_⟩
  calc
    a + (t - a) * s ≤ a + (t - a) * 1 :=
      by linarith [mul_le_mul_of_nonneg_left hs.2 hd]
    _ = t := by ring
    _ ≤ b := ht.2

private theorem normalized_mem (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
  have hd := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,
    (div_le_one hd).mpr (by linarith [ht.2])⟩

private theorem normalized_interior (hab : a < b) {t : ℝ} (ht : t ∈ Ioo a b) :
    (t - a) / (b - a) ∈ Ioo (0 : ℝ) 1 := by
  have hd := sub_pos.mpr hab
  exact ⟨div_pos (sub_pos.mpr ht.1) hd,
    (div_lt_one hd).mpr (by linarith [ht.2])⟩

private theorem normalized_mul (hab : a < b) (t : ℝ) :
    (t - a) / (b - a) * (b - a) = t - a :=
  div_mul_cancel₀ _ (sub_pos.mpr hab).ne'

private theorem normalized_eval (hab : a < b) (t s : ℝ) :
    a + (b - a) * ((t - a) / (b - a) * s) = a + (t - a) * s := by
  rw [← mul_assoc, mul_comm (b - a), normalized_mul hab]

private theorem normalized_prefix_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (s : I) : r * (s : ℝ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg hr.1 s.property.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left s.property.2 hr.1).trans (by
    simpa only [mul_one] using hr.2)

-- Only compact time enters the continuous-map carrier. Outside the spatial
-- domain we choose the zero path, so its Lie algebra proof is still total.
private def fullPath (hab : a < b) (hVab : Icc a b ⊆ V)
    (φ : ℝ × E → Matrix2) (hφ : ContDiffOn ℝ ∞ φ (V ×ˢ U)) (x : E) :
    MatrixTimePath :=
  if hx : x ∈ U then
    ⟨fun s => (b - a) • φ (a + (b - a) * (s : ℝ), x), by
      let q : I → ℝ × E := fun s => (a + (b - a) * (s : ℝ), x)
      have hq : Continuous q :=
        (continuous_const.add (continuous_const.mul continuous_subtype_val)).prodMk
          continuous_const
      have hqV (s : I) : q s ∈ V ×ˢ U :=
        ⟨hVab (segment_mem (t := b) ⟨hab.le, le_rfl⟩ s.property), hx⟩
      have hc : Continuous (fun s : I => φ (q s)) :=
        hφ.continuousOn.comp_continuous hq hqV
      exact (continuous_const : Continuous (fun _ : I => b - a)).smul hc⟩
  else 0

private theorem fullPath_read (hab : a < b) (hVab : Icc a b ⊆ V)
    (φ : ℝ × E → Matrix2) (hφ : ContDiffOn ℝ ∞ φ (V ×ˢ U))
    (x : E) (hx : x ∈ U) (s : I) :
    fullPath hab hVab φ hφ x s = (b - a) • φ (a + (b - a) * (s : ℝ), x) := by
  rw [fullPath, dite_eq_left hx]
  rfl

private theorem fullPath_outside (hab : a < b) (hVab : Icc a b ⊆ V)
    (φ : ℝ × E → Matrix2) (hφ : ContDiffOn ℝ ∞ φ (V ×ˢ U))
    (x : E) (hx : x ∉ U) :
    fullPath hab hVab φ hφ x = 0 := by
  rw [fullPath, dite_eq_right hx]

attribute [local instance] LieRing.ofAssociativeRing in
private theorem fullPath_mem (hab : a < b) (hVab : Icc a b ⊆ V)
    (φ : ℝ × E → Matrix2) (hφ : ContDiffOn ℝ ∞ φ (V ×ˢ U))
    (hsu : ∀ p ∈ V ×ˢ U, φ p ∈ su2) (x : E) (s : I) :
    fullPath hab hVab φ hφ x s ∈ su2 := by
  by_cases hx : x ∈ U
  · rw [fullPath_read hab hVab φ hφ x hx]
    exact su2.smul_mem _ (hsu _ ⟨hVab (segment_mem (t := b) ⟨hab.le, le_rfl⟩ s.property), hx⟩)
  · rw [fullPath_outside hab hVab φ hφ x hx, ContinuousMap.zero_apply]
    exact su2.zero_mem

section Prefix

variable (φ : ℝ × E → Matrix2) (P : E → MatrixTimePath)
variable (hP : ∀ x s, P x s ∈ su2)

private def prefixPath (a b : ℝ) (p : ℝ × E) : MatrixTimePath :=
  nativeInitialSegmentCoefficient (P p.2) ((p.1 - a) / (b - a))

include hP in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem prefixPath_mem (a b : ℝ) (p : ℝ × E) (s : I) :
    prefixPath P a b p s ∈ su2 :=
  nativeInitialSegmentCoefficient_mem (P p.2) (hP p.2) _ s

private def endpoint (a b : ℝ) (p : ℝ × E) : SU2 :=
  nonflatMatrixHolonomy (prefixPath P a b p) (prefixPath_mem P hP a b p)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem endpoint_read (hab : a < b) (x : E) (t : ℝ) (ht : t ∈ Icc a b) :
    (endpoint P hP a b (t, x)).val =
      nonflatMatrixTransport (P x) (hP x) ((t - a) / (b - a)) :=
  actual_unitary_transport_reads_its_true_initial_segment_endpoint
    (P x) (hP x) _ (normalized_mem hab ht)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem endpoint_left (hab : a < b) (x : E) :
    endpoint P hP a b (a, x) = 1 := by
  apply Subtype.ext
  rw [endpoint_read P hP hab x a ⟨le_rfl, hab.le⟩, sub_self, zero_div,
    nonflatMatrixTransport_initial]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem endpoint_right (hab : a < b) (x : E) :
    endpoint P hP a b (b, x) = nonflatMatrixHolonomy (P x) (hP x) := by
  apply Subtype.ext
  rw [endpoint_read P hP hab x b ⟨hab.le, le_rfl⟩, div_self (sub_pos.mpr hab).ne']
  rfl

variable (hread : ∀ x ∈ U, ∀ s : I, P x s = (b - a) • φ (a + (b - a) * (s : ℝ), x))

include hread in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem extended_read (x : E) (hx : x ∈ U) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    matrixTimeExtend (P x) r = (b - a) • φ (a + (b - a) * r, x) := by
  let u : I := ⟨r, hr⟩
  change matrixTimeExtend (P x) (u : ℝ) = _
  rw [matrixTimeExtend_coe]
  exact hread x hx u

include hread in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem prefixPath_read (hab : a < b) (p : ℝ × E)
    (hp : p ∈ Ioo a b ×ˢ U) (s : I) :
    prefixPath P a b p s = (p.1 - a) • φ (a + (p.1 - a) * (s : ℝ), p.2) := by
  have ht : p.1 ∈ Icc a b := Ioo_subset_Icc_self hp.1
  have hr := normalized_prefix_mem (normalized_mem hab ht) s
  change ((p.1 - a) / (b - a)) •
    matrixTimeExtend (P p.2) (((p.1 - a) / (b - a)) * (s : ℝ)) = _
  rw [extended_read φ P hread p.2 hp.2 _ hr, normalized_eval hab,
    smul_smul, normalized_mul hab]

-- The ambient coefficient has no clamp. Its domain is a preimage of the
-- given open set and contains each entire closed parameter interval.
include hread in
private theorem prefixPath_smooth (hU : IsOpen U) (hV : IsOpen V)
    (hab : a < b) (hVab : Icc a b ⊆ V) (hφ : ContDiffOn ℝ ∞ φ (V ×ˢ U)) :
    ContDiffOn ℝ ∞ (prefixPath P a b) (Ioo a b ×ˢ U) := by
  let S := Ioo a b ×ˢ U
  let d : (ℝ × E) × ℝ → ℝ := fun q => q.1.1 - a
  let z : (ℝ × E) × ℝ → ℝ × E := fun q => (a + d q * q.2, q.1.2)
  let W := z ⁻¹' (V ×ˢ U)
  let f : (ℝ × E) × ℝ → Matrix2 := fun q => d q • φ (z q)
  have hd : ContDiff ℝ ∞ d :=
    (contDiff_fst.comp contDiff_fst).sub contDiff_const
  have hz : ContDiff ℝ ∞ z :=
    (contDiff_const.add (hd.mul contDiff_snd)).prodMk (contDiff_snd.comp contDiff_fst)
  have hW : IsOpen W := (hV.prod hU).preimage hz.continuous
  have hSW : S ×ˢ Icc (0 : ℝ) 1 ⊆ W := by
    intro q hq
    have ht : q.1.1 ∈ Icc a b := Ioo_subset_Icc_self hq.1.1
    exact ⟨hVab (segment_mem ht hq.2), hq.1.2⟩
  have hm : MapsTo z W (V ×ˢ U) := fun _ h => h
  have hf : ContDiffOn ℝ ∞ f W :=
    hd.contDiffOn.smul (hφ.comp hz.contDiffOn hm)
  exact the_actual_compact_time_family_has_its_same_smooth_parameter
    (ℝ × E) Matrix2 S W f (prefixPath P a b) (isOpen_Ioo.prod hU) hW hSW hf
    (prefixPath_read φ P hread hab)

include hread in
private theorem endpoint_smooth (hU : IsOpen U) (hV : IsOpen V)
    (hab : a < b) (hVab : Icc a b ⊆ V) (hφ : ContDiffOn ℝ ∞ φ (V ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p => (endpoint P hP a b p).val) (Ioo a b ×ˢ U) := by
  have hp := prefixPath_smooth φ P hread hU hV hab hVab hφ
  intro p h
  exact (nonflatMatrixHolonomy_contDiffAt (prefixPath P a b) (prefixPath_mem P hP a b)
    (hp.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds h))).contDiffWithinAt

include hread in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem physical_coefficient (hab : a < b) (x : E) (hx : x ∈ U)
    (t : ℝ) (ht : t ∈ Icc a b) :
    matrixTimeExtend (P x) ((t - a) / (b - a)) = (b - a) • φ (t, x) := by
  have he : a + (b - a) * ((t - a) / (b - a)) = t := by
    rw [mul_comm (b - a), normalized_mul hab]
    ring
  rw [extended_read φ P hread x hx _ (normalized_mem hab ht), he]

private theorem cancel_length (hab : a < b) (A B : Matrix2) :
    (1 / (b - a)) • -(((b - a) • A) * B) = -(A * B) := by
  rw [smul_mul_assoc, smul_neg, smul_smul, one_div,
    inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_smul]

include hread in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem transport_derivative (hab : a < b) (x : E) (hx : x ∈ U)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => nonflatMatrixTransport (P x) (hP x) ((s - a) / (b - a)))
      (-(φ (t, x) * nonflatMatrixTransport (P x) (hP x) ((t - a) / (b - a)))) t := by
  let τ := fun s : ℝ => (s - a) / (b - a)
  let T := nonflatMatrixTransport (P x) (hP x)
  have hτ : HasDerivAt τ (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have hr : τ t ∈ Ioo (0 : ℝ) 1 := normalized_interior hab ht
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 (τ t) := Icc_mem_nhds hr.1 hr.2
  have hT : HasDerivAt T (-(matrixTimeExtend (P x) (τ t) * T (τ t))) (τ t) :=
    (nonflatMatrixTransport_hasDerivWithinAt (P x) (hP x)
      (Ioo_subset_Icc_self hr)).hasDerivAt hn
  have hc : HasDerivAt (fun s => T (τ s))
      ((1 / (b - a)) • -(matrixTimeExtend (P x) (τ t) * T (τ t))) t :=
    hT.scomp t hτ
  have he : matrixTimeExtend (P x) (τ t) = (b - a) • φ (t, x) :=
    physical_coefficient φ P hread hab x hx t (Ioo_subset_Icc_self ht)
  rw [he, cancel_length hab] at hc
  exact hc

include hread in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem endpoint_derivative (hab : a < b) (x : E) (hx : x ∈ U)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => (endpoint P hP a b (s, x)).val)
      (-(φ (t, x) * (endpoint P hP a b (t, x)).val)) t := by
  rw [endpoint_read P hP hab x t (Ioo_subset_Icc_self ht)]
  apply (transport_derivative φ P hP hread hab x hx t ht).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact endpoint_read P hP hab x s (Ioo_subset_Icc_self hs)

end Prefix

theorem one_rescaled_transport_solves_the_actual_smooth_temporal_equation :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (V : Set ℝ) (a b : ℝ) (φ : ℝ × E → Matrix2),
    IsOpen U → IsOpen V → a < b → Icc a b ⊆ V →
    ContDiffOn ℝ ∞ φ (V ×ˢ U) → (∀ p ∈ V ×ˢ U, φ p ∈ su2) →
    ∃ (P : E → MatrixTimePath) (hP : ∀ x s, P x s ∈ su2),
      (∀ x ∈ U, ∀ s : I, P x s = (b - a) • φ (a + (b - a) * (s : ℝ), x)) ∧
      (∀ x ∉ U, P x = 0) ∧
      ∃ G : ℝ × E → SU2,
        (∀ x ∈ U, ∀ t ∈ Icc a b, (G (t, x)).val =
          nonflatMatrixTransport (P x) (hP x) ((t - a) / (b - a))) ∧
        (∀ x ∈ U, G (a, x) = 1) ∧
        (∀ x ∈ U, G (b, x) = nonflatMatrixHolonomy (P x) (hP x)) ∧
        ContDiffOn ℝ ∞ (fun p => (G p).val) (Ioo a b ×ˢ U) ∧
        ∀ x ∈ U, ∀ t ∈ Ioo a b,
          HasDerivAt (fun s => (G (s, x)).val) (-(φ (t, x) * (G (t, x)).val)) t := by
  intro E _ _ U V a b φ hU hV hab hVab hφ hsu
  let P := fullPath hab hVab φ hφ
  have hP : ∀ x s, P x s ∈ su2 := fullPath_mem hab hVab φ hφ hsu
  have hread : ∀ x ∈ U, ∀ s : I, P x s = (b - a) • φ (a + (b - a) * (s : ℝ), x) :=
    fullPath_read hab hVab φ hφ
  refine ⟨P, hP, hread, fullPath_outside hab hVab φ hφ, endpoint P hP a b,
    fun x _ => endpoint_read P hP hab x,
    fun x _ => endpoint_left P hP hab x,
    fun x _ => endpoint_right P hP hab x, ?_, ?_⟩
  · exact endpoint_smooth φ P hP hread hU hV hab hVab hφ
  · exact endpoint_derivative φ P hP hread hab

private theorem checkedExpected :
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (V : Set ℝ) (a b : ℝ) (φ : ℝ × E → Matrix2),
    IsOpen U → IsOpen V → a < b → Icc a b ⊆ V →
    ContDiffOn ℝ ∞ φ (V ×ˢ U) → (∀ p ∈ V ×ˢ U, φ p ∈ su2) →
    ∃ (P : E → MatrixTimePath) (hP : ∀ x s, P x s ∈ su2),
      (∀ x ∈ U, ∀ s : I, P x s = (b - a) • φ (a + (b - a) * (s : ℝ), x)) ∧
      (∀ x ∉ U, P x = 0) ∧
      ∃ G : ℝ × E → SU2,
        (∀ x ∈ U, ∀ t ∈ Icc a b, (G (t, x)).val =
          nonflatMatrixTransport (P x) (hP x) ((t - a) / (b - a))) ∧
        (∀ x ∈ U, G (a, x) = 1) ∧
        (∀ x ∈ U, G (b, x) = nonflatMatrixHolonomy (P x) (hP x)) ∧
        ContDiffOn ℝ ∞ (fun p => (G p).val) (Ioo a b ×ˢ U) ∧
        ∀ x ∈ U, ∀ t ∈ Ioo a b,
          HasDerivAt (fun s => (G (s, x)).val) (-(φ (t, x) * (G (t, x)).val)) t := one_rescaled_transport_solves_the_actual_smooth_temporal_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneRescaledTransportSolvesTheActualSmoothTemporalEquation
