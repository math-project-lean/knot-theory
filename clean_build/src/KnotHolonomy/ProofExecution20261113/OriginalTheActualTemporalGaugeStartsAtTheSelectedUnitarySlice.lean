import KnotHolonomy.ProofExecution20261113.OriginalOneRescaledTransportSolvesTheActualSmoothTemporalEquation
import KnotHolonomy.Dots.Development.GaugeGeometry.PointwiseCalculus
import Mathlib.Analysis.Calculus.MeanValue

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

open KnotHolonomy.Dots.Development.GaugeGeometry
open OriginalOneRescaledTransportSolvesTheActualSmoothTemporalEquation

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualTemporalGaugeStartsAtTheSelectedUnitarySlice

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {a b t₀ : ℝ}

private def anchored (G : ℝ × E → SU2) (t₀ : ℝ) (h : E → SU2)
    (p : ℝ × E) : SU2 :=
  h p.2 * G (t₀, p.2) * (G p)⁻¹

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem anchored_product (G : ℝ × E → SU2) (h : E → SU2) (t₀ t : ℝ) (x : E) :
    anchored G t₀ h (t, x) * G (t, x) = h x * G (t₀, x) := by
  simp only [anchored, mul_assoc, inv_mul_cancel, mul_one]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem anchored_initial (G : ℝ × E → SU2) (h : E → SU2) (t₀ : ℝ) (x : E) :
    anchored G t₀ h (t₀, x) = h x := by
  simp only [anchored, mul_assoc, mul_inv_cancel, mul_one]

private theorem anchored_smooth (G : ℝ × E → SU2) (h : E → SU2)
    (hU : IsOpen U) (ht₀ : t₀ ∈ Ioo a b)
    (hG : ContDiffOn ℝ ∞ (fun p => (G p).val) (Ioo a b ×ˢ U))
    (hh : ContDiffOn ℝ ∞ (fun x => (h x).val) U) :
    ContDiffOn ℝ ∞ (fun p => (anchored G t₀ h p).val) (Ioo a b ×ˢ U) := by
  intro p hp
  have hS : IsOpen (Ioo a b ×ˢ U) := isOpen_Ioo.prod hU
  have hh' : ContDiffAt ℝ ∞ (fun q : ℝ × E => (h q.2).val) p :=
    (hh.contDiffAt (hU.mem_nhds hp.2)).comp p contDiff_snd.contDiffAt
  have hslice : ContDiff ℝ ∞ (fun q : ℝ × E => (t₀, q.2)) :=
    contDiff_const.prodMk contDiff_snd
  have hmem : (t₀, p.2) ∈ Ioo a b ×ˢ U := ⟨ht₀, hp.2⟩
  have hbase : ContDiffAt ℝ ∞
      ((fun y : ℝ × E => (G y).val) ∘ (fun q : ℝ × E => (t₀, q.2))) p :=
    (hG.contDiffAt (hS.mem_nhds hmem)).comp p hslice.contDiffAt
  have hinv := su2Inverse_contDiffAt G (hG.contDiffAt (hS.mem_nhds hp))
  exact (matrix_contDiffAt_mul_coordinates
    (matrix_contDiffAt_mul_coordinates hh' hbase) hinv).contDiffWithinAt

-- Differentiate the exact constant product and cancel the right factor.
-- This avoids differentiating a partial inverse in the ambient matrix ring.
private theorem right_derivative (v T : ℝ → SU2) (C : SU2) (A : Matrix2) (t : ℝ)
    (hprod : ∀ s, v s * T s = C)
    (hv : DifferentiableAt ℝ (fun s => (v s).val) t)
    (hT : HasDerivAt (fun s => (T s).val) (-(A * (T t).val)) t) :
    HasDerivAt (fun s => (v s).val) ((v t).val * A) t := by
  let D := deriv (fun s => (v s).val) t
  have hd : HasDerivAt (fun s => (v s).val) D t := hv.hasDerivAt
  have hconst : (fun s => (v s).val * (T s).val) = (fun _ : ℝ => C.val) := by
    funext s
    exact congrArg (fun z : SU2 => z.val) (hprod s)
  have hmul : HasDerivAt (fun s => (v s).val * (T s).val)
      (D * (T t).val + (v t).val * -(A * (T t).val)) t :=
    matrix_hasDerivAt_mul hd hT
  rw [hconst] at hmul
  have he := hmul.unique (hasDerivAt_const t C.val)
  rw [mul_neg, ← mul_assoc, ← sub_eq_add_neg] at he
  have hcancel : (T t).val * ((T t)⁻¹).val = 1 := by
    change (T t * (T t)⁻¹).val = _
    rw [mul_inv_cancel]
    rfl
  have he' : D = (v t).val * A := by
    have hh := congrArg (fun R : Matrix2 => R * ((T t)⁻¹).val) (sub_eq_zero.mp he)
    simpa only [mul_assoc, hcancel, mul_one] using hh
  rw [← he']
  exact hd

private theorem anchored_derivative (G : ℝ × E → SU2) (h : E → SU2)
    (φ : ℝ × E → Matrix2) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ (fun p => (anchored G t₀ h p).val) (Ioo a b ×ˢ U))
    (hG : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => (G (s, x)).val) (-(φ (t, x) * (G (t, x)).val)) t)
    (x : E) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => (anchored G t₀ h (s, x)).val)
      ((anchored G t₀ h (t, x)).val * φ (t, x)) t := by
  have hm : (t, x) ∈ Ioo a b ×ˢ U := ⟨ht, hx⟩
  have hs : ContDiff ℝ ∞ (fun s : ℝ => (s, x)) := contDiff_id.prodMk contDiff_const
  have hd : ContDiffAt ℝ ∞
      ((fun y : ℝ × E => (anchored G t₀ h y).val) ∘ (fun s : ℝ => (s, x))) t :=
    (hg.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds hm)).comp t hs.contDiffAt
  exact right_derivative (fun s => anchored G t₀ h (s, x)) (fun s => G (s, x))
    (h x * G (t₀, x)) (φ (t, x)) t (fun s => anchored_product G h t₀ s x)
    (hd.differentiableAt (by simp)) (hG x hx t ht)

private theorem first_integral {S : Set ℝ} (hS : IsOpen S) (hc : Convex ℝ S)
    (v T : ℝ → SU2) (A : ℝ → Matrix2)
    (hv : ∀ t ∈ S, HasDerivAt (fun s => (v s).val) ((v t).val * A t) t)
    (hT : ∀ t ∈ S, HasDerivAt (fun s => (T s).val) (-(A t * (T t).val)) t)
    {r t : ℝ} (hr : r ∈ S) (ht : t ∈ S) :
    v t * T t = v r * T r := by
  let F : ℝ → Matrix2 := fun s => (v s).val * (T s).val
  have hd (s : ℝ) (hs : s ∈ S) : HasDerivAt F 0 s := by
    have hmul := matrix_hasDerivAt_mul (hv s hs) (hT s hs)
    simpa only [F, mul_assoc, mul_neg, add_neg_cancel] using hmul
  have hf : DifferentiableOn ℝ F S :=
    fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hz : S.EqOn (deriv F) 0 := fun {_} hs => (hd _ hs).deriv
  apply Subtype.ext
  exact hS.is_const_of_deriv_eq_zero hc.isPreconnected hf hz ht hr

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem change_initial (G : ℝ × E → SU2) (h : E → SU2)
    (φ : ℝ × E → Matrix2) (ht₀ : t₀ ∈ Ioo a b)
    (hG : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => (G (s, x)).val) (-(φ (t, x) * (G (t, x)).val)) t)
    (x : E) (hx : x ∈ U) (v : ℝ → SU2)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt (fun s => (v s).val) ((v t).val * φ (t, x)) t)
    (t : ℝ) (ht : t ∈ Ioo a b) :
    v t * G (t, x) = v t₀ * G (t₀, x) ∧
    v t = v t₀ * (h x)⁻¹ * anchored G t₀ h (t, x) ∧
    (v t₀ = h x → v t = anchored G t₀ h (t, x)) := by
  have he := first_integral isOpen_Ioo (convex_Ioo a b) v
    (fun s => G (s, x)) (fun s => φ (s, x)) hv (hG x hx) ht₀ ht
  have hv' : v t = v t₀ * (h x)⁻¹ * anchored G t₀ h (t, x) := by
    apply mul_right_cancel (b := G (t, x))
    rw [he, mul_assoc (v t₀ * (h x)⁻¹), anchored_product]
    simp only [mul_assoc, inv_mul_cancel_left]
  refine ⟨he, hv', ?_⟩
  intro h0
  rw [hv', h0, mul_inv_cancel, one_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem left_translate (g : ℝ × E → SU2) (h : E → SU2)
    (φ : ℝ × E → Matrix2)
    (h0 : ∀ x ∈ U, g (t₀, x) = h x)
    (hg : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => (g (s, x)).val) ((g (t, x)).val * φ (t, x)) t)
    (x : E) (hx : x ∈ U) (k : SU2) (t : ℝ) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => (k * (h x)⁻¹ * g (s, x)).val)
      ((k * (h x)⁻¹ * g (t, x)).val * φ (t, x)) t ∧
    k * (h x)⁻¹ * g (t₀, x) = k := by
  constructor
  · let C := k * (h x)⁻¹
    have hd := matrix_hasDerivAt_mul (hasDerivAt_const t C.val) (hg x hx t ht)
    change HasDerivAt (fun s => C.val * (g (s, x)).val)
      (C.val * (g (t, x)).val * φ (t, x)) t
    simpa only [zero_mul, zero_add, mul_assoc] using hd
  · rw [h0 x hx, mul_assoc, inv_mul_cancel, mul_one]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem overlap (G g : ℝ × E → SU2) (φ : ℝ × E → Matrix2)
    (hG : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => (G (s, x)).val) (-(φ (t, x) * (G (t, x)).val)) t)
    (hg : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => (g (s, x)).val) ((g (t, x)).val * φ (t, x)) t)
    (x : E) (hx : x ∈ U) (c d : ℝ) (v : ℝ → SU2)
    (hv : ∀ t ∈ Ioo c d, HasDerivAt (fun s => (v s).val) ((v t).val * φ (t, x)) t)
    (r : ℝ) (hr : r ∈ Ioo a b ∩ Ioo c d) (he : v r = g (r, x))
    (t : ℝ) (ht : t ∈ Ioo a b ∩ Ioo c d) :
    v t = g (t, x) := by
  have ho : IsOpen (Ioo a b ∩ Ioo c d) := isOpen_Ioo.inter isOpen_Ioo
  have hc : Convex ℝ (Ioo a b ∩ Ioo c d) := (convex_Ioo a b).inter (convex_Ioo c d)
  have hv' : v t * G (t, x) = v r * G (r, x) :=
    first_integral ho hc v (fun s => G (s, x)) (fun s => φ (s, x))
      (fun s hs => hv s hs.2) (fun s hs => hG x hx s hs.1) hr ht
  have hg' : g (t, x) * G (t, x) = g (r, x) * G (r, x) :=
    first_integral ho hc (fun s => g (s, x)) (fun s => G (s, x)) (fun s => φ (s, x))
      (fun s hs => hg x hx s hs.1) (fun s hs => hG x hx s hs.1) hr ht
  rw [he] at hv'
  exact mul_right_cancel (hv'.trans hg'.symm)

theorem the_actual_temporal_gauge_starts_at_the_selected_unitary_slice :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (V : Set ℝ) (a b : ℝ) (φ : ℝ × E → Matrix2),
    IsOpen U → IsOpen V → a < b → Icc a b ⊆ V →
    ContDiffOn ℝ ∞ φ (V ×ˢ U) → (∀ p ∈ V ×ˢ U, φ p ∈ su2) →
    ∀ (t₀ : ℝ), t₀ ∈ Ioo a b → ∀ (h : E → SU2),
      ContDiffOn ℝ ∞ (fun x => (h x).val) U →
      ∃ (G g : ℝ × E → SU2),
        (∀ p, g p = h p.2 * G (t₀, p.2) * (G p)⁻¹) ∧
        ContDiffOn ℝ ∞ (fun p => (g p).val) (Ioo a b ×ˢ U) ∧
        (∀ x ∈ U, g (t₀, x) = h x) ∧
        (∀ x ∈ U, ∀ t ∈ Ioo a b,
          HasDerivAt (fun s => (g (s, x)).val) ((g (t, x)).val * φ (t, x)) t) ∧
        (∀ x ∈ U, ∀ v : ℝ → SU2,
          (∀ t ∈ Ioo a b, HasDerivAt (fun s => (v s).val) ((v t).val * φ (t, x)) t) →
          ∀ t ∈ Ioo a b, v t * G (t, x) = v t₀ * G (t₀, x) ∧
            v t = v t₀ * (h x)⁻¹ * g (t, x) ∧
            (v t₀ = h x → v t = g (t, x))) ∧
        (∀ x ∈ U, ∀ k : SU2, ∀ t ∈ Ioo a b,
          HasDerivAt (fun s => (k * (h x)⁻¹ * g (s, x)).val)
            ((k * (h x)⁻¹ * g (t, x)).val * φ (t, x)) t ∧
          k * (h x)⁻¹ * g (t₀, x) = k) ∧
        ∀ x ∈ U, ∀ (c d : ℝ) (v : ℝ → SU2),
          (∀ t ∈ Ioo c d, HasDerivAt (fun s => (v s).val) ((v t).val * φ (t, x)) t) →
          ∀ r ∈ Ioo a b ∩ Ioo c d, v r = g (r, x) →
          ∀ t ∈ Ioo a b ∩ Ioo c d, v t = g (t, x) := by
  intro E _ _ U V a b φ hU hV hab hVab hφ hsu t₀ ht₀ h hh
  obtain ⟨P, hP, _, _, G, _, _, _, hG, hdG⟩ :=
    one_rescaled_transport_solves_the_actual_smooth_temporal_equation
      E U V a b φ hU hV hab hVab hφ hsu
  let g := anchored G t₀ h
  have hg : ContDiffOn ℝ ∞ (fun p => (g p).val) (Ioo a b ×ˢ U) :=
    anchored_smooth G h hU ht₀ hG hh
  have h0 : ∀ x ∈ U, g (t₀, x) = h x := fun x _ => anchored_initial G h t₀ x
  have hdg : ∀ x ∈ U, ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => (g (s, x)).val) ((g (t, x)).val * φ (t, x)) t :=
    anchored_derivative G h φ hU hg hdG
  exact ⟨G, g, fun _ => rfl, hg, h0, hdg, change_initial G h φ ht₀ hdG,
    left_translate g h φ h0 hdg, overlap G g φ hdG hdg⟩

private theorem checkedExpected :
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (V : Set ℝ) (a b : ℝ) (φ : ℝ × E → Matrix2),
    IsOpen U → IsOpen V → a < b → Icc a b ⊆ V →
    ContDiffOn ℝ ∞ φ (V ×ˢ U) → (∀ p ∈ V ×ˢ U, φ p ∈ su2) →
    ∀ (t₀ : ℝ), t₀ ∈ Ioo a b → ∀ (h : E → SU2),
      ContDiffOn ℝ ∞ (fun x => (h x).val) U →
      ∃ (G g : ℝ × E → SU2),
        (∀ p, g p = h p.2 * G (t₀, p.2) * (G p)⁻¹) ∧
        ContDiffOn ℝ ∞ (fun p => (g p).val) (Ioo a b ×ˢ U) ∧
        (∀ x ∈ U, g (t₀, x) = h x) ∧
        (∀ x ∈ U, ∀ t ∈ Ioo a b,
          HasDerivAt (fun s => (g (s, x)).val) ((g (t, x)).val * φ (t, x)) t) ∧
        (∀ x ∈ U, ∀ v : ℝ → SU2,
          (∀ t ∈ Ioo a b, HasDerivAt (fun s => (v s).val) ((v t).val * φ (t, x)) t) →
          ∀ t ∈ Ioo a b, v t * G (t, x) = v t₀ * G (t₀, x) ∧
            v t = v t₀ * (h x)⁻¹ * g (t, x) ∧
            (v t₀ = h x → v t = g (t, x))) ∧
        (∀ x ∈ U, ∀ k : SU2, ∀ t ∈ Ioo a b,
          HasDerivAt (fun s => (k * (h x)⁻¹ * g (s, x)).val)
            ((k * (h x)⁻¹ * g (t, x)).val * φ (t, x)) t ∧
          k * (h x)⁻¹ * g (t₀, x) = k) ∧
        ∀ x ∈ U, ∀ (c d : ℝ) (v : ℝ → SU2),
          (∀ t ∈ Ioo c d, HasDerivAt (fun s => (v s).val) ((v t).val * φ (t, x)) t) →
          ∀ r ∈ Ioo a b ∩ Ioo c d, v r = g (r, x) →
          ∀ t ∈ Ioo a b ∩ Ioo c d, v t = g (t, x) := the_actual_temporal_gauge_starts_at_the_selected_unitary_slice.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualTemporalGaugeStartsAtTheSelectedUnitarySlice
