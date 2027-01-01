import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Physical finite-cover pairing descent.  The function is constructed on
the actual quotient; its continuity, compact support, integrability and
normalized-measure integral are consequences of the upstairs pairing.
No norm, compact embedding or desired estimate is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false

open Set Function MeasureTheory Topology
open scoped ENNReal

namespace P053.PhysicalQuotientPairing
universe u v w
variable {X : Type u} {Y : Type v} {E : Type w}

def descend (π : X → Y) (hπ : Surjective π) (f : X → E) : Y → E :=
  fun y => f (Function.surjInv hπ y)

theorem descend_readback (π : X → Y) (hπ : Surjective π) (f : X → E)
    (hinv : ∀ a b, π a = π b → f a = f b) (x : X) :
    descend π hπ f (π x) = f x := by
  exact hinv _ x (Function.rightInverse_surjInv hπ (π x))

theorem descend_unique (π : X → Y) (hπ : Surjective π) (f : X → E)
    (hinv : ∀ a b, π a = π b → f a = f b) (g : Y → E)
    (hread : ∀ x, g (π x) = f x) : g = descend π hπ f := by
  funext y
  obtain ⟨x, rfl⟩ := hπ y
  exact (hread x).trans (descend_readback π hπ f hinv x).symm

theorem continuous_descend [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace E] (π : X → Y) (hπ : IsQuotientMap π) (f : X → E)
    (hinv : ∀ a b, π a = π b → f a = f b) (hf : Continuous f) :
    Continuous (descend π hπ.surjective f) := by
  apply hπ.continuous_iff.mpr
  have he : descend π hπ.surjective f ∘ π = f :=
    funext (descend_readback π hπ.surjective f hinv)
  rw [he]
  exact hf

theorem support_descend [Zero E] (π : X → Y) (hπ : Surjective π) (f : X → E)
    (hinv : ∀ a b, π a = π b → f a = f b) :
    Function.support (descend π hπ f) = π '' Function.support f := by
  ext y
  obtain ⟨x, rfl⟩ := hπ y
  constructor
  · intro hx
    exact ⟨x, by simpa only [Function.mem_support, descend_readback π hπ f hinv] using hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    change descend π hπ f (π x) ≠ 0
    rw [descend_readback π hπ f hinv, ← hinv z x hzx]
    exact hz

theorem hasCompactSupport_descend [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Zero E] (π : X → Y) (hπ : IsQuotientMap π) (f : X → E)
    (hinv : ∀ a b, π a = π b → f a = f b) (hf : HasCompactSupport f) :
    HasCompactSupport (descend π hπ.surjective f) := by
  have hi : IsCompact (π '' tsupport f) := hf.image hπ.continuous
  apply hi.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hi.isClosed
  rw [support_descend π hπ.surjective f hinv]
  exact image_mono subset_closure

section Measure
variable [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

def normalizedMeasure (π : X → Y) (μ : Measure X) (c : ℝ≥0∞) : Measure Y :=
  c • Measure.map π μ

theorem integrable_descend (π : X → Y) (hπ : IsQuotientMap π)
    (μ : Measure X) (f : X → ℝ)
    (hinv : ∀ a b, π a = π b → f a = f b) (hf : Continuous f)
    (hi : Integrable f μ) :
    Integrable (descend π hπ.surjective f) (Measure.map π μ) := by
  have hg := continuous_descend π hπ f hinv hf
  apply (integrable_map_measure hg.aestronglyMeasurable hπ.continuous.measurable.aemeasurable).mpr
  have he : descend π hπ.surjective f ∘ π = f :=
    funext (descend_readback π hπ.surjective f hinv)
  rw [he]
  exact hi

theorem integrable_normalized_descend (π : X → Y) (hπ : IsQuotientMap π)
    (μ : Measure X) (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : X → ℝ)
    (hinv : ∀ a b, π a = π b → f a = f b) (hf : Continuous f)
    (hi : Integrable f μ) :
    Integrable (descend π hπ.surjective f) (normalizedMeasure π μ c) :=
  (integrable_descend π hπ μ f hinv hf hi).smul_measure hc

theorem integral_normalized_descend (π : X → Y) (hπ : IsQuotientMap π)
    (μ : Measure X) (c : ℝ≥0∞) (f : X → ℝ)
    (hinv : ∀ a b, π a = π b → f a = f b) (hf : Continuous f) :
    (∫ y, descend π hπ.surjective f y ∂normalizedMeasure π μ c) =
      c.toReal * ∫ x, f x ∂μ := by
  rw [normalizedMeasure, integral_smul_measure,
    integral_map hπ.continuous.measurable.aemeasurable
      (continuous_descend π hπ f hinv hf).aestronglyMeasurable]
  simp only [descend_readback π hπ.surjective f hinv, smul_eq_mul]

theorem integral_normalized_cover (π : X → Y) (hπ : IsQuotientMap π)
    (μ : Measure X) (n : ℕ) (f : X → ℝ)
    (hinv : ∀ a b, π a = π b → f a = f b) (hf : Continuous f) :
    (∫ y, descend π hπ.surjective f y ∂normalizedMeasure π μ (n : ℝ≥0∞)⁻¹) =
      (n : ℝ)⁻¹ * ∫ x, f x ∂μ := by
  rw [integral_normalized_descend π hπ μ (n : ℝ≥0∞)⁻¹ f hinv hf]
  simp

end Measure
end P053.PhysicalQuotientPairing

#print axioms P053.PhysicalQuotientPairing.continuous_descend
#print axioms P053.PhysicalQuotientPairing.hasCompactSupport_descend
#print axioms P053.PhysicalQuotientPairing.integral_normalized_cover
