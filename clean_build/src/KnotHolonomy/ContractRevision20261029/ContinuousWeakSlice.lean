import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Restriction of a continuous tangential weak residual to every normal
slice, including the codimension-two axis.

The compact support is in the tangential test variable. No derivative in
the normal variable is taken. A product test, Fubini, and continuity give
the result at every slice rather than merely almost every slice.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261029.ContinuousWeakSlice

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Local form suited to an actual normal-cover chart. Only continuity on
the open normal region is used. The tangential test already vanishes
outside a fixed compact set. Thus the values used outside the chart do
not become additional regularity assumptions.
-/
theorem integral_slice_eq_zero_of_local_product_tests
    {n m : ℕ} (V : Set (Coordinates n)) (hV : IsOpen V)
    (R : Coordinates n → Coordinates m → ℝ)
    (hR : ContinuousOn (Function.uncurry R) (V ×ˢ univ))
    (K : Set (Coordinates m)) (hK : IsCompact K)
    (hsupport : ∀ z ∈ V, ∀ t, t ∉ K → R z t = 0)
    (hweak : ∀ ψ : Coordinates n → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      (∫ p : Coordinates n × Coordinates m, ψ p.1 * R p.1 p.2) = 0)
    (z : Coordinates n) (hz : z ∈ V) :
    (∫ t : Coordinates m, R z t) = 0 := by
  let T : Coordinates n → ℝ := fun z => ∫ t, R z t
  have hT : ContinuousOn T V := by
    exact continuousOn_integral_of_compact_support hK hR
      (fun z t hz ht => hsupport z hz t ht)
  have hae : ∀ᵐ z ∂volume, z ∈ V → T z = 0 := by
    apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hT.locallyIntegrableOn hV.measurableSet)
    intro ψ hψ hψsupport hψV
    let P : Set (Coordinates n × Coordinates m) := tsupport ψ ×ˢ K
    have hP : IsCompact P := hψsupport.isCompact.prod hK
    have hpR : ContinuousOn (fun p : Coordinates n × Coordinates m =>
        ψ p.1 * R p.1 p.2) P := by
      apply ((hψ.continuous.comp continuous_fst).continuousOn).mul
      exact hR.mono (fun p hp => ⟨hψV hp.1, mem_univ _⟩)
    have hint : Integrable
        (fun p : Coordinates n × Coordinates m => ψ p.1 * R p.1 p.2) := by
      apply (hpR.integrableOn_compact hP).integrable_of_forall_notMem_eq_zero
      intro p hp
      by_cases hfirst : p.1 ∈ tsupport ψ
      · have hsecond : p.2 ∉ K := fun h => hp ⟨hfirst, h⟩
        rw [hsupport p.1 (hψV hfirst) p.2 hsecond, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hfirst, zero_mul]
    have h := hweak ψ hψ hψsupport hψV
    rw [Measure.volume_eq_prod] at hint h
    rw [integral_prod _ hint] at h
    simpa only [T, smul_eq_mul, integral_const_mul] using h
  have haer : T =ᵐ[volume.restrict V] (fun _ => 0) :=
    (ae_restrict_iff' hV.measurableSet).mpr hae
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq haer hV hT continuousOn_const hz

/-- Product weak tests determine a continuous tangential integral at
every normal point. The zero slice is not assigned arbitrary null-set
values: it is obtained from the same continuous coefficient field.
-/
theorem integral_slice_eq_zero_of_product_tests
    {n m : ℕ} (R : Coordinates n → Coordinates m → ℝ)
    (hR : Continuous (Function.uncurry R))
    (K : Set (Coordinates m)) (hK : IsCompact K)
    (hsupport : ∀ z t, t ∉ K → R z t = 0)
    (hweak : ∀ ψ : Coordinates n → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ p : Coordinates n × Coordinates m, ψ p.1 * R p.1 p.2) = 0)
    (z : Coordinates n) :
    (∫ t : Coordinates m, R z t) = 0 := by
  let T : Coordinates n → ℝ := fun z => ∫ t, R z t
  have hT : Continuous T := by
    have heq : T = fun z => ∫ t in K, R z t := by
      funext z
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hsupport z)).symm
    rw [heq]
    exact continuous_parametric_integral_of_continuous hR hK
  have hae : ∀ᵐ z ∂volume, T z = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hT.locallyIntegrable
    intro ψ hψ hψsupport
    have hcompact : HasCompactSupport
        (fun p : Coordinates n × Coordinates m => ψ p.1 * R p.1 p.2) := by
      apply HasCompactSupport.intro (hψsupport.isCompact.prod hK)
      intro p hp
      by_cases hfirst : p.1 ∈ tsupport ψ
      · have hsecond : p.2 ∉ K := fun h => hp ⟨hfirst, h⟩
        rw [hsupport p.1 p.2 hsecond, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hfirst, zero_mul]
    have hint : Integrable
        (fun p : Coordinates n × Coordinates m => ψ p.1 * R p.1 p.2) :=
      ((hψ.continuous.comp continuous_fst).mul hR).integrable_of_hasCompactSupport hcompact
    have h := hweak ψ hψ hψsupport
    rw [Measure.volume_eq_prod] at hint h
    rw [integral_prod _ hint] at h
    simpa only [T, smul_eq_mul, integral_const_mul] using h
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hae hT continuous_const) z

#print axioms integral_slice_eq_zero_of_product_tests
#print axioms integral_slice_eq_zero_of_local_product_tests

end KnotHolonomy.ContractRevision20261029.ContinuousWeakSlice
end
