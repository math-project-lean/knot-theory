import KnotHolonomy.ProofExecution20261113.OriginalRadialCurlPairsWithTheProperSourceMeasure
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ContDiff MeasureTheory
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalRadialCurlPairsWithTheProperSourceMeasure
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialProductSplitsOverBorelCorePieces

universe u

private theorem sum_pieces {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (C : ℕ → Set X) (hm : ∀ n, MeasurableSet (C n)) (hd : Pairwise (Disjoint on C))
    (hc : (⋃ n, C n) = univ) (D : Set ℂ) (hD : MeasurableSet D)
    (F : X × ℂ → ℝ) (hF : Integrable F (μ.prod (volume.restrict D))) :
    let μ₀ := μ.prod (volume : Measure ℂ)
    (∀ n, IntegrableOn F (C n ×ˢ D) μ₀) ∧
    HasSum (fun n => ∫ x in C n ×ˢ D, F x ∂μ₀) (∫ x, F x ∂μ.prod (volume.restrict D)) ∧
    (∫ x, F x ∂μ.prod (volume.restrict D)) = ∑' n, ∫ x in C n ×ˢ D, F x ∂μ₀ := by
  intro μ₀
  let B := fun n => C n ×ˢ D
  have he : μ₀.restrict (⋃ n, B n) = μ.prod (volume.restrict D) := by
    unfold μ₀ B
    rw [← Set.iUnion_prod_const,hc,← Measure.prod_restrict,Measure.restrict_univ]
  have hi : IntegrableOn F (⋃ n, B n) μ₀ := by
    rw [IntegrableOn,he]
    exact hF
  have hd' : Pairwise (Disjoint on B) :=
    fun _ _ h => Set.disjoint_prod.mpr (Or.inl (hd h))
  have hs := hasSum_integral_iUnion (fun n => (hm n).prod hD) hd' hi
  rw [he] at hs
  exact ⟨fun n => hi.mono_set (subset_iUnion B n),hs,hs.tsum_eq.symm⟩

theorem the_actual_radial_product_splits_over_borel_core_pieces :
  ∀ {K : Representative} (d : ImmersedDisk K) (U : ℕ → Set (PuncturedSource d)),
    (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
    let C := disjointed U
    let μ := properSourceAreaMeasure d
    let D := Metric.closedBall (0 : ℂ) 1
    let ν := (volume : Measure ℂ).restrict D
    let μ₀ := μ.prod (volume : Measure ℂ)
    (∀ n, MeasurableSet (C n) ∧ C n ⊆ U n) ∧
    Pairwise (Disjoint on C) ∧ (⋃ n, C n) = univ ∧
    (∀ F : PuncturedSource d × ℂ → ℝ, Integrable F (μ.prod ν) →
      (∀ n, IntegrableOn F (C n ×ˢ D) μ₀) ∧
      HasSum (fun n => ∫ x in C n ×ˢ D, F x ∂μ₀) (∫ x, F x ∂μ.prod ν) ∧
      (∫ x, F x ∂μ.prod ν) = ∑' n, ∫ x in C n ×ˢ D, F x ∂μ₀) ∧
    ∀ (f : PuncturedSource d → ℝ) (omega : ℝ) (ψ : ℝ → ℝ) (R : ℝ),
      Integrable f μ → ContDiff ℝ ∞ ψ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 0) →
      0 < R → ψ R = 1 →
      let k := fun z : ℂ => R ^ 2 * (deriv ψ (R * ‖z‖) / (R * ‖z‖))
      let F := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
      Integrable F (μ.prod ν) ∧
      ∀ O : ℕ → PuncturedSource d → ℂ ≃ₗᵢ[ℝ] ℂ,
        let T := fun (n : ℕ) (x : PuncturedSource d × ℂ) => F (x.1,O n x.1 x.2)
        (∀ n, T n = F ∧ IntegrableOn (T n) (C n ×ˢ D) μ₀ ∧
          (∫ x in C n ×ˢ D, T n x ∂μ₀) = ∫ x in C n ×ˢ D, F x ∂μ₀) ∧
        HasSum (fun n => ∫ x in C n ×ˢ D, T n x ∂μ₀) (∫ x, F x ∂μ.prod ν) ∧
        (∑' n, ∫ x in C n ×ˢ D, T n x ∂μ₀) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) := by
  intro K d U ho hc C μ D ν μ₀
  have : SigmaFinite μ := by
    apply SigmaFinite.of_map μ
      (measurable_subtype_coe.aemeasurable : AEMeasurable (Subtype.val : PuncturedSource d → E2) μ)
    rw [show μ = properSourceAreaMeasure d from rfl,
      actual_current_source_measure_pushes_to_its_literal_punctured_plane d]
    infer_instance
  have hm : ∀ n, MeasurableSet (C n) := MeasurableSet.disjointed (fun n => (ho n).measurableSet)
  have hd : Pairwise (Disjoint on C) := disjoint_disjointed U
  have hu : (⋃ n, C n) = univ := iUnion_disjointed.trans hc
  have H := sum_pieces μ C hm hd hu D measurableSet_closedBall
  refine ⟨fun n => ⟨hm n,disjointed_subset U n⟩,hd,hu,H,?_⟩
  intro f omega ψ R hf hψ hzero hR htop k F
  obtain ⟨_,hrot,_,hF,hval,_⟩ :=
    the_radial_curl_pairs_with_the_actual_proper_source_measure d f omega ψ R hf hψ hzero hR htop
  refine ⟨hF,?_⟩
  intro O T
  have ht (n : ℕ) : T n = F := funext fun x => hrot (O n) x.1 x.2
  obtain ⟨hi,hs,he⟩ := H F hF
  refine ⟨?_,?_,?_⟩
  · intro n
    rw [ht n]
    exact ⟨rfl,hi n,rfl⟩
  · simp_rw [ht]
    exact hs
  · simp_rw [ht]
    exact he.symm.trans hval

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (U : ℕ → Set (PuncturedSource d)),
    (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
    let C := disjointed U
    let μ := properSourceAreaMeasure d
    let D := Metric.closedBall (0 : ℂ) 1
    let ν := (volume : Measure ℂ).restrict D
    let μ₀ := μ.prod (volume : Measure ℂ)
    (∀ n, MeasurableSet (C n) ∧ C n ⊆ U n) ∧
    Pairwise (Disjoint on C) ∧ (⋃ n, C n) = univ ∧
    (∀ F : PuncturedSource d × ℂ → ℝ, Integrable F (μ.prod ν) →
      (∀ n, IntegrableOn F (C n ×ˢ D) μ₀) ∧
      HasSum (fun n => ∫ x in C n ×ˢ D, F x ∂μ₀) (∫ x, F x ∂μ.prod ν) ∧
      (∫ x, F x ∂μ.prod ν) = ∑' n, ∫ x in C n ×ˢ D, F x ∂μ₀) ∧
    ∀ (f : PuncturedSource d → ℝ) (omega : ℝ) (ψ : ℝ → ℝ) (R : ℝ),
      Integrable f μ → ContDiff ℝ ∞ ψ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 0) →
      0 < R → ψ R = 1 →
      let k := fun z : ℂ => R ^ 2 * (deriv ψ (R * ‖z‖) / (R * ‖z‖))
      let F := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
      Integrable F (μ.prod ν) ∧
      ∀ O : ℕ → PuncturedSource d → ℂ ≃ₗᵢ[ℝ] ℂ,
        let T := fun (n : ℕ) (x : PuncturedSource d × ℂ) => F (x.1,O n x.1 x.2)
        (∀ n, T n = F ∧ IntegrableOn (T n) (C n ×ˢ D) μ₀ ∧
          (∫ x in C n ×ˢ D, T n x ∂μ₀) = ∫ x in C n ×ˢ D, F x ∂μ₀) ∧
        HasSum (fun n => ∫ x in C n ×ˢ D, T n x ∂μ₀) (∫ x, F x ∂μ.prod ν) ∧
        (∑' n, ∫ x in C n ×ˢ D, T n x ∂μ₀) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) := the_actual_radial_product_splits_over_borel_core_pieces

end KnotHolonomy.ProofExecution20261113.OriginalRadialProductSplitsOverBorelCorePieces
