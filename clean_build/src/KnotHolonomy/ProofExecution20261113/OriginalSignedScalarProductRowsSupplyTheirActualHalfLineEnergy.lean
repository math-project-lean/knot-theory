import KnotHolonomy.ProofExecution20261113.OriginalSignedScalarCylinderHasItsActualSquareIntegrableTailEnergy
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology InnerProductSpace ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedScalarProductRowsSupplyTheirActualHalfLineEnergy

universe u

def ExpectedWholeB2479 : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] (νY : Measure Y) [SFinite νY],
    let H := Lp (EuclideanSpace ℝ (Fin 3)) 2 νY
    let L := Lp ℝ 2 νY
    ∀ (a aDt R RDt : ℝ → H) (div : ℝ → L) (entry gap : ℝ), 0 < gap →
      (∀ t, HasDerivAt a (aDt t) t) → (∀ t, HasDerivAt R (RDt t) t) →
      Continuous aDt → Continuous div →
      (∀ t ∈ Ici entry, ⟪a t, RDt t⟫_ℝ = ⟪aDt t, R t⟫_ℝ) →
      (∀ t ∈ Ioi entry, gap * ‖a t‖ ^ 2 ≤ ‖R t‖ ^ 2 + ‖div t‖ ^ 2) →
      let W := Ioi entry
      let E := EuclideanSpace ℝ (Fin 3)
      let μ := ((volume : Measure ℝ).restrict W).prod νY
      ∀ (x xDt y : ℝ × Y → E) (z : ℝ × Y → ℝ) (σ : ℝ),
        |σ| = 1 →
        (∀ t ∈ W,
          (fun q : Y => a t q) =ᵐ[νY] fun q => x (t,q)) →
        (∀ t ∈ W,
          (fun q : Y => aDt t q) =ᵐ[νY] fun q => xDt (t,q)) →
        (∀ t ∈ W,
          (fun q : Y => R t q) =ᵐ[νY] fun q => σ • y (t,q)) →
        (∀ t ∈ W,
          (fun q : Y => div t q) =ᵐ[νY] fun q => z (t,q)) →
        MemLp x 2 μ → MemLp xDt 2 μ → MemLp y 2 μ → MemLp z 2 μ →
      let trace := fun t => ⟪a t, R t⟫_ℝ
      let cross := fun t => ⟪aDt t, R t⟫_ℝ
      let e := fun t => 2 * ‖a t‖ ^ 2
      let q := fun t => ‖aDt t - R t‖ ^ 2 + ‖div t‖ ^ 2
      let spatialPlusTime := fun t => ‖aDt t‖ ^ 2 + ‖R t‖ ^ 2 + ‖div t‖ ^ 2
      IntegrableOn (fun t => ‖a t‖ ^ 2) W ∧
      IntegrableOn (fun t => ‖aDt t‖ ^ 2) W ∧
      IntegrableOn (fun t => ‖R t‖ ^ 2) W ∧
      IntegrableOn (fun t => ‖div t‖ ^ 2) W ∧
      (∫ t in W, ‖a t‖ ^ 2) = (∫ p, ‖x p‖ ^ 2 ∂μ) ∧
      (∫ t in W, ‖aDt t‖ ^ 2) = (∫ p, ‖xDt p‖ ^ 2 ∂μ) ∧
      (∫ t in W, ‖R t‖ ^ 2) = (∫ p, ‖y p‖ ^ 2 ∂μ) ∧
      (∫ t in W, ‖div t‖ ^ 2) = (∫ p, ‖z p‖ ^ 2 ∂μ) ∧
      IntegrableOn trace W ∧ IntegrableOn cross W ∧
      IntegrableOn e W ∧ IntegrableOn q W ∧ IntegrableOn spatialPlusTime W ∧
      Tendsto trace atTop (𝓝 0) ∧ (∫ t in W, cross t) = -(trace entry) / 2 ∧
      (∫ t in W, q t) = (∫ t in W, spatialPlusTime t) + trace entry ∧
      (gap / 2) * (∫ t in W, e t) ≤ (∫ t in W, q t) - trace entry ∧
      (trace entry = 0 →
        (∫ t in W, cross t) = 0 ∧
        (∫ t in W, q t) = (∫ t in W, spatialPlusTime t) ∧
        (gap / 2) * (∫ t in W, e t) ≤ ∫ t in W, q t)

private theorem half_line_sq_norm_product_row {Y F : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {νY : Measure Y} [SFinite νY]
    {entry : ℝ} {v : ℝ → Lp F 2 νY} {f : ℝ × Y → F}
    (hf : MemLp f 2 (((volume : Measure ℝ).restrict (Ioi entry)).prod νY))
    (hSlice : ∀ t ∈ Ioi entry,
      (fun q => ‖v t q‖ ^ 2) =ᵐ[νY] fun q => ‖f (t, q)‖ ^ 2) :
    IntegrableOn (fun t => ‖v t‖ ^ 2) (Ioi entry) ∧
      (∫ t in Ioi entry, ‖v t‖ ^ 2) =
        (∫ p, ‖f p‖ ^ 2 ∂((volume : Measure ℝ).restrict (Ioi entry)).prod νY) := by
  let μT := (volume : Measure ℝ).restrict (Ioi entry)
  have hProduct : Integrable (fun p => ‖f p‖ ^ 2) (μT.prod νY) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hIteratedNorm :
      Integrable (fun t => ∫ q, ‖(‖f (t, q)‖ ^ 2 : ℝ)‖ ∂νY) μT :=
    ((integrable_prod_iff hProduct.aestronglyMeasurable).mp hProduct).2
  have hIterated : Integrable (fun t => ∫ q, ‖f (t, q)‖ ^ 2 ∂νY) μT := by
    have hSqNorm (t : ℝ) (q : Y) : ‖(‖f (t, q)‖ ^ 2 : ℝ)‖ = ‖f (t, q)‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [hSqNorm] using hIteratedNorm
  have hRead : (fun t => ‖v t‖ ^ 2) =ᵐ[μT] fun t => ∫ q, ‖f (t, q)‖ ^ 2 ∂νY := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioi entry) measurableSet_Ioi] with t ht
    calc
      ‖v t‖ ^ 2 = ⟪v t, v t⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ∫ q, ⟪v t q, v t q⟫_ℝ ∂νY := L2.inner_def _ _
      _ = ∫ q, ‖f (t, q)‖ ^ 2 ∂νY := by
        apply integral_congr_ae
        filter_upwards [hSlice t ht] with q hq
        exact (real_inner_self_eq_norm_sq _).trans hq
  exact ⟨hIterated.congr hRead.symm,
    (integral_congr_ae hRead).trans (integral_prod _ hProduct).symm⟩

/-- The actual product rows supply the signed cylinder's square-integrable half-line energy. -/
theorem the_same_signed_scalar_product_rows_supply_their_actual_half_line_energy :
    ExpectedWholeB2479.{u} := by
  intro Y instY νY instSFinite H L a aDt R RDt div entry gap hgap ha hR haDt hDiv
    hGreen hGap W E μ x xDt y z σ hσ hSliceA hSliceADt hSliceR hSliceDiv
    hProductA hProductADt hProductR hProductDiv trace cross e q spatialPlusTime
  have hRowA := half_line_sq_norm_product_row (v := a) hProductA fun t ht =>
    (hSliceA t ht).mono fun _ hq => congrArg (fun v : E => ‖v‖ ^ 2) hq
  have hRowADt := half_line_sq_norm_product_row (v := aDt) hProductADt fun t ht =>
    (hSliceADt t ht).mono fun _ hq => congrArg (fun v : E => ‖v‖ ^ 2) hq
  have hRowR := half_line_sq_norm_product_row (v := R) hProductR fun t ht =>
    (hSliceR t ht).mono fun q hq => by
      change R t q = σ • y (t, q) at hq
      change ‖R t q‖ ^ 2 = ‖y (t, q)‖ ^ 2
      rw [hq, norm_smul, Real.norm_eq_abs, hσ, one_mul]
  have hRowDiv := half_line_sq_norm_product_row (v := div) hProductDiv fun t ht =>
    (hSliceDiv t ht).mono fun _ hq => congrArg (fun v : ℝ => ‖v‖ ^ 2) hq
  exact ⟨hRowA.1, hRowADt.1, hRowR.1, hRowDiv.1,
    hRowA.2, hRowADt.2, hRowR.2, hRowDiv.2,
    @KnotHolonomy.ProofExecution20261113.OriginalSignedScalarCylinderHasItsActualSquareIntegrableTailEnergy.the_same_signed_scalar_cylinder_has_its_actual_square_integrable_tail_energy
      Y instY νY a aDt R RDt div entry gap hgap ha hR haDt hDiv hGreen hGap
      hRowA.1 hRowADt.1 hRowR.1 hRowDiv.1⟩



end KnotHolonomy.ProofExecution20261113.OriginalSignedScalarProductRowsSupplyTheirActualHalfLineEnergy
