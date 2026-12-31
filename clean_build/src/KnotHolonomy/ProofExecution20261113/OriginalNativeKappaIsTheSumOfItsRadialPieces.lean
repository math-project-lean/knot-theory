import KnotHolonomy.ProofExecution20261113.OriginalRadialProductSplitsOverBorelCorePieces
import KnotHolonomy.ProofExecution20261113.OriginalRadialCurlPairsWithTheProperSourceMeasure
import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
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
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalRadialProductSplitsOverBorelCorePieces
open KnotHolonomy.ProofExecution20261113.OriginalRadialCurlPairsWithTheProperSourceMeasure
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeKappaIsTheSumOfItsRadialPieces

universe u

theorem the_actual_native_kappa_is_the_sum_of_its_radial_pieces :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (ψ : ASDGeometry.Complement S.completion → ℝ)
      (W : Set (ASDGeometry.Complement S.completion))
      (Wn : ℕ → Set (ASDGeometry.Complement S.completion))
      (U : ℕ → Set (PuncturedSource d)) (f : PuncturedSource d → ℝ)
      (ψ₀ : ℝ → ℝ) (R P : ℝ),
    let X := ASDGeometry.Complement S.completion
    letI : MeasurableSpace X := borel X
    let j := nativeRelativeDerivativeDensity S A B ψ
    let κ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
    let C := disjointed U
    let μ := properSourceAreaMeasure d
    let D := Metric.closedBall (0 : ℂ) 1
    let δ := (volume : Measure ℂ).restrict D
    let μ₀ := μ.prod (volume : Measure ℂ)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
    Integrable f μ → ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) →
    0 < R → ψ₀ R = 1 → (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P →
    (∀ n, MeasurableSet (Wn n)) → Pairwise (AEDisjoint S.measure on Wn) →
    (⋃ n, Wn n) =ᵐ[S.measure] W → IntegrableOn j W S.measure →
    κ = -(∫ p in W, j p ∂S.measure) →
    (∀ n, (∫ p in Wn n, j p ∂S.measure) = ∫ x in C n ×ˢ D, F x ∂μ₀) →
    HasSum (fun n => ∫ p in Wn n, j p ∂S.measure) (∫ p in W, j p ∂S.measure) ∧
    (∫ p in W, j p ∂S.measure) = (∫ x, F x ∂μ.prod δ) ∧
    (∫ p in W, j p ∂S.measure) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
    κ = 4 * P * omega ^ 2 := by
  intro K d ν omega S A B ψ W Wn U f ψ₀ R P X j κ C μ D δ μ₀ k F
    ho hc hf hψ hzero hR htop hflux hm hd hu hi hκ he
  let : MeasurableSpace X := borel X
  obtain ⟨_,_,_,hpieces,_⟩ := the_actual_radial_product_splits_over_borel_core_pieces d U ho hc
  obtain ⟨_,_,_,hF,hval,hneg⟩ :=
    the_radial_curl_pairs_with_the_actual_proper_source_measure d f omega ψ₀ R hf hψ hzero hR htop
  have hsum := hasSum_integral_iUnion_ae (fun n => (hm n).nullMeasurableSet) hd
    ((integrableOn_congr_set_ae hu).mpr hi)
  rw [setIntegral_congr_set hu] at hsum
  have htarget := (hpieces F hF).2.1
  have heq : (∫ p in W, j p ∂S.measure) = ∫ x, F x ∂μ.prod δ := by
    apply hsum.unique
    rw [funext he]
    exact htarget
  refine ⟨hsum,heq,heq.trans hval,?_⟩
  exact hκ.trans ((congrArg Neg.neg heq).trans (hneg P hflux))

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (ψ : ASDGeometry.Complement S.completion → ℝ)
      (W : Set (ASDGeometry.Complement S.completion))
      (Wn : ℕ → Set (ASDGeometry.Complement S.completion))
      (U : ℕ → Set (PuncturedSource d)) (f : PuncturedSource d → ℝ)
      (ψ₀ : ℝ → ℝ) (R P : ℝ),
    let X := ASDGeometry.Complement S.completion
    letI : MeasurableSpace X := borel X
    let j := nativeRelativeDerivativeDensity S A B ψ
    let κ := ASDConfiguration.kappa S.bundle S.metricData.metric S.measure A
    let C := disjointed U
    let μ := properSourceAreaMeasure d
    let D := Metric.closedBall (0 : ℂ) 1
    let δ := (volume : Measure ℂ).restrict D
    let μ₀ := μ.prod (volume : Measure ℂ)
    let k := fun z : ℂ => R ^ 2 * (deriv ψ₀ (R * ‖z‖) / (R * ‖z‖))
    let F := fun x : PuncturedSource d × ℂ => f x.1 * omega / (4 * Real.pi ^ 2) * k x.2
    (∀ n, IsOpen (U n)) → (⋃ n, U n) = univ →
    Integrable f μ → ContDiff ℝ ∞ ψ₀ → (∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t = 0) →
    0 < R → ψ₀ R = 1 → (∫ p, f p ∂μ) = -(8 * Real.pi) * omega * P →
    (∀ n, MeasurableSet (Wn n)) → Pairwise (AEDisjoint S.measure on Wn) →
    (⋃ n, Wn n) =ᵐ[S.measure] W → IntegrableOn j W S.measure →
    κ = -(∫ p in W, j p ∂S.measure) →
    (∀ n, (∫ p in Wn n, j p ∂S.measure) = ∫ x in C n ×ˢ D, F x ∂μ₀) →
    HasSum (fun n => ∫ p in Wn n, j p ∂S.measure) (∫ p in W, j p ∂S.measure) ∧
    (∫ p in W, j p ∂S.measure) = (∫ x, F x ∂μ.prod δ) ∧
    (∫ p in W, j p ∂S.measure) = omega / (2 * Real.pi) * (∫ p, f p ∂μ) ∧
    κ = 4 * P * omega ^ 2 := the_actual_native_kappa_is_the_sum_of_its_radial_pieces.{u}

end KnotHolonomy.ProofExecution20261113.OriginalNativeKappaIsTheSumOfItsRadialPieces
