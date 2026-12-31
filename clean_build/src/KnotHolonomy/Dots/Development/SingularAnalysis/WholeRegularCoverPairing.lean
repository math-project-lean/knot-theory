import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceL2Extension

/-! Genuine Hilbert pairing across the null-axis inclusion, with actual
representatives and the exact declared source measures. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Genuine L2 pairing against a specified actual representative. -/
theorem wholeRegularSourceL2_inner_toLp (K : Representative) (R : ℝ)
    (U : WholeRegularSourceL2 K R) (F : Source → RealForm)
    (hF : MemLp F 2 (regularTubeSourceMeasure K R)) :
    ⟪U,hF.toLp F⟫_ℝ = ∫ x, ⟪U x,F x⟫_ℝ ∂regularTubeSourceMeasure K R := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

/-- The whole-source Hilbert pairing of the actual native lift equals the
literal punctured-source integral. The inclusion contributes no extra degree. -/
theorem wholeRegularCoverL2Map_inner_toLp (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : H K (n : ℝ)) (F : Source → RealForm)
    (hF : MemLp F 2 (regularTubeSourceMeasure K R)) :
    ⟪wholeRegularCoverL2Map K hn ell z₀ b hR u,hF.toLp F⟫_ℝ =
      ∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR u x,F (x : Source)⟫_ℝ
        ∂regularOpenSourceMeasure K R := by
  rw [wholeRegularSourceL2_inner_toLp K R]
  rw [← (regularSourceInclusionMeasurePreserving K hR).integral_comp
    (MeasurableEmbedding.subtype_coe (nativeTubeSourceOpen K).isOpen.measurableSet)]
  apply integral_congr_ae
  have he := regularSourceL2Equiv_symm_ae K hR (regularCoverL2Map K hn ell z₀ b hR u)
  filter_upwards [he] with x hx
  change ⟪(regularSourceL2Equiv K hR).symm (regularCoverL2Map K hn ell z₀ b hR u) (x : Source),
    F (x : Source)⟫_ℝ = _
  rw [hx]

/-- Integrability of the actual whole-source physical pairing is supplied by
true L2 membership, including for the arbitrary lifted maximal-domain value. -/
theorem wholeRegularSourceL2_integrable_inner (K : Representative) (R : ℝ)
    (U : WholeRegularSourceL2 K R) (F : Source → RealForm)
    (hF : MemLp F 2 (regularTubeSourceMeasure K R)) :
    Integrable (fun x => ⟪U x,F x⟫_ℝ) (regularTubeSourceMeasure K R) := by
  apply (L2.integrable_inner U (hF.toLp F)).congr
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
