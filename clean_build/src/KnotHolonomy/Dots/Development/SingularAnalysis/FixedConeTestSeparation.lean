import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCompactTests

/-! Actual compact native tests separate the fixed-cone H. The proof uses the
native-manifold fundamental lemma and the genuine finite spatial cone measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry SU2HilbertTrace SU2OneForm

/-- Genuine compact smooth native fields detect every element of the actual fixed H. -/
theorem compactSmoothCore_separates (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (w : H K nu)
    (hw : ∀ u : SmoothExtended K, ∀ hu : HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K u)),
      ⟪w, toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)⟫_ℝ = 0) :
    w = 0 := by
  let := patchedConeMeasure_isFinite K hnu
  let : LocallyCompactSpace (Complement K) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) (Complement K)
  let : SigmaCompactSpace (Complement K) := inferInstance
  have hwI : Integrable (w : Complement K → RealForm) (patchedConeMeasure K nu) :=
    MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) (Lp.memLp w)
  have he : ∀ᵐ p ∂patchedConeMeasure K nu, w p = 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓡 3) hwI.locallyIntegrable
    intro g hg hs
    have hint := hwI.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hs
    apply ext_inner_left ℝ
    intro v
    rw [inner_zero_right]
    let u := scalarTestField K hnu.ne' z₀ g hg v
    have hu := scalarTestField_compact K hnu.ne' z₀ g hg hs v
    have hz := hw u hu
    calc
      ⟪v, ∫ p, g p • w p ∂patchedConeMeasure K nu⟫_ℝ =
          ∫ p, ⟪v, g p • w p⟫_ℝ ∂patchedConeMeasure K nu :=
        ((innerSL ℝ v).integral_comp_comm hint).symm
      _ = ⟪w, toH K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)⟫_ℝ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [toH_ae K nu z₀ (smoothNativeField K u) (smoothNativeField_memL2 K hnu z₀ u hu)] with p hp
        rw [hp]
        change ⟪v, g p • w p⟫_ℝ = ⟪w p, fieldCoordinates K nu z₀
          (smoothNativeField K (scalarTestField K hnu.ne' z₀ g hg v)) p⟫_ℝ
        rw [scalarTestField_coordinates K hnu.ne']
        simp only [real_inner_smul_right]
        rw [real_inner_comm]
      _ = 0 := hz
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_zero RealForm 2 (patchedConeMeasure K nu)] with p hp hz
  exact hp.trans hz.symm

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
