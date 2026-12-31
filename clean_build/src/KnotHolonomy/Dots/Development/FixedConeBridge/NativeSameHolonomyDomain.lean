import KnotHolonomy.Dots.Development.FixedConeBridge.NativeHessianBlockVariation
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeBoundedPerturbation

/-!
# Same-real-residue comparison of the unchanged native minimal domains

The bounded multiplier and its genuine compact-core identity are proved from
the actual smooth connection forms and their equal-residue collar normal forms.
The conclusion is literal equality of the original minimal partial-map domains.
Different residues and maximal=minimal remain separate analytic questions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))

/-- The pointwise native identity descends to the actual L2 compact-core values. -/
theorem nativeHessian_core_bounded_difference
    (C : ℝ)
    (hbound : ∀ᵐ p ∂patchedConeMeasure K nu,
      ‖fieldCoordinates K nu z₀
        (smoothNativeField K (nativeDifferenceExtended K A' A hA' hA hreg' hreg)) p‖ ≤ C)
    (u : compactSmoothCore K nu z₀) :
    compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u) =
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
        nativeSpatialMultiplier K nu
          (fieldCoordinates K nu z₀
            (smoothNativeField K (nativeDifferenceExtended K A' A hA' hA hreg' hreg)))
          (smoothNativeField_coordinates_continuous K hnu.ne' z₀
            (nativeDifferenceExtended K A' A hA' hA hreg' hreg)).aestronglyMeasurable
          C hbound (compactCoreToH K z₀ hnu u) := by
  let b := fieldCoordinates K nu z₀
    (smoothNativeField K (nativeDifferenceExtended K A' A hA' hA hreg' hreg))
  let hm : AEStronglyMeasurable b (patchedConeMeasure K nu) :=
    (smoothNativeField_coordinates_continuous K hnu.ne' z₀
    (nativeDifferenceExtended K A' A hA' hA hreg' hreg)).aestronglyMeasurable
  let V := nativeSpatialMultiplier K nu b hm C hbound
  let y' := compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u)
  let y := compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)
  let x := compactCoreToH K z₀ hnu u
  change y' = y + V x
  apply Lp.ext
  filter_upwards [
    toH_ae K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A' hA' hreg' u.val))
      (compactHessian_output_memL2 K hnu z₀ A' hA' hreg' u.val u.property),
    toH_ae K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u.val))
      (compactHessian_output_memL2 K hnu z₀ A hA hreg u.val u.property),
    toH_ae K nu z₀ (smoothNativeField K u.val)
      (smoothNativeField_memL2 K hnu z₀ u.val u.property),
    nativeSpatialMultiplier_ae_apply K nu b hm C hbound x,
    Lp.coeFn_add y (V x)] with p hp' hp hu hv hadd
  rw [hadd]
  change y' p = y p + (V x) p
  rw [show y' p = _ from hp', show y p = _ from hp, hv,
    show x p = _ from hu]
  exact (sub_eq_iff_eq_add.mp
    (nativeHessian_connection_difference_coordinates K nu z₀ A A' hA hA' hreg hreg'
      hnu.ne' u.val p)).trans (add_comm _ _)

variable (omega : ℝ)
  (beta beta' : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
  (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
  (hbeta' : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle (𝓡 1) Circle => beta' z.proj z.2))
  (R : ℝ) (hR : 0 < R)
  (hcollar : NativeCollarNormalForm K A omega beta R)
  (hcollar' : NativeCollarNormalForm K A' omega beta' R)

include hbeta hbeta' hR hcollar hcollar' in
/-- An actual bounded perturbation, including its exact compact native output
identity, is derived from the two genuine equal-real-residue normal forms. -/
theorem native_sameHolonomy_bounded_core_difference :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V : H K nu →L[ℝ] H K nu, ‖V‖ ≤ 4 * C ∧
      ∀ u : compactSmoothCore K nu z₀,
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u) =
          compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
            V (compactCoreToH K z₀ hnu u) := by
  obtain ⟨C,hC,hb⟩ := native_sameHolonomy_difference_global_bound K hnu z₀
    A' A hA' hA hreg' hreg omega beta' beta hbeta' hbeta R hR hcollar' hcollar
  let b := fieldCoordinates K nu z₀
    (smoothNativeField K (nativeDifferenceExtended K A' A hA' hA hreg' hreg))
  let hm : AEStronglyMeasurable b (patchedConeMeasure K nu) :=
    (smoothNativeField_coordinates_continuous K hnu.ne' z₀
    (nativeDifferenceExtended K A' A hA' hA hreg' hreg)).aestronglyMeasurable
  let hb' : ∀ᵐ p ∂patchedConeMeasure K nu, ‖b p‖ ≤ C := Eventually.of_forall hb
  refine ⟨C,hC,nativeSpatialMultiplier K nu b hm C hb',
    nativeSpatialMultiplier_norm_le K nu b hm C hC hb',?_⟩
  exact nativeHessian_core_bounded_difference K hnu z₀ A A' hA hA' hreg hreg' C hb'

include hbeta hbeta' hR hcollar hcollar' in
/-- Literal equality of the old minimal domains for the same real residue.
No bounded operator or domain-comparison certificate is an input. -/
theorem native_sameHolonomy_minimal_domain_eq :
    (minimalHessian K hnu z₀ A' hA' hreg').domain =
      (minimalHessian K hnu z₀ A hA hreg).domain := by
  obtain ⟨C,hC,V,hV,hcore⟩ := native_sameHolonomy_bounded_core_difference
    K hnu z₀ A A' hA hA' hreg hreg' omega beta beta' hbeta hbeta' R hR hcollar hcollar'
  exact native_minimal_domain_eq_of_core_bounded_difference
    K hnu z₀ A hA hreg A' hA' hreg' V hcore

include hbeta hbeta' hR hcollar hcollar' in
/-- Quantitative comparison in the original native H and the original outputs,
with one constant for all elements of the two literal minimal domains. -/
theorem native_sameHolonomy_minimal_graph_norm_equiv :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : H K nu)
      (hx : x ∈ (minimalHessian K hnu z₀ A hA hreg).domain)
      (hx' : x ∈ (minimalHessian K hnu z₀ A' hA' hreg').domain),
      max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ ≤
        C * max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ∧
      max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ≤
        C * max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ := by
  obtain ⟨C,hC,V,hV,hcore⟩ := native_sameHolonomy_bounded_core_difference
    K hnu z₀ A A' hA hA' hreg hreg' omega beta beta' hbeta hbeta' R hR hcollar hcollar'
  refine ⟨1 + ‖V‖, by linarith [norm_nonneg V], ?_⟩
  exact native_minimal_graph_norm_equiv_of_core_bounded_difference
    K hnu z₀ A hA hreg A' hA' hreg' V hcore

end KnotHolonomy.Dots.Development.FixedConeBridge
