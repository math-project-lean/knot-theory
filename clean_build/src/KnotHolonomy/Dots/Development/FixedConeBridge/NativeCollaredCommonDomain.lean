import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceCommonDomain
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSameHolonomyDomain
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarReference

/-! Common first minimal domain for the supplied actual native collar forms.
The singular real-residue change is controlled by the proved reference
estimate. Each regular longitudinal remainder is handled by the proved
same-residue actual coefficient bound. The original operators and domains
remain the literal consumer throughout. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

/-- Every supplied genuine smooth collar form has the same original minimal
domain as the actual reference with that residue. The positive comparison
collar is constructed as the minimum of the two actual radii. -/
theorem native_collared_minimal_domain_eq_reference (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    (minimalHessian K hnu z₀ (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
      (referenceConnection_contMDiff K omega)).domain = (minimalHessian K hnu z₀ A hA hreg).domain := by
  exact native_sameHolonomy_minimal_domain_eq K hnu z₀ A (referenceConnection K omega)
    hA (referenceConnection_mem_su2 K omega) hreg (referenceConnection_contMDiff K omega)
    omega beta 0 hbeta contMDiff_const (min R (innerRadius K)) (lt_min hR (innerRadius_pos K))
    (fun x hx v => hcollar x (hx.trans_le (min_le_left _ _)) v)
    (fun x hx v => native_reference_normalForm K omega x (hx.trans_le (min_le_right _ _)) v)

/-- Actual graph norm comparison with the same-residue reference, derived
from the given native normal form, including its full smooth longitude term. -/
theorem native_collared_reference_graph_norm_equiv (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : H K nu)
      (hx : x ∈ (minimalHessian K hnu z₀ A hA hreg).domain)
      (hxR : x ∈ (minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)).domain),
      max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) ⟨x,hxR⟩‖ ≤
        C * max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ∧
      max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ≤
        C * max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega)
          (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) ⟨x,hxR⟩‖ := by
  exact native_sameHolonomy_minimal_graph_norm_equiv K hnu z₀ A (referenceConnection K omega)
    hA (referenceConnection_mem_su2 K omega) hreg (referenceConnection_contMDiff K omega)
    omega beta 0 hbeta contMDiff_const (min R (innerRadius K)) (lt_min hR (innerRadius_pos K))
    (fun x hx v => hcollar x (hx.trans_le (min_le_left _ _)) v)
    (fun x hx v => native_reference_normalForm K omega x (hx.trans_le (min_le_right _ _)) v)

variable (K : Representative) {nu a b omega omega' : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))
  (ha : 0 < a) (hb : b < 1/2) (homega : omega ∈ Icc a b) (homega' : omega' ∈ Icc a b)
  (hgap : 1 < nu * boundaryGap a b)
  (beta beta' : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
  (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
  (hbeta' : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle (𝓡 1) Circle => beta' z.proj z.2))
  (R R' : ℝ) (hR : 0 < R) (hR' : 0 < R')
  (hcollar : NativeCollarNormalForm K A omega beta R)
  (hcollar' : NativeCollarNormalForm K A' omega' beta' R')

include ha hb homega homega' hgap hbeta hbeta' hR hR' hcollar hcollar' in
/-- The literal common first minimal domain for the two supplied actual
collar connections, allowing arbitrary real residues in the fixed interval.
The cone is fixed once, and all analytic comparison inputs are discharged. -/
theorem native_common_first_domain :
    (minimalHessian K hnu z₀ A hA hreg).domain =
      (minimalHessian K hnu z₀ A' hA' hreg').domain := by
  have hAref := native_collared_minimal_domain_eq_reference K hnu z₀ A hA hreg
    omega beta hbeta R hR hcollar
  have hA'ref := native_collared_minimal_domain_eq_reference K hnu z₀ A' hA' hreg'
    omega' beta' hbeta' R' hR' hcollar'
  have href := native_reference_minimal_domain_eq K hnu z₀ ha hb homega homega' hgap
  exact hAref.symm.trans (href.symm.trans hA'ref)

include ha hb homega homega' hgap hbeta hbeta' hR hR' hcollar hcollar' in
/-- Two-sided graph norm equivalence for the unchanged original minimal
operators on their common first domain. The constant is derived from actual
coefficient and root estimates, and is uniform over all elements of it. -/
theorem native_common_first_graph_norm_equiv :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : H K nu)
      (hx : x ∈ (minimalHessian K hnu z₀ A hA hreg).domain)
      (hx' : x ∈ (minimalHessian K hnu z₀ A' hA' hreg').domain),
      max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ ≤
        C * max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ∧
      max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ≤
        C * max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ := by
  obtain ⟨C,hC,hCA⟩ := native_collared_reference_graph_norm_equiv K hnu z₀ A hA hreg
    omega beta hbeta R hR hcollar
  obtain ⟨D,hD,hDA⟩ := native_collared_reference_graph_norm_equiv K hnu z₀ A' hA' hreg'
    omega' beta' hbeta' R' hR' hcollar'
  let E := nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b
  have hE : 1 ≤ E := nativeReferenceGraphComparisonConstant_one_le K hnu z₀ hgap
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hDE : 1 ≤ D*E := by
    simpa only [one_mul] using mul_le_mul hD hE zero_le_one hD0
  refine ⟨D*E*C, hDE.trans (le_mul_of_one_le_right (mul_nonneg hD0 hE0) hC), ?_⟩
  intro x hx hx'
  have hxR : x ∈ (minimalHessian K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)).domain := by
    exact Eq.mpr (congrArg (fun S : Submodule ℝ (H K nu) => x ∈ S)
      (native_collared_minimal_domain_eq_reference K hnu z₀ A hA hreg
        omega beta hbeta R hR hcollar)) hx
  have hxR' : x ∈ (minimalHessian K hnu z₀ (referenceConnection K omega')
      (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega')).domain := by
    exact Eq.mpr (congrArg (fun S : Submodule ℝ (H K nu) => x ∈ S)
      (native_collared_minimal_domain_eq_reference K hnu z₀ A' hA' hreg'
        omega' beta' hbeta' R' hR' hcollar')) hx'
  have hAcomp := hCA x hx hxR
  have hA'comp := hDA x hx' hxR'
  have href := native_reference_minimal_graph_norm_equiv K hnu z₀ ha hb homega homega' hgap x hxR hxR'
  let t := max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖
  let t' := max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖
  let r := max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega)
    (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) ⟨x,hxR⟩‖
  let r' := max ‖x‖ ‖minimalHessian K hnu z₀ (referenceConnection K omega')
    (referenceConnection_mem_su2 K omega') (referenceConnection_contMDiff K omega') ⟨x,hxR'⟩‖
  change r ≤ C*t ∧ t ≤ C*r at hAcomp
  change r' ≤ D*t' ∧ t' ≤ D*r' at hA'comp
  change r' ≤ E*r ∧ r ≤ E*r' at href
  change t' ≤ (D*E*C)*t ∧ t ≤ (D*E*C)*t'
  constructor
  · calc
      t' ≤ D*r' := hA'comp.2
      _ ≤ D*(E*r) := mul_le_mul_of_nonneg_left href.1 hD0
      _ ≤ D*(E*(C*t)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hAcomp.1 hE0) hD0
      _ = _ := by ring
  · calc
      t ≤ C*r := hAcomp.2
      _ ≤ C*(E*r') := mul_le_mul_of_nonneg_left href.2 hC0
      _ ≤ C*(E*(D*t')) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hA'comp.1 hE0) hC0
      _ = _ := by ring

end KnotHolonomy.Dots.Development.FixedConeBridge
