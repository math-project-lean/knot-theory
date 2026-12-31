import KnotHolonomy.Dots.Development.FixedConeBridge.NativeRationalGlobalHessian
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceIntervalTransfer
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollaredCommonDomain
import KnotHolonomy.Dots.Development.FixedConeBridge.CompatibleConeChoice

/-! Literal original min=max and common first domains on one fixed cone.
The rational baseline is consumed as an already proved theorem, never as an
extra hypothesis. The single integer cone is chosen before all target real
residues and all supplied genuine smooth collar connections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

/-- Quantitative original min=max on one compatible integer cone. The actual
rational baseline is derived globally, then the proved small-step theorem
propagates it over the real interval and the full native collar is consumed. -/
theorem native_fixed_integer_cone_collared_minimal_eq_maximal
    (K : Representative) {n : ℕ} (hn : n ≠ 0) (hnu : 0 < (n : ℝ))
    (z₀ : Circle) (q : ℚ) (ell : ℕ) {a b omega : ℝ}
    (ha : 0 < a) (hb : b < 1/2) (hgap : 1 < (n : ℝ) * boundaryGap a b)
    (hq : (q : ℝ) ∈ Icc a b) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (homega : omega ∈ Icc a b)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    minimalHessian K hnu z₀ A hA hreg = maximalHessian K hnu z₀ A hA hreg := by
  let p₀ : Complement K := Classical.choice (complement_nonempty K)
  have hbase : minimalHessian K hnu z₀ (referenceConnection K (q : ℝ))
      (referenceConnection_mem_su2 K (q : ℝ)) (referenceConnection_contMDiff K (q : ℝ)) =
      maximalHessian K hnu z₀ (referenceConnection K (q : ℝ))
        (referenceConnection_mem_su2 K (q : ℝ)) (referenceConnection_contMDiff K (q : ℝ)) :=
    native_reference_rational_minimal_eq_maximal K hn ell z₀ p₀ q hcompat
  exact native_collared_minimal_eq_maximal_from_reference_point K hnu z₀
    ha hb hgap hq hbase A hA hreg homega beta hbeta R hR hcollar

/-- One integer cone, above any prescribed threshold, works for every pair of
real residues in the same interval and all actual smooth collar connections.
Both original operators are min=max; their literal minimal and maximal first
domains coincide and their original graph norms are equivalent. No analytic
estimate, graph density, or min=max certificate is supplied as a hypothesis. -/
theorem exists_native_fixed_cone_minmax_common_first_domain
    (K : Representative) (z₀ : Circle) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1/2) (threshold : ℝ) :
    ∃ (n : ℕ) (hnu : 0 < (n : ℝ)), threshold < (n : ℝ) ∧
      1 < (n : ℝ) * boundaryGap a b ∧
      ∀ (omega omega' : ℝ), omega ∈ Icc a b → omega' ∈ Icc a b →
      ∀ (A A' : TangentMatrixForm (𝓡 3) (M := Complement K))
        (hA : ∀ p v, A p v ∈ su2) (hA' : ∀ p v, A' p v ∈ su2)
        (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
          (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
        (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
          (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))
        (beta beta' : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
        (_hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
        (_hbeta' : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => beta' z.proj z.2))
        (R R' : ℝ) (_hR : 0 < R) (_hR' : 0 < R')
        (_hcollar : NativeCollarNormalForm K A omega beta R)
        (_hcollar' : NativeCollarNormalForm K A' omega' beta' R'),
        minimalHessian K hnu z₀ A hA hreg = maximalHessian K hnu z₀ A hA hreg ∧
        minimalHessian K hnu z₀ A' hA' hreg' = maximalHessian K hnu z₀ A' hA' hreg' ∧
        (minimalHessian K hnu z₀ A hA hreg).domain = (minimalHessian K hnu z₀ A' hA' hreg').domain ∧
        (maximalHessian K hnu z₀ A hA hreg).domain = (maximalHessian K hnu z₀ A' hA' hreg').domain ∧
        ∃ C : ℝ, 1 ≤ C ∧ ∀ x : H K (n : ℝ),
          ∀ hx : x ∈ (minimalHessian K hnu z₀ A hA hreg).domain,
          ∀ hx' : x ∈ (minimalHessian K hnu z₀ A' hA' hreg').domain,
          max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ ≤
            C * max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ∧
          max ‖x‖ ‖minimalHessian K hnu z₀ A hA hreg ⟨x,hx⟩‖ ≤
            C * max ‖x‖ ‖minimalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩‖ := by
  obtain ⟨q,n,ell,hq,hn,hN,hcompat,hgap⟩ := compatible_cone_for_interval ha hab hb threshold
  have hnu : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨n,hnu,hN,hgap,?_⟩
  intro omega omega' homega homega' A A' hA hA' hreg hreg' beta beta' hbeta hbeta'
    R R' hR hR' hcollar hcollar'
  have hq' : (q : ℝ) ∈ Icc a b := ⟨hq.1.le,hq.2.le⟩
  have he := native_fixed_integer_cone_collared_minimal_eq_maximal K hn hnu z₀ q ell
    ha hb hgap hq' hcompat A hA hreg homega beta hbeta R hR hcollar
  have he' := native_fixed_integer_cone_collared_minimal_eq_maximal K hn hnu z₀ q ell
    ha hb hgap hq' hcompat A' hA' hreg' homega' beta' hbeta' R' hR' hcollar'
  have hd := native_common_first_domain K hnu z₀ A A' hA hA' hreg hreg'
    ha hb homega homega' hgap beta beta' hbeta hbeta' R R' hR hR' hcollar hcollar'
  obtain ⟨C,hC,hbound⟩ := native_common_first_graph_norm_equiv K hnu z₀ A A' hA hA' hreg hreg'
    ha hb homega homega' hgap beta beta' hbeta hbeta' R R' hR hR' hcollar hcollar'
  refine ⟨he,he',hd,?_,C,hC,hbound⟩
  rw [← he,← he']
  exact hd

end KnotHolonomy.Dots.Development.FixedConeBridge
