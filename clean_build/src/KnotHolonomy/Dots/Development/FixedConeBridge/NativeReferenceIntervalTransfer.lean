import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceMaximalTransfer
import KnotHolonomy.Dots.Development.FixedConeBridge.IntervalSmallStepPropagation
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarReference

/-!
# Original maximality throughout a fixed real interval from one proved point

The genuine local small-step theorem is chained inside the same interval.
The cone and Hilbert carrier are fixed throughout.  Exactly one original
reference baseline is needed, and remains explicit until the rational
interior/exterior construction supplies it.  Actual smooth collar forms are
then reduced to that real reference using their full longitudinal data.
-/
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

/-- One proved actual reference baseline propagates to every real residue
in the same interval, using the proved native estimate at each small step. -/
theorem native_reference_minimal_eq_maximal_on_interval_from_one_point
    (K : Representative) {nu a b q : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (ha : 0 < a) (hb : b < 1/2) (hgap : 1 < nu * boundaryGap a b)
    (hq : q ∈ Icc a b)
    (hbase : minimalHessian K hnu z₀ (referenceConnection K q)
      (referenceConnection_mem_su2 K q) (referenceConnection_contMDiff K q) =
      maximalHessian K hnu z₀ (referenceConnection K q)
        (referenceConnection_mem_su2 K q) (referenceConnection_contMDiff K q)) :
    ∀ omega ∈ Icc a b,
      minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) =
        maximalHessian K hnu z₀ (referenceConnection K omega)
          (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) := by
  apply interval_small_step_propagation
    (fun omega => minimalHessian K hnu z₀ (referenceConnection K omega)
      (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) =
      maximalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega))
    (nativeReferenceGraphRootFactor nu a b +
      nativeReferenceGraphValueFactor K hnu.ne' z₀ a b) hq hbase
  intro omega homega omega' homega' hsmall hprevious
  exact native_reference_minimal_eq_maximal_of_small_step K hnu z₀ ha hb
    homega homega' hgap hsmall hprevious

/-- An actual smooth collar form and its same-real-residue reference have
equivalent original minimal=maximal assertions, using their true collars. -/
theorem native_collared_minimal_eq_maximal_iff_reference
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (omega : ℝ) (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    (minimalHessian K hnu z₀ A hA hreg = maximalHessian K hnu z₀ A hA hreg) ↔
      (minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega) =
        maximalHessian K hnu z₀ (referenceConnection K omega)
          (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)) := by
  exact (native_sameHolonomy_minimal_eq_maximal_iff K hnu z₀ A hA hreg
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
    (referenceConnection_contMDiff K omega) omega beta 0 hbeta contMDiff_const
    (min R (innerRadius K)) (lt_min hR (innerRadius_pos K))
    (fun x hx v => hcollar x (hx.trans_le (min_le_left _ _)) v)
    (fun x hx v => native_reference_normalForm K omega x
      (hx.trans_le (min_le_right _ _)) v)).symm

/-- Every supplied real collar form in the interval inherits original
minimal=maximal from one separately proved actual reference point. -/
theorem native_collared_minimal_eq_maximal_from_reference_point
    (K : Representative) {nu a b q omega : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (ha : 0 < a) (hb : b < 1/2) (hgap : 1 < nu * boundaryGap a b)
    (hq : q ∈ Icc a b)
    (hbase : minimalHessian K hnu z₀ (referenceConnection K q)
      (referenceConnection_mem_su2 K q) (referenceConnection_contMDiff K q) =
      maximalHessian K hnu z₀ (referenceConnection K q)
        (referenceConnection_mem_su2 K q) (referenceConnection_contMDiff K q))
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (homega : omega ∈ Icc a b)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R) :
    minimalHessian K hnu z₀ A hA hreg = maximalHessian K hnu z₀ A hA hreg := by
  apply (native_collared_minimal_eq_maximal_iff_reference K hnu z₀ A hA hreg
    omega beta hbeta R hR hcollar).mpr
  exact native_reference_minimal_eq_maximal_on_interval_from_one_point K hnu z₀
    ha hb hgap hq hbase omega homega

end KnotHolonomy.Dots.Development.FixedConeBridge
