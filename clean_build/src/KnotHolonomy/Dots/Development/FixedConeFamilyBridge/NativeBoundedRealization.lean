import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollaredCommonDomain
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Bounded realizations on one unchanged native graph domain

The source is CP021's complete maximum-norm graph carrier.  The target
Hessian is the original minimal partial map on its literal domain.  Its
closed graph supplies the continuous linear realization; actual native
common-domain theorems discharge the inclusion in the birth consumer.
No parameter-uniform graph comparison is inferred from a pairwise bound.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing

section CommonGraph

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA0 : ∀ p v, A0 p v ∈ su2)
  (hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2))
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hd : (minimalHessian K hnu z₀ A0 hA0 hreg0).domain ≤
    (minimalHessian K hnu z₀ A hA hreg).domain)

private def nativeGraphHessianLinear : NativeGraphDomain K hnu z₀ A0 hA0 hreg0 →ₗ[ℝ] H K nu :=
  (minimalHessian K hnu z₀ A hA hreg).toFun.comp
    ((Submodule.inclusion hd).comp (nativeGraphToDomain K hnu z₀ A0 hA0 hreg0))

private theorem nativeGraphHessianLinear_isClosed :
    IsClosed ((nativeGraphHessianLinear K hnu z₀ A0 hA0 hreg0 A hA hreg hd).graph :
      Set (NativeGraphDomain K hnu z₀ A0 hA0 hreg0 × H K nu)) := by
  have he : ((nativeGraphHessianLinear K hnu z₀ A0 hA0 hreg0 A hA hreg hd).graph :
      Set (NativeGraphDomain K hnu z₀ A0 hA0 hreg0 × H K nu)) =
      (fun p : NativeGraphDomain K hnu z₀ A0 hA0 hreg0 × H K nu =>
        (nativeGraphValue K hnu z₀ A0 hA0 hreg0 p.1,p.2)) ⁻¹'
          ((minimalHessian K hnu z₀ A hA hreg).graph : Set (H K nu × H K nu)) := by
    ext p
    change p ∈ (nativeGraphHessianLinear K hnu z₀ A0 hA0 hreg0 A hA hreg hd).graph ↔
      (nativeGraphValue K hnu z₀ A0 hA0 hreg0 p.1,p.2) ∈
        (minimalHessian K hnu z₀ A hA hreg).graph
    rw [LinearMap.mem_graph_iff]
    exact LinearPMap.image_iff (hd (nativeGraphValue_mem_domain K hnu z₀ A0 hA0 hreg0 p.1))
  rw [he]
  apply (minimalHessian_isClosed K hnu z₀ A hA hreg).preimage
  exact ((nativeGraphValue K hnu z₀ A0 hA0 hreg0).continuous.comp continuous_fst).prodMk
    continuous_snd

/-- Actual minimal Hessian on the fixed original graph carrier.
Closedness proves boundedness in the graph norm, with no renorming of the
literal partial-map domain and no assumed output estimate. -/
def nativeGraphHessian : NativeGraphDomain K hnu z₀ A0 hA0 hreg0 →L[ℝ] H K nu :=
  ContinuousLinearMap.ofIsClosedGraph
    (nativeGraphHessianLinear_isClosed K hnu z₀ A0 hA0 hreg0 A hA hreg hd)

/-- Identification on every element of the complete graph domain. -/
theorem nativeGraphHessian_apply (u : NativeGraphDomain K hnu z₀ A0 hA0 hreg0) :
    nativeGraphHessian K hnu z₀ A0 hA0 hreg0 A hA hreg hd u =
      minimalHessian K hnu z₀ A hA hreg
        ⟨nativeGraphValue K hnu z₀ A0 hA0 hreg0 u,
          hd (nativeGraphValue_mem_domain K hnu z₀ A0 hA0 hreg0 u)⟩ := rfl

/-- Genuine compact core output agrees with the target's original native
compact Hessian, even when the fixed graph carrier belongs to `A0`. -/
theorem nativeGraphHessian_core (u : compactSmoothCore K nu z₀) :
    nativeGraphHessian K hnu z₀ A0 hA0 hreg0 A hA hreg hd
        (nativeCompactCoreToGraph K hnu z₀ A0 hA0 hreg0 u) =
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) := by
  have hp := (nativeCompactCoreToGraph K hnu z₀ A hA hreg u).property
  change (compactCoreToH K z₀ hnu u,
    compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)) ∈
      (minimalHessian K hnu z₀ A hA hreg).graph at hp
  exact ((LinearPMap.image_iff
    (hd (nativeGraphValue_mem_domain K hnu z₀ A0 hA0 hreg0
      (nativeCompactCoreToGraph K hnu z₀ A0 hA0 hreg0 u)))).mpr hp).symm

/-- The same genuine core value written as the actual smooth native
Hessian output in the unchanged native Hilbert carrier. -/
theorem nativeGraphHessian_core_native (u : compactSmoothCore K nu z₀) :
    nativeGraphHessian K hnu z₀ A0 hA0 hreg0 A hA hreg hd
        (nativeCompactCoreToGraph K hnu z₀ A0 hA0 hreg0 u) =
      toH K nu z₀
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u.val))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u.val u.property) :=
  nativeGraphHessian_core K hnu z₀ A0 hA0 hreg0 A hA hreg hd u


end CommonGraph

/-- Genuine compact native graphs are dense in the same CP021 maximum-norm
carrier; this is the original definition of the minimal graph closure. -/
theorem nativeCompactCoreToGraph_denseRange
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    DenseRange (nativeCompactCoreToGraph K hnu z₀ A hA hreg) := by
  intro u
  have hu : u.val ∈ closure (Set.range (fun v : compactSmoothCore K nu z₀ =>
      (compactCoreToH K z₀ hnu v,
        compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg v)))) := by
    rw [← native_minimal_graph_eq_closure_core_range K hnu z₀ A hA hreg]
    exact u.property
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p,⟨v,rfl⟩,hv⟩ := Metric.mem_closure_iff.mp hu ε hε
  exact ⟨nativeCompactCoreToGraph K hnu z₀ A hA hreg v,⟨v,rfl⟩,hv⟩

/-- On its own graph carrier, the constructed Hessian is precisely the
existing second projection. -/
theorem nativeGraphHessian_self
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hd : (minimalHessian K hnu z₀ A hA hreg).domain ≤
      (minimalHessian K hnu z₀ A hA hreg).domain) :
    nativeGraphHessian K hnu z₀ A hA hreg A hA hreg hd =
      nativeGraphOutput K hnu z₀ A hA hreg := by
  apply ContinuousLinearMap.ext
  intro u
  exact (nativeGraphOutput_eq_minimal K hnu z₀ A hA hreg u).symm

section Birth

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle) (a : ℝ)

/-- The fixed domain is exactly CP021's birth-reference graph carrier. -/
abbrev NativeBirthGraphDomain :=
  NativeGraphDomain K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)

/-- Actual inclusion in the unchanged native Hilbert space. -/
abbrev nativeBirthGraphValue : NativeBirthGraphDomain K hnu z₀ a →L[ℝ] H K nu :=
  nativeGraphValue K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)

/-- Actual birth-reference Hessian output on its complete graph. -/
abbrev nativeBirthGraphOutput : NativeBirthGraphDomain K hnu z₀ a →L[ℝ] H K nu :=
  nativeGraphOutput K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)

theorem nativeBirthGraphDomain_complete : CompleteSpace (NativeBirthGraphDomain K hnu z₀ a) :=
  inferInstance

/-- This norm is the maximum graph norm, without an assertion that this
particular norm is an inner-product norm. -/
theorem nativeBirthGraphDomain_norm (u : NativeBirthGraphDomain K hnu z₀ a) :
    ‖u‖ = max ‖nativeBirthGraphValue K hnu z₀ a u‖
      ‖nativeBirthGraphOutput K hnu z₀ a u‖ := rfl

theorem nativeBirthGraphValue_injective : Injective (nativeBirthGraphValue K hnu z₀ a) :=
  nativeGraphValue_injective K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)

theorem nativeBirthGraphValue_range :
    Set.range (nativeBirthGraphValue K hnu z₀ a) =
      ((minimalHessian K hnu z₀ (referenceConnection K a)
        (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)).domain :
          Set (H K nu)) :=
  nativeGraphValue_range K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)

/-- Actual linear identification with the literal birth-domain subtype,
which keeps its original inherited H norm. -/
abbrev nativeBirthGraphDomainEquiv : NativeBirthGraphDomain K hnu z₀ a ≃ₗ[ℝ]
    (minimalHessian K hnu z₀ (referenceConnection K a)
      (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)).domain :=
  nativeGraphDomainEquiv K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)

theorem nativeBirthGraphDomainEquiv_value (u : NativeBirthGraphDomain K hnu z₀ a) :
    (nativeBirthGraphDomainEquiv K hnu z₀ a u : H K nu) =
      nativeBirthGraphValue K hnu z₀ a u := rfl

variable {a} {b omega : ℝ} (ha : 0 < a) (hb : b < 1/2)
  (homega : omega ∈ Icc a b) (hgap : 1 < nu * boundaryGap a b)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
  (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
    (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
  (R : ℝ) (hR : 0 < R) (hcollar : NativeCollarNormalForm K A omega beta R)

include ha hb homega hgap hbeta hR hcollar in
/-- Literal equality with the fixed birth-reference minimal domain, from
the actual reference and same-residue collar theorems. -/
theorem native_birth_minimal_domain_eq :
    (minimalHessian K hnu z₀ (referenceConnection K a)
      (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)).domain =
        (minimalHessian K hnu z₀ A hA hreg).domain := by
  have haJ : a ∈ Icc a b := ⟨le_rfl,homega.1.trans homega.2⟩
  exact (native_reference_minimal_domain_eq K hnu z₀ ha hb homega haJ hgap).trans
    (native_collared_minimal_domain_eq_reference K hnu z₀ A hA hreg
      omega beta hbeta R hR hcollar)

include ha hb homega hgap hbeta hR hcollar in
/-- The inclusion image is also literally the target connection's original
minimal domain, for every supplied real-residue collar connection. -/
theorem nativeBirthGraphValue_range_eq_domain :
    Set.range (nativeBirthGraphValue K hnu z₀ a) =
      ((minimalHessian K hnu z₀ A hA hreg).domain : Set (H K nu)) := by
  rw [nativeBirthGraphValue_range,
    native_birth_minimal_domain_eq K hnu z₀ ha hb homega hgap
      A hA hreg beta hbeta R hR hcollar]

/-- Linear bijection from the fixed complete graph carrier to the target
connection's literal original domain subtype. -/
def nativeBirthDomainEquiv : NativeBirthGraphDomain K hnu z₀ a ≃ₗ[ℝ]
    (minimalHessian K hnu z₀ A hA hreg).domain :=
  (nativeBirthGraphDomainEquiv K hnu z₀ a).trans
    (LinearEquiv.ofEq _ _
      (native_birth_minimal_domain_eq K hnu z₀ ha hb homega hgap
        A hA hreg beta hbeta R hR hcollar))

theorem nativeBirthDomainEquiv_value (u : NativeBirthGraphDomain K hnu z₀ a) :
    (nativeBirthDomainEquiv K hnu z₀ ha hb homega hgap A hA hreg
      beta hbeta R hR hcollar u : H K nu) = nativeBirthGraphValue K hnu z₀ a u := rfl

/-- The original real-residue native Hessian realized on one fixed birth
graph carrier.  Only literal geometric collar inputs appear. -/
def nativeBirthHessian : NativeBirthGraphDomain K hnu z₀ a →L[ℝ] H K nu :=
  nativeGraphHessian K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) A hA hreg
    (native_birth_minimal_domain_eq K hnu z₀ ha hb homega hgap A hA hreg
      beta hbeta R hR hcollar).le

include ha hb homega hgap hbeta hR hcollar in
theorem nativeBirthGraphValue_mem_domain (u : NativeBirthGraphDomain K hnu z₀ a) :
    nativeBirthGraphValue K hnu z₀ a u ∈ (minimalHessian K hnu z₀ A hA hreg).domain :=
  (native_birth_minimal_domain_eq K hnu z₀ ha hb homega hgap A hA hreg
    beta hbeta R hR hcollar).le
      (nativeGraphValue_mem_domain K hnu z₀ (referenceConnection K a)
        (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) u)

/-- Exact original partial-map value for arbitrary elements of the fixed D. -/
theorem nativeBirthHessian_apply (u : NativeBirthGraphDomain K hnu z₀ a) :
    nativeBirthHessian K hnu z₀ ha hb homega hgap A hA hreg beta hbeta R hR hcollar u =
      minimalHessian K hnu z₀ A hA hreg
        ⟨nativeBirthGraphValue K hnu z₀ a u,
          nativeBirthGraphValue_mem_domain K hnu z₀ ha hb homega hgap
            A hA hreg beta hbeta R hR hcollar u⟩ := rfl

/-- The bounded realization is the old partial map transported through the
actual domain bijection, on every fixed-graph vector. -/
theorem nativeBirthHessian_apply_domainEquiv (u : NativeBirthGraphDomain K hnu z₀ a) :
    nativeBirthHessian K hnu z₀ ha hb homega hgap A hA hreg beta hbeta R hR hcollar u =
      minimalHessian K hnu z₀ A hA hreg
        (nativeBirthDomainEquiv K hnu z₀ ha hb homega hgap
          A hA hreg beta hbeta R hR hcollar u) := rfl

/-- Literal original compact-core native output for the birth-domain realization. -/
theorem nativeBirthHessian_core_native (u : compactSmoothCore K nu z₀) :
    nativeBirthHessian K hnu z₀ ha hb homega hgap A hA hreg beta hbeta R hR hcollar
        (nativeCompactCoreToGraph K hnu z₀ (referenceConnection K a)
          (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) u) =
      toH K nu z₀
        (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg u.val))
        (compactHessian_output_memL2 K hnu z₀ A hA hreg u.val u.property) :=
  nativeGraphHessian_core_native K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) A hA hreg
    (native_birth_minimal_domain_eq K hnu z₀ ha hb homega hgap A hA hreg
      beta hbeta R hR hcollar).le u

end Birth

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
