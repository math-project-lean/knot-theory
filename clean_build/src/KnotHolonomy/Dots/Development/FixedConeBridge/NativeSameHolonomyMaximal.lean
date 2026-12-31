import KnotHolonomy.Dots.Development.FixedConeBridge.NativeSameHolonomyDomain
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMaximalHessian

/-!
# Actual maximal-domain transport for equal real residues

A bounded difference on the genuine native compact core transports the actual
weak maximal graph by the adjoint bounded multiplier.  Thus the old maximal
domains, as well as the old minimal domains, agree.  The existing actual
same-residue coefficient construction supplies this multiplier below.

The final equivalence transfers an independently proved minimal=maximal
baseline.  It does not assert that a reference baseline has yet been proved,
and it does not treat the unbounded difference between distinct residues.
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

private theorem real_inner_shift_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : E →L[ℝ] E) (x y u v w : E) (hw : w = v + V u) :
    ⟪y,u⟫_ℝ = ⟪x,w⟫_ℝ ↔ ⟪y - V.adjoint x,u⟫_ℝ = ⟪x,v⟫_ℝ := by
  rw [hw, inner_add_right, inner_sub_left, V.adjoint_inner_left]
  constructor <;> intro h <;> linarith

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))

/-- The original maximal graph, tested on the literal original compact core. -/
theorem native_maximal_graph_iff_compact_core (x y : H K nu) :
    (x,y) ∈ (maximalHessian K hnu z₀ A hA hreg).graph ↔
      ∀ u : compactSmoothCore K nu z₀,
        ⟪y, compactCoreToH K z₀ hnu u⟫_ℝ =
          ⟪x, compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)⟫_ℝ := by
  change (x,y) ∈ ((maximalHessian K hnu z₀ A hA hreg).graph :
    Set (H K nu × H K nu)) ↔ _
  rw [maximalHessian_graph]
  constructor
  · intro h u
    exact h u.val u.property
  · intro h u hu
    exact h ⟨u,hu⟩

variable
  (A' : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA' : ∀ p v, A' p v ∈ su2)
  (hreg' : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A' z.proj z.2))
  (V : H K nu →L[ℝ] H K nu)
  (hcore : ∀ u : compactSmoothCore K nu z₀,
    compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u) =
      compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) +
        V (compactCoreToH K z₀ hnu u))

include hcore in
/-- Exact transport of the unchanged maximal weak graph.  The adjoint is the
ordinary bounded Hilbert adjoint of the genuinely supplied compact difference. -/
theorem native_maximal_graph_iff_of_core_bounded_difference (x y : H K nu) :
    (x,y) ∈ (maximalHessian K hnu z₀ A' hA' hreg').graph ↔
      (x,y - V.adjoint x) ∈ (maximalHessian K hnu z₀ A hA hreg).graph := by
  rw [native_maximal_graph_iff_compact_core, native_maximal_graph_iff_compact_core]
  exact forall_congr' fun u => real_inner_shift_iff V x y
    (compactCoreToH K z₀ hnu u)
    (compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u))
    (compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A' hA' hreg' u))
    (hcore u)

include hcore in
/-- Literal equality of the existing maximal domains, from an actual bounded
compact difference.  No new boundary condition or weak realization is used. -/
theorem native_maximal_domain_eq_of_core_bounded_difference :
    (maximalHessian K hnu z₀ A' hA' hreg').domain =
      (maximalHessian K hnu z₀ A hA hreg).domain := by
  ext x
  rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y - V.adjoint x,
      (native_maximal_graph_iff_of_core_bounded_difference
        K hnu z₀ A hA hreg A' hA' hreg' V hcore x y).mp hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨y + V.adjoint x, ?_⟩
    apply (native_maximal_graph_iff_of_core_bounded_difference
      K hnu z₀ A hA hreg A' hA' hreg' V hcore x (y + V.adjoint x)).mpr
    simpa only [add_sub_cancel_right] using hy

include hcore in
/-- The original maximal partial-map outputs obey the corresponding actual
adjoint-multiplier formula on their common literal domain. -/
theorem native_maximal_output_of_core_bounded_difference
    (x : H K nu)
    (hx : x ∈ (maximalHessian K hnu z₀ A hA hreg).domain)
    (hx' : x ∈ (maximalHessian K hnu z₀ A' hA' hreg').domain) :
    maximalHessian K hnu z₀ A' hA' hreg' ⟨x,hx'⟩ =
      maximalHessian K hnu z₀ A hA hreg ⟨x,hx⟩ + V.adjoint x := by
  have hm : (x, maximalHessian K hnu z₀ A hA hreg ⟨x,hx⟩ + V.adjoint x) ∈
      (maximalHessian K hnu z₀ A' hA' hreg').graph := by
    apply (native_maximal_graph_iff_of_core_bounded_difference
      K hnu z₀ A hA hreg A' hA' hreg' V hcore x _).mpr
    simpa only [add_sub_cancel_right] using
      (maximalHessian K hnu z₀ A hA hreg).mem_graph ⟨x,hx⟩
  exact ((LinearPMap.image_iff hx').mpr hm).symm

include hcore in
/-- Actual bounded core transport preserves minimal=maximal.  A proved
baseline equality remains an explicit premise in either direction. -/
theorem native_minimal_eq_maximal_iff_of_core_bounded_difference :
    (minimalHessian K hnu z₀ A' hA' hreg' = maximalHessian K hnu z₀ A' hA' hreg') ↔
      (minimalHessian K hnu z₀ A hA hreg = maximalHessian K hnu z₀ A hA hreg) := by
  have hmin := native_minimal_domain_eq_of_core_bounded_difference
    K hnu z₀ A hA hreg A' hA' hreg' V hcore
  have hmax := native_maximal_domain_eq_of_core_bounded_difference
    K hnu z₀ A hA hreg A' hA' hreg' V hcore
  constructor
  · intro he
    apply LinearPMap.eq_of_le_of_domain_eq (minimalHessian_le_maximal K hnu z₀ A hA hreg)
    rw [← hmin, ← hmax, he]
  · intro he
    apply LinearPMap.eq_of_le_of_domain_eq (minimalHessian_le_maximal K hnu z₀ A' hA' hreg')
    rw [hmin, hmax, he]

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
/-- Genuine equal-real-residue collars imply equality of the actual maximal
domains.  The bounded multiplier is constructed, not an input hypothesis. -/
theorem native_sameHolonomy_maximal_domain_eq :
    (maximalHessian K hnu z₀ A' hA' hreg').domain =
      (maximalHessian K hnu z₀ A hA hreg).domain := by
  obtain ⟨C,hC,W,hW,hWcore⟩ := native_sameHolonomy_bounded_core_difference
    K hnu z₀ A A' hA hA' hreg hreg' omega beta beta' hbeta hbeta' R hR hcollar hcollar'
  exact native_maximal_domain_eq_of_core_bounded_difference
    K hnu z₀ A hA hreg A' hA' hreg' W hWcore

include hbeta hbeta' hR hcollar hcollar' in
/-- The actual equal-real-residue connection reduction for minimal=maximal.
This equivalence retains the separately required reference baseline proof. -/
theorem native_sameHolonomy_minimal_eq_maximal_iff :
    (minimalHessian K hnu z₀ A' hA' hreg' = maximalHessian K hnu z₀ A' hA' hreg') ↔
      (minimalHessian K hnu z₀ A hA hreg = maximalHessian K hnu z₀ A hA hreg) := by
  obtain ⟨C,hC,W,hW,hWcore⟩ := native_sameHolonomy_bounded_core_difference
    K hnu z₀ A A' hA hA' hreg hreg' omega beta beta' hbeta hbeta' R hR hcollar hcollar'
  exact native_minimal_eq_maximal_iff_of_core_bounded_difference
    K hnu z₀ A hA hreg A' hA' hreg' W hWcore

end KnotHolonomy.Dots.Development.FixedConeBridge
