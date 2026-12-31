import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeBoundedRealization
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeReferenceCommonDomain

/-!
# Actual real reference Hessians on one fixed birth graph

The angular difference is controlled in the original graph norm using CP021's
proved native Hardy estimate.  It is never treated as an H-bounded multiplier.
The entire closed graph estimate follows from genuine compact-core density.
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

section Reference

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)
  {a b omega : ℝ} (ha : 0 < a) (hb : b < 1/2)
  (homega : omega ∈ Icc a b) (hgap : 1 < nu * boundaryGap a b)

/-- The original reference Hessian, as a bounded operator on the exact
birth graph.  Literal domain inclusion is supplied by native analysis. -/
def nativeReferenceHessian : NativeBirthGraphDomain K hnu z₀ a →L[ℝ] H K nu :=
  nativeGraphHessian K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
    (referenceConnection_contMDiff K omega)
    (native_reference_minimal_domain_eq K hnu z₀ ha hb homega
      (show a ∈ Icc a b from ⟨le_rfl, homega.1.trans homega.2⟩) hgap).le

include ha hb homega hgap in
/-- Membership is in the literal original partial-map domain. -/
theorem nativeReferenceHessian_mem_domain (u : NativeBirthGraphDomain K hnu z₀ a) :
    nativeBirthGraphValue K hnu z₀ a u ∈
      (minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)).domain :=
  (native_reference_minimal_domain_eq K hnu z₀ ha hb homega
    (show a ∈ Icc a b from ⟨le_rfl, homega.1.trans homega.2⟩) hgap).le
      (nativeGraphValue_mem_domain K hnu z₀ (referenceConnection K a)
        (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) u)

/-- Exact original value on every element of the completed graph carrier. -/
theorem nativeReferenceHessian_apply (u : NativeBirthGraphDomain K hnu z₀ a) :
    nativeReferenceHessian K hnu z₀ ha hb homega hgap u =
      minimalHessian K hnu z₀ (referenceConnection K omega)
        (referenceConnection_mem_su2 K omega) (referenceConnection_contMDiff K omega)
        ⟨nativeBirthGraphValue K hnu z₀ a u,
          nativeReferenceHessian_mem_domain K hnu z₀ ha hb homega hgap u⟩ := rfl

/-- Genuine compact-core value, with the actual native reference output. -/
theorem nativeReferenceHessian_core (u : compactSmoothCore K nu z₀) :
    nativeReferenceHessian K hnu z₀ ha hb homega hgap
        (nativeCompactCoreToGraph K hnu z₀ (referenceConnection K a)
          (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) u) =
      nativeReferenceOutputH K hnu z₀ omega u.val u.property :=
  nativeGraphHessian_core_native K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a)
    (referenceConnection K omega) (referenceConnection_mem_su2 K omega)
    (referenceConnection_contMDiff K omega) _ u

/-- The actual family graph norm is uniformly bounded by the fixed birth
graph norm, using the same proved interval constant for all real residues. -/
theorem nativeReferenceHessian_graph_norm_le (u : NativeBirthGraphDomain K hnu z₀ a) :
    max ‖nativeBirthGraphValue K hnu z₀ a u‖
      ‖nativeReferenceHessian K hnu z₀ ha hb homega hgap u‖ ≤
        nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b * ‖u‖ := by
  have hclosed : IsClosed {u : NativeBirthGraphDomain K hnu z₀ a |
      max ‖nativeBirthGraphValue K hnu z₀ a u‖
        ‖nativeReferenceHessian K hnu z₀ ha hb homega hgap u‖ ≤
          nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b * ‖u‖} :=
    isClosed_le ((nativeBirthGraphValue K hnu z₀ a).continuous.norm.max
      (nativeReferenceHessian K hnu z₀ ha hb homega hgap).continuous.norm)
      (continuous_const.mul continuous_norm)
  apply (closure_minimal (s := Set.range (nativeCompactCoreToGraph K hnu z₀
    (referenceConnection K a) (referenceConnection_mem_su2 K a)
      (referenceConnection_contMDiff K a))) ?_ hclosed)
    (nativeCompactCoreToGraph_denseRange K hnu z₀ (referenceConnection K a)
      (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) u)
  rintro x ⟨v,rfl⟩
  change max ‖nativeBirthGraphValue K hnu z₀ a _‖
    ‖nativeReferenceHessian K hnu z₀ ha hb homega hgap _‖ ≤ _
  rw [nativeReferenceHessian_core]
  exact nativeReference_compact_graph_norm_le K hnu z₀ ha hb
    (show a ∈ Icc a b from ⟨le_rfl, homega.1.trans homega.2⟩) homega hgap v

theorem nativeReferenceHessian_norm_le :
    ‖nativeReferenceHessian K hnu z₀ ha hb homega hgap‖ ≤
      nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (zero_le_one.trans (nativeReferenceGraphComparisonConstant_one_le K hnu z₀ hgap))
  intro u
  exact (le_max_right _ _).trans
    (nativeReferenceHessian_graph_norm_le K hnu z₀ ha hb homega hgap u)

/-- At birth the fixed-domain reference family is exactly the original
birth Hessian projection, including every closed-graph element. -/
theorem nativeReferenceHessian_birth (haJ : a ∈ Icc a b) :
    nativeReferenceHessian K hnu z₀ ha hb haJ hgap = nativeBirthGraphOutput K hnu z₀ a :=
  nativeGraphHessian_self K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) _

/-- The reverse uniform comparison is also on the complete original graph,
and follows from CP021's genuine two-sided reference comparison. -/
theorem nativeReferenceHessian_graph_norm_lower (u : NativeBirthGraphDomain K hnu z₀ a) :
    ‖u‖ ≤ nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b *
      max ‖nativeBirthGraphValue K hnu z₀ a u‖
        ‖nativeReferenceHessian K hnu z₀ ha hb homega hgap u‖ := by
  have h := (native_reference_minimal_graph_norm_equiv K hnu z₀ ha hb
    (show a ∈ Icc a b from ⟨le_rfl,homega.1.trans homega.2⟩) homega hgap
    (nativeBirthGraphValue K hnu z₀ a u)
    (nativeGraphValue_mem_domain K hnu z₀ (referenceConnection K a)
      (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) u)
    (nativeReferenceHessian_mem_domain K hnu z₀ ha hb homega hgap u)).2
  change max ‖nativeBirthGraphValue K hnu z₀ a u‖
    ‖nativeBirthGraphOutput K hnu z₀ a u‖ ≤ _
  rw [nativeGraphOutput_eq_minimal, nativeReferenceHessian_apply]
  exact h

end Reference

/-- Explicit fixed-geometry Lipschitz constant.  The singular angular term
is measured by the proved graph factors and uniform reference comparison. -/
def nativeReferenceFamilyLipschitzConstant (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (a b : ℝ) : ℝ :=
  (nativeReferenceGraphRootFactor nu a b + nativeReferenceGraphValueFactor K hnu z₀ a b) *
    nativeReferenceGraphComparisonConstant K hnu z₀ a b

theorem nativeReferenceFamilyLipschitzConstant_nonneg (K : Representative) {nu a b : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (hgap : 1 < nu * boundaryGap a b) :
    0 ≤ nativeReferenceFamilyLipschitzConstant K hnu.ne' z₀ a b :=
  mul_nonneg (add_nonneg (nativeReferenceGraphRootFactor_nonneg hnu hgap)
    (nativeReferenceGraphValueFactor_nonneg K hnu z₀ hgap))
    (zero_le_one.trans (nativeReferenceGraphComparisonConstant_one_le K hnu z₀ hgap))

/-- Parameter difference estimate on arbitrary elements of the same actual
birth graph.  It is obtained from the genuine native compact-core estimate. -/
theorem nativeReferenceHessian_sub_apply_norm_le (K : Representative) {nu a b omega omega' : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2)
    (homega : omega ∈ Icc a b) (homega' : omega' ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) (u : NativeBirthGraphDomain K hnu z₀ a) :
    ‖nativeReferenceHessian K hnu z₀ ha hb homega' hgap u -
      nativeReferenceHessian K hnu z₀ ha hb homega hgap u‖ ≤
        (nativeReferenceFamilyLipschitzConstant K hnu.ne' z₀ a b * |omega'-omega|) * ‖u‖ := by
  let T := nativeReferenceHessian K hnu z₀ ha hb homega hgap
  let S := nativeReferenceHessian K hnu z₀ ha hb homega' hgap
  let i := nativeBirthGraphValue K hnu z₀ a
  let alpha := nativeReferenceGraphRootFactor nu a b
  let beta := nativeReferenceGraphValueFactor K hnu.ne' z₀ a b
  let C := nativeReferenceGraphComparisonConstant K hnu.ne' z₀ a b
  let Q := nativeReferenceFamilyLipschitzConstant K hnu.ne' z₀ a b
  have hA : 0 ≤ alpha := nativeReferenceGraphRootFactor_nonneg hnu hgap
  have hB : 0 ≤ beta := nativeReferenceGraphValueFactor_nonneg K hnu z₀ hgap
  have hclosed : IsClosed {u : NativeBirthGraphDomain K hnu z₀ a |
      ‖S u - T u‖ ≤ (Q * |omega'-omega|) * ‖u‖} :=
    isClosed_le (S.continuous.sub T.continuous).norm (continuous_const.mul continuous_norm)
  apply (closure_minimal (s := Set.range (nativeCompactCoreToGraph K hnu z₀
    (referenceConnection K a) (referenceConnection_mem_su2 K a)
      (referenceConnection_contMDiff K a))) ?_ hclosed)
    (nativeCompactCoreToGraph_denseRange K hnu z₀ (referenceConnection K a)
      (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) u)
  rintro x ⟨v,rfl⟩
  let w := nativeCompactCoreToGraph K hnu z₀ (referenceConnection K a)
    (referenceConnection_mem_su2 K a) (referenceConnection_contMDiff K a) v
  change ‖S w - T w‖ ≤ (Q * |omega'-omega|) * ‖w‖
  have hd : ‖S w - T w‖ ≤ |omega'-omega| * (alpha * ‖T w‖ + beta * ‖i w‖) := by
    have h := nativeReferenceDifferenceH_graph_le K hnu z₀ ha hb homega hgap
      omega' v.val v.property
    change ‖nativeReferenceOutputH K hnu z₀ omega' v.val v.property -
      nativeReferenceOutputH K hnu z₀ omega v.val v.property‖ ≤ _ at h
    simp only [S,T,w,i,nativeReferenceHessian_core,nativeBirthGraphValue,
      nativeCompactCoreToGraph_value]
    change ‖nativeReferenceOutputH K hnu z₀ omega' v.val v.property -
      nativeReferenceOutputH K hnu z₀ omega v.val v.property‖ ≤ |omega'-omega| *
        (nativeReferenceGraphRootFactor nu a b * ‖nativeReferenceOutputH K hnu z₀ omega v.val v.property‖ +
          nativeReferenceGraphValueFactor K hnu.ne' z₀ a b *
            ‖toH K nu z₀ (smoothNativeField K v.val)
              (smoothNativeField_memL2 K hnu z₀ v.val v.property)‖)
    exact h
  have hs : alpha * ‖T w‖ + beta * ‖i w‖ ≤
      (alpha+beta) * max ‖i w‖ ‖T w‖ := by
    calc
      _ ≤ alpha * max ‖i w‖ ‖T w‖ + beta * max ‖i w‖ ‖T w‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hB)
      _ = _ := by ring
  have hg : max ‖i w‖ ‖T w‖ ≤ C * ‖w‖ :=
    nativeReferenceHessian_graph_norm_le K hnu z₀ ha hb homega hgap w
  calc
    ‖S w - T w‖ ≤ |omega'-omega| * (alpha * ‖T w‖ + beta * ‖i w‖) := hd
    _ ≤ |omega'-omega| * ((alpha+beta) * max ‖i w‖ ‖T w‖) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ ≤ |omega'-omega| * ((alpha+beta) * (C * ‖w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (add_nonneg hA hB))
        (abs_nonneg _)
    _ = (Q * |omega'-omega|) * ‖w‖ := by
      dsimp only [Q,nativeReferenceFamilyLipschitzConstant,alpha,beta,C]
      ring

/-- Operator norm Lipschitz estimate on the entire real holonomy interval,
in one unchanged source Banach space and one unchanged native Hilbert space. -/
theorem nativeReferenceHessian_sub_norm_le (K : Representative) {nu a b omega omega' : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2)
    (homega : omega ∈ Icc a b) (homega' : omega' ∈ Icc a b)
    (hgap : 1 < nu * boundaryGap a b) :
    ‖nativeReferenceHessian K hnu z₀ ha hb homega' hgap -
      nativeReferenceHessian K hnu z₀ ha hb homega hgap‖ ≤
        nativeReferenceFamilyLipschitzConstant K hnu.ne' z₀ a b * |omega'-omega| := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (nativeReferenceFamilyLipschitzConstant_nonneg K hnu z₀ hgap) (abs_nonneg _))
  intro u
  exact nativeReferenceHessian_sub_apply_norm_le K hnu z₀ ha hb homega homega' hgap u

/-- The reference family as a map of the actual closed real interval, with
one unchanged birth graph as its source at every parameter. -/
def nativeReferenceIntervalFamily (K : Representative) {nu a b : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2)
    (hgap : 1 < nu * boundaryGap a b) (omega : Icc a b) :
    NativeBirthGraphDomain K hnu z₀ a →L[ℝ] H K nu :=
  nativeReferenceHessian K hnu z₀ ha hb omega.property hgap

/-- A genuine operator-norm Lipschitz statement, in the interval's real
metric and the bounded operators' norm metric. -/
theorem nativeReferenceIntervalFamily_lipschitz (K : Representative) {nu a b : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2)
    (hgap : 1 < nu * boundaryGap a b) :
    LipschitzWith
      ⟨nativeReferenceFamilyLipschitzConstant K hnu.ne' z₀ a b,
        nativeReferenceFamilyLipschitzConstant_nonneg K hnu z₀ hgap⟩
      (nativeReferenceIntervalFamily K hnu z₀ ha hb hgap) := by
  apply LipschitzWith.of_dist_le_mul
  intro omega omega'
  rw [dist_eq_norm,Subtype.dist_eq,Real.dist_eq]
  change ‖nativeReferenceHessian K hnu z₀ ha hb omega.property hgap -
    nativeReferenceHessian K hnu z₀ ha hb omega'.property hgap‖ ≤
      nativeReferenceFamilyLipschitzConstant K hnu.ne' z₀ a b * |(omega : ℝ) - (omega' : ℝ)|
  exact nativeReferenceHessian_sub_norm_le K hnu z₀ ha hb omega'.property omega.property hgap

/-- Uniform continuity is for the actual real-parameter reference family
in operator norm, including both endpoints of the interval. -/
theorem nativeReferenceIntervalFamily_uniformContinuous (K : Representative) {nu a b : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (ha : 0 < a) (hb : b < 1/2)
    (hgap : 1 < nu * boundaryGap a b) :
    UniformContinuous (nativeReferenceIntervalFamily K hnu z₀ ha hb hgap) :=
  (nativeReferenceIntervalFamily_lipschitz K hnu z₀ ha hb hgap).uniformContinuous

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
