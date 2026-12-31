import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyFundamentalBundle
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge

/-! Actual temporal anchor forms of the representation family. They are defined
using the existing native gauge transform of zero, so the derivative is genuine.
Their transition law follows from the actual full-group cocycle and native gauge
composition, rather than a prescribed connection compatibility certificate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {T : Type*} [TopologicalSpace T] {ι : Type*} {b : X}
  (C : SimplyConnectedOpenCover X ι) (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : T → (FundamentalGroup X b →* SU2))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H T]
  (J : ModelWithCorners ℝ E H) [J.Boundaryless]
  (hρ : ∀ γ, MDifferentiable J 𝓘(ℝ, Matrix2) (fun t => (ρ t γ : Matrix2)))

/-- The actual inverse transition from an anchor chart, applied as a genuine
native SU2 gauge to zero on the parameter manifold. -/
def familyTemporalAnchorForm (i k : ι) (x : X) : TangentMatrixForm J (M := T) :=
  manifoldGaugeTransform J 0 (fun t => (familyRepresentationTransition C p ρ i k (x, t))⁻¹)

include hρ in
/-- Pointwise temporal differentiability of every actual overlap word. -/
theorem familyTransition_temporal_mdifferentiable (i j : ι) (x : X) :
    MDifferentiable J 𝓘(ℝ, Matrix2)
      (fun t => (familyRepresentationTransition (G := SU2) C p ρ i j (x, t) : Matrix2)) :=
  by
    simpa only [familyRepresentationTransition, representationTransition] using!
      hρ (frameChangeLoop (localFrameAt p (C.simplyConnected i) x)
        (localFrameAt p (C.simplyConnected j) x))

include hρ in
/-- The anchor form is literally g_ik inverse times its native time derivative.
This establishes its sign directly in the existing tangent-form convention. -/
theorem familyTemporalAnchorForm_apply (i k : ι) (x : X) (t : T) (v : TangentSpace J t) :
    familyTemporalAnchorForm C p ρ J i k x t v =
      ((familyRepresentationTransition C p ρ i k (x, t))⁻¹ : SU2) *
        mvfderiv J (fun s => (familyRepresentationTransition (G := SU2) C p ρ i k (x, s) : Matrix2)) t v := by
  let g := fun s => familyRepresentationTransition C p ρ i k (x, s)
  have hg := familyTransition_temporal_mdifferentiable C p ρ J hρ i k x
  change manifoldGaugeTransform J 0 (fun s => (g s)⁻¹) t v = _
  rw [manifoldGaugeTransform_apply, su2Inverse_mvfderiv_apply J g v (hg t)]
  have hi : (((g t)⁻¹ : SU2) : Matrix2) * (g t : Matrix2) = 1 := by
    change (((g t)⁻¹ * g t : SU2) : Matrix2) = 1
    simp
  rw [inv_inv]
  change (((g t)⁻¹ : SU2) : Matrix2) * 0 * (g t : Matrix2) -
      (-((((g t)⁻¹ : SU2) : Matrix2) * mvfderiv J (fun s => (g s : Matrix2)) t v *
        ((g t)⁻¹ : SU2))) * (g t : Matrix2) =
      (((g t)⁻¹ : SU2) : Matrix2) * mvfderiv J (fun s => (g s : Matrix2)) t v
  simp only [mul_zero, zero_mul, neg_mul, sub_neg_eq_add, zero_add, mul_assoc, hi, mul_one]

include hρ in
/-- Genuine differentiability and full SU2 tangency prove the coefficient range. -/
theorem familyTemporalAnchorForm_mem_su2 (i k : ι) (x : X) (t : T) (v : TangentSpace J t) :
    familyTemporalAnchorForm C p ρ J i k x t v ∈ su2 := by
  apply manifoldGaugeTransform_mem_su2 J 0
    (fun s => (familyRepresentationTransition C p ρ i k (x, s))⁻¹) t v su2.zero_mem
  exact su2Inverse_mdifferentiableAt J _
    (familyTransition_temporal_mdifferentiable C p ρ J hρ i k x t)

/-- The actual inverse transition identity determining the temporal gauge law. -/
theorem familyTransition_anchor_identity (i j k : ι) (x : X) (t : T) :
    familyRepresentationTransition C p ρ i j (x, t) *
      (familyRepresentationTransition C p ρ i k (x, t))⁻¹ =
      (familyRepresentationTransition C p ρ j k (x, t))⁻¹ := by
  rw [← familyRepresentationTransition_comp C p ρ i j k (x, t), mul_inv_rev,
    mul_inv_cancel_left]

include hρ in
/-- The exact local temporal transformation law is derived from the same native
gauge composition and full representation cocycle used by the family bundle. -/
theorem familyTemporalAnchorForm_gauge (i j k : ι) (x : X) :
    manifoldGaugeTransform J (familyTemporalAnchorForm C p ρ J i k x)
      (fun t => familyRepresentationTransition C p ρ i j (x, t)) =
      familyTemporalAnchorForm C p ρ J j k x := by
  have hg := familyTransition_temporal_mdifferentiable C p ρ J hρ i j x
  have hh := familyTransition_temporal_mdifferentiable C p ρ J hρ i k x
  have hm := manifoldGaugeTransform_mul J 0
    (fun t => familyRepresentationTransition C p ρ i j (x, t))
    (fun t => (familyRepresentationTransition C p ρ i k (x, t))⁻¹)
    hg (fun t => su2Inverse_mdifferentiableAt J _ (hh t))
  change manifoldGaugeTransform J (manifoldGaugeTransform J 0
    (fun t => (familyRepresentationTransition C p ρ i k (x, t))⁻¹))
    (fun t => familyRepresentationTransition C p ρ i j (x, t)) = _
  rw [← hm]
  have he : (fun t => familyRepresentationTransition C p ρ i j (x, t) *
      (familyRepresentationTransition C p ρ i k (x, t))⁻¹) =
      (fun t => (familyRepresentationTransition C p ρ j k (x, t))⁻¹) :=
    funext (familyTransition_anchor_identity C p ρ i j k x)
  rw [he]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
