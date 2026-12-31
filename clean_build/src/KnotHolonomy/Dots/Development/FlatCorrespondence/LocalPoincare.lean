import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalSectionCalculus
import KnotHolonomy.Dots.Development.FlatCorrespondence.BundleFlatness
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Actual segment-integral primitives in flat bundle coordinates

The form input is the literal native dependent Hom(TM,E) family. Coordinates
are constructed by actual fiber trivialization and actual tangent pullback.
Primitives use Mathlib's actual Bochner curve integral and Poincare theorem.
Global twisted de Rham injectivity is a later gluing/monodromy result.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

section BundleCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Actual local coordinate realization of a literal bundle-valued native tangent one-form. -/
def coordinateBundleForm (i : ι)
    (B : (x : M) → TangentSpace I x →L[ℝ] Z.Fiber x) (φ : V → M) (x : V) : V →L[ℝ] F :=
  (Z.coordChange (Z.indexAt (φ x)) i (φ x)).comp
    ((B (φ x)).comp ((mfderiv 𝓘(ℝ, V) I φ x).comp
      (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap))

@[simp] theorem coordinateBundleForm_apply (i : ι)
    (B : (x : M) → TangentSpace I x →L[ℝ] Z.Fiber x) (φ : V → M) (x u : V) :
    coordinateBundleForm I Z i B φ x u =
      Z.coordChange (Z.indexAt (φ x)) i (φ x)
        (B (φ x) (mfderiv 𝓘(ℝ, V) I φ x ((NormedSpace.fromTangentSpace x).symm u))) := rfl

/-- Native covariant differentiation becomes actual ordinary exterior differentiation
in the constructed flat coordinates. No derivative/connection equality is assumed. -/
theorem coordinateBundleForm_nativeDerivative [IsManifold I ∞ M] [Z.IsContMDiff I ∞]
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (i : ι) (φ : V → M) (sectionField : (x : M) → Z.Fiber x) {x : V}
    (hx : φ x ∈ Z.baseSet i)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, sectionField y⟩ : Z.TotalSpace)) (φ x))
    (hφ : MDifferentiableAt 𝓘(ℝ, V) I φ x) :
    coordinateBundleForm I Z i (coreChartConnection I Z sectionField) φ x =
      fderiv ℝ (fun y => sectionCoordinate Z i sectionField (φ y)) x := by
  ext u
  exact coordinateBundleDerivative_eq_fderiv I Z hZ i φ sectionField hx hs hφ u

end BundleCoordinates

section ActualMatrixBridge
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Explicit adapter from the one shared actual matrix tangent-form carrier
into the native trivial-core dependent fiber family. -/
def trivialCoreFormOfMatrix (A : TangentMatrixForm I (M := M)) :
    (x : M) → TangentSpace I x →L[ℝ] (trivialVectorBundleCore ℝ M Matrix2 Unit).Fiber x := A

/-- The new dependent-bundle coordinate construction recovers the already sealed
canonical matrix pullback after the explicit adapter. -/
theorem coordinateBundleForm_trivialMatrix (A : TangentMatrixForm I (M := M))
    (φ : V → M) (x : V) :
    coordinateBundleForm I (trivialVectorBundleCore ℝ M Matrix2 Unit) ()
      (trivialCoreFormOfMatrix I A) φ x = coordinatePullback I A φ x := by
  ext u
  rfl

end ActualMatrixBridge

section IntegralPrimitive
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The actual radial-segment Bochner integral, not a supplied primitive. -/
def segmentPrimitive (form : V → V →L[ℝ] F) (a x : V) : F :=
  curveIntegral form (Path.segment a x)

/-- On a genuine convex open set, actual closedness gives the exact derivative
of the constructed segment-integral primitive. -/
theorem segmentPrimitive_hasFDerivAt {S : Set V} (hS : Convex ℝ S) (ho : IsOpen S)
    (form : V → V →L[ℝ] F) (hform : DifferentiableOn ℝ form S)
    (hclosed : ∀ x ∈ S, ∀ u v, fderiv ℝ form x u v = fderiv ℝ form x v u)
    {a x : V} (ha : a ∈ S) (hx : x ∈ S) :
    HasFDerivAt (segmentPrimitive form a) (form x) x := by
  apply HasFDerivWithinAt.hasFDerivAt (s := S) _ (ho.mem_nhds hx)
  exact hS.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    (fun y hy => ((hform y hy).differentiableAt (ho.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy u _ v _ => hclosed y hy u v) ha hx

/-- Smooth actual coefficients give a smooth actual primitive on that open set. -/
theorem segmentPrimitive_contDiffOn {S : Set V} (hS : Convex ℝ S) (ho : IsOpen S)
    (form : V → V →L[ℝ] F) (hform : ContDiffOn ℝ ∞ form S)
    (hclosed : ∀ x ∈ S, ∀ u v, fderiv ℝ form x u v = fderiv ℝ form x v u)
    {a : V} (ha : a ∈ S) : ContDiffOn ℝ ∞ (segmentPrimitive form a) S := by
  have hp (x : V) (hx : x ∈ S) :=
    segmentPrimitive_hasFDerivAt hS ho form (hform.differentiableOn (by simp)) hclosed ha hx
  apply (contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr
  refine ⟨fun x hx => (hp x hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact hform.congr (fun x hx => (hp x hx).fderiv)

/-- Differences of actual primitives with the same derivative are locally constant
on the actual open overlap; connectedness of the entire overlap is unnecessary. -/
theorem primitiveDifference_locallyConstant {S : Set V} (ho : IsOpen S)
    (f g : V → F) (hf : DifferentiableOn ℝ f S) (hg : DifferentiableOn ℝ g S)
    (hd : ∀ x ∈ S, fderiv ℝ f x = fderiv ℝ g x) :
    IsLocallyConstant (fun x : S => f x.val - g x.val) := by
  intro T
  have hopen : IsOpen (S ∩ (fun x => f x - g x) ⁻¹' T) :=
    ho.isOpen_inter_preimage_of_fderiv_eq_zero (hf.sub hg) (by
      intro x hx
      rw [fderiv_sub ((hf x hx).differentiableAt (ho.mem_nhds hx))
        ((hg x hx).differentiableAt (ho.mem_nhds hx)), hd x hx]
      exact sub_self _) T
  convert hopen.preimage continuous_subtype_val using 1
  ext x
  simp

end IntegralPrimitive
end KnotHolonomy.Dots.Development.FlatCorrespondence
