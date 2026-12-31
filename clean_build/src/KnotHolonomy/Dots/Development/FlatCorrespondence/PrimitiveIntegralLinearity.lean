import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementPrimitiveCover

/-!
# Linearity of the actual coordinate pullback and Bochner segment primitive

Integrability is proved on each actual convex coordinate domain, before applying
linearity of the Bochner curve integral. No claim is made about primitive values
outside the chart where the analytic inputs hold.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter MeasureTheory
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Literal real linearity of the actual dependent one-form coordinate map. -/
theorem coordinateBundleForm_combination (i : ι)
    (B₁ B₂ : (x : M) → TangentSpace I x →L[ℝ] Z.Fiber x) (φ : V → M) (r s : ℝ) :
    coordinateBundleForm I Z i (r • B₁ + s • B₂) φ =
      r • coordinateBundleForm I Z i B₁ φ + s • coordinateBundleForm I Z i B₂ φ := by
  ext x u
  change Z.coordChange (Z.indexAt (φ x)) i (φ x)
    (r • B₁ (φ x) (mfderiv 𝓘(ℝ, V) I φ x ((NormedSpace.fromTangentSpace x).symm u)) +
      s • B₂ (φ x) (mfderiv 𝓘(ℝ, V) I φ x ((NormedSpace.fromTangentSpace x).symm u))) = _
  rw [map_add, map_smul, map_smul]
  rfl
end Coordinates

section Integral
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Continuous coefficients are genuinely integrable on every segment in their
actual convex domain. -/
theorem segmentPrimitive_integrable {S : Set V} (hS : Convex ℝ S)
    (form : V → V →L[ℝ] F) (hf : ContinuousOn form S) {a x : V} (ha : a ∈ S) (hx : x ∈ S) :
    CurveIntegrable form (Path.segment a x) := by
  apply curveIntegrable_segment.mpr
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (hf.comp (by fun_prop) (hS.mapsTo_lineMap ha hx)).clm_apply continuousOn_const

/-- Real linearity of the actual Bochner primitive on its legitimate convex domain. -/
theorem segmentPrimitive_combination {S : Set V} (hS : Convex ℝ S)
    (form₁ form₂ : V → V →L[ℝ] F) (h₁ : ContinuousOn form₁ S) (h₂ : ContinuousOn form₂ S)
    {a x : V} (ha : a ∈ S) (hx : x ∈ S) (r s : ℝ) :
    segmentPrimitive (r • form₁ + s • form₂) a x =
      r • segmentPrimitive form₁ a x + s • segmentPrimitive form₂ a x := by
  unfold segmentPrimitive
  rw [curveIntegral_add ((segmentPrimitive_integrable hS form₁ h₁ ha hx).smul)
    ((segmentPrimitive_integrable hS form₂ h₂ ha hx).smul), curveIntegral_smul, curveIntegral_smul]
end Integral

section Complement
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup (Complement K) b →* SU2)
local instance : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The chosen actual complement primitive is linear on each genuine local chart. -/
theorem complementPrimitiveFunction_combination (i : Complement K)
    (B₁ B₂ : (x : Complement K) → TangentSpace (𝓡 3) x →L[ℝ]
      (complementAdjointBundleCore K b p ρ).Fiber x)
    (h₁ : ContinuousOn (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B₁
      (complementFlatChart K i).symm) (complementFlatChart K i).target)
    (h₂ : ContinuousOn (coordinateBundleForm (𝓡 3) (complementAdjointBundleCore K b p ρ) i B₂
      (complementFlatChart K i).symm) (complementFlatChart K i).target)
    (r s : ℝ) {x : Complement K} (hx : x ∈ (complementFlatChart K i).source) :
    complementPrimitiveFunction K b p ρ i (r • B₁ + s • B₂) x =
      r • complementPrimitiveFunction K b p ρ i B₁ x + s • complementPrimitiveFunction K b p ρ i B₂ x := by
  unfold complementPrimitiveFunction
  rw [coordinateBundleForm_combination]
  exact segmentPrimitive_combination (complementFlatChart_target_convex K i) _ _ h₁ h₂
    (complementFlatChart_center_mem K i) ((complementFlatChart K i).map_source hx) r s
end Complement

end KnotHolonomy.Dots.Development.FlatCorrespondence
