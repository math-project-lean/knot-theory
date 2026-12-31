import KnotHolonomy.Dots.Development.FlatCorrespondence.LocalPoincare

/-!
# Native local primitives on actual convex base charts

The primitive is constructed by an actual segment integral in a genuine base
chart and then reconstructed as a section of the existing native bundle.
The conclusion is equality with the actual native covariant derivative.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Bundle Filter Function Manifold
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff I ∞]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Actual inverse-chart differentiation, retaining the explicit equality cast
between the two basepoints in the tangent bundle. -/
theorem chart_inverse_mfderiv (e : OpenPartialHomeomorph M V) {x : M} (hx : x ∈ e.source)
    (he : MDifferentiableAt I 𝓘(ℝ, V) e x)
    (hei : MDifferentiableAt 𝓘(ℝ, V) I e.symm (e x)) (w : TangentSpace I x) :
    mfderiv 𝓘(ℝ, V) I e.symm (e x) (mfderiv I 𝓘(ℝ, V) e x w) =
      tangentSpaceCast I x (e.symm (e x)) w := by
  have hlocal : (e.symm ∘ e) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) (fun y hy => e.left_inv hy)
  have hd := hlocal.mfderiv_eq (I := I) (I' := I)
  rw [mfderiv_comp x hei he, mfderiv_id] at hd
  exact DFunLike.congr_fun hd w

/-- Constructed primitive section, using the actual inverse bundle chart and
an actual radial-segment primitive in the actual convex base chart. -/
def localPrimitiveSection (i : ι) (e : OpenPartialHomeomorph M V)
    (B : (x : M) → TangentSpace I x →L[ℝ] Z.Fiber x) (a : V) :
    (x : M) → Z.Fiber x :=
  sectionFromCoordinate Z i
    (fun x => segmentPrimitive (coordinateBundleForm I Z i B e.symm) a (e x))

/-- The actual local primitive has native derivative equal to the original
bundle-valued one-form. All local geometric and closedness inputs remain explicit. -/
theorem localPrimitiveSection_covariantDerivative
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (i : ι) (e : OpenPartialHomeomorph M V)
    (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, V) I ∞ e.symm e.target)
    (hsource : e.source ⊆ Z.baseSet i) (hconvex : Convex ℝ e.target)
    (B : (x : M) → TangentSpace I x →L[ℝ] Z.Fiber x)
    (hB : DifferentiableOn ℝ (coordinateBundleForm I Z i B e.symm) e.target)
    (hclosed : ∀ q ∈ e.target, ∀ u v,
      fderiv ℝ (coordinateBundleForm I Z i B e.symm) q u v =
        fderiv ℝ (coordinateBundleForm I Z i B e.symm) q v u)
    {a : V} (ha : a ∈ e.target) {x : M} (hx : x ∈ e.source) :
    coreChartConnection I Z (localPrimitiveSection I Z i e B a) x = B x := by
  let form := coordinateBundleForm I Z i B e.symm
  let q := segmentPrimitive form a
  have hex := e.map_source hx
  have hq : HasFDerivAt q (form (e x)) (e x) :=
    segmentPrimitive_hasFDerivAt hconvex e.open_target form hB hclosed ha hex
  have hed : MDifferentiableAt I 𝓘(ℝ, V) e x :=
    ((he x hx).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have heid : MDifferentiableAt 𝓘(ℝ, V) I e.symm (e x) :=
    ((hei (e x) hex).contMDiffAt (e.open_target.mem_nhds hex)).mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F) q (e x) := hq.differentiableAt.mdifferentiableAt
  have hcomp : MDifferentiableAt I 𝓘(ℝ, F) (q ∘ e) x := hqd.comp x hed
  change coreChartConnection I Z (sectionFromCoordinate Z i (q ∘ e)) x = B x
  rw [coreChartConnection_fromCoordinate I Z hZ i (q ∘ e) (hsource hx) hcomp,
    mvfderiv_comp x hqd hed, mvfderiv_eq_fderiv, hq.fderiv]
  ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  change Z.coordChange i (Z.indexAt x) x
    (Z.coordChange (Z.indexAt (e.symm (e x))) i (e.symm (e x))
      (B (e.symm (e x)) (mfderiv 𝓘(ℝ, V) I e.symm (e x)
        ((NormedSpace.fromTangentSpace (e x)).symm
          ((NormedSpace.fromTangentSpace (e x)) (mfderiv I 𝓘(ℝ, V) e x w)))))) = B x w
  rw [ContinuousLinearEquiv.symm_apply_apply, chart_inverse_mfderiv I e hx hed heid]
  have hbase := e.left_inv hx
  have hb : B (e.symm (e x)) (tangentSpaceCast I x (e.symm (e x)) w) = B x w := by
    rw [hbase]
    rfl
  rw [hb, hbase,
    Z.coordChange_comp (Z.indexAt x) i (Z.indexAt x) x
      ⟨⟨Z.mem_baseSet_at x, hsource hx⟩, Z.mem_baseSet_at x⟩,
    Z.coordChange_self (Z.indexAt x) x (Z.mem_baseSet_at x)]

/-- Smooth actual coefficients produce an actual smooth primitive section on the chart. -/
theorem localPrimitiveSection_contMDiffAt (i : ι) (e : OpenPartialHomeomorph M V)
    (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hsource : e.source ⊆ Z.baseSet i) (hconvex : Convex ℝ e.target)
    (B : (x : M) → TangentSpace I x →L[ℝ] Z.Fiber x)
    (hB : ContDiffOn ℝ ∞ (coordinateBundleForm I Z i B e.symm) e.target)
    (hclosed : ∀ q ∈ e.target, ∀ u v,
      fderiv ℝ (coordinateBundleForm I Z i B e.symm) q u v =
        fderiv ℝ (coordinateBundleForm I Z i B e.symm) q v u)
    {a : V} (ha : a ∈ e.target) {x : M} (hx : x ∈ e.source) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, localPrimitiveSection I Z i e B a y⟩ : Z.TotalSpace)) x := by
  apply sectionFromCoordinate_contMDiffAt I Z i _ (hsource hx)
  have hq := segmentPrimitive_contDiffOn hconvex e.open_target
    (coordinateBundleForm I Z i B e.symm) hB hclosed ha
  have hqa := (hq (e x) (e.map_source hx)).contDiffAt
    (e.open_target.mem_nhds (e.map_source hx))
  exact hqa.contMDiffAt.comp x ((he x hx).contMDiffAt (e.open_source.mem_nhds hx))

end KnotHolonomy.Dots.Development.FlatCorrespondence
