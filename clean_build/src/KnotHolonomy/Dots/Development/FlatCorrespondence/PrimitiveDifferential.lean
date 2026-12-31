import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCorrectionSection
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential

/-!
# A genuine bundle one-form from actual smooth local primitives

Actual locally constant primitive differences make their native derivatives
transform linearly. The constructed form is a literal tangent-linear family in
the existing bundle, with true native Hom-section smoothness derived in charts.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Bundle Filter Manifold
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff 𝓘(ℝ, E) ∞]
  (q : ι → M → F)
  (hZ : ∀ i j x, x ∈ Z.baseSet i ∩ Z.baseSet j →
    ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val))
  (hq : ∀ i x, x ∈ Z.baseSet i → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (q i) x)
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- The actual local derivatives in the native distinguished fiber coordinates. -/
def primitiveDifferential (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x :=
  mvfderiv 𝓘(ℝ, E) (q (Z.indexAt x)) x

include hZ hshift hq in
/-- Genuine coordinate independence follows by differentiating the actual
constant-shift relation on an actual open overlap. -/
theorem primitiveDifferential_in_chart (i : ι) {x : M} (hx : x ∈ Z.baseSet i) :
    (Z.coordChange (Z.indexAt x) i x).comp (primitiveDifferential Z q x) =
      mvfderiv 𝓘(ℝ, E) (q i) x := by
  let j := Z.indexAt x
  have hj : x ∈ Z.baseSet j := Z.mem_baseSet_at x
  have hs := locallyConstant_open_germ ((Z.isOpen_baseSet j).inter (Z.isOpen_baseSet i))
    (primitiveShift Z q j i) (hshift j i) ⟨hj, hx⟩
  have he : q i =ᶠ[𝓝 x] (fun y => Z.coordChange j i x (q j y) + primitiveShift Z q j i x) := by
    filter_upwards [hZ j i x ⟨hj, hx⟩, hs] with y hy hy'
    have hh : q i y - Z.coordChange j i x (q j y) = primitiveShift Z q j i x := by
      rw [← hy]
      exact hy'
    exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  have hqj := (hq j x hj).mdifferentiableAt (by simp)
  have hf := (Z.coordChange j i x).differentiableAt.mdifferentiableAt.comp x hqj
  rw [mvfderiv_eq_of_eventuallyEq 𝓘(ℝ, E) he]
  change (Z.coordChange j i x).comp (mvfderiv 𝓘(ℝ, E) (q j) x) =
    mvfderiv 𝓘(ℝ, E) ((fun y => Z.coordChange j i x (q j y)) +
      (fun _ => primitiveShift Z q j i x)) x
  rw [mvfderiv_add (g := fun y => Z.coordChange j i x (q j y))
      (g' := fun _ => primitiveShift Z q j i x) hf mdifferentiableAt_const,
    mvfderiv_const, add_zero,
    clm_mvfderiv_comp 𝓘(ℝ, E) _ hqj]

include hZ hshift hq in
/-- Each actual local primitive section has exactly the constructed native derivative. -/
theorem primitiveDifferential_localPrimitive (i : ι) {x : M} (hx : x ∈ Z.baseSet i) :
    coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = primitiveDifferential Z q x := by
  rw [coreChartConnection_fromCoordinate 𝓘(ℝ, E) Z hZ i (q i) hx
    ((hq i x hx).mdifferentiableAt (by simp)),
    ← primitiveDifferential_in_chart Z q hZ hshift hq i hx]
  apply ContinuousLinearMap.ext
  intro v
  change Z.coordChange i (Z.indexAt x) x
    (Z.coordChange (Z.indexAt x) i x (primitiveDifferential Z q x v)) = primitiveDifferential Z q x v
  rw [Z.coordChange_comp (Z.indexAt x) i (Z.indexAt x) x
    ⟨⟨Z.mem_baseSet_at x, hx⟩, Z.mem_baseSet_at x⟩,
    Z.coordChange_self _ _ (Z.mem_baseSet_at x)]

include hZ hshift hq in
/-- Actual native Hom-bundle coordinates of the constructed form are the actual
native tangent coordinates of the local primitive derivative. -/
theorem primitiveDifferential_hom_coordinates (x y : M)
    (hy : y ∈ Z.baseSet (Z.indexAt x)) :
    ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) F Z.Fiber x y x y
      (primitiveDifferential Z q y) =
    inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, F) id (q (Z.indexAt x))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (q (Z.indexAt x))) x y := by
  have hc := primitiveDifferential_in_chart Z q hZ hshift hq (Z.indexAt x) hy
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun hc
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).symmL ℝ y v)
  have hmap : (trivializationAt F Z.Fiber x).continuousLinearMapAt ℝ y =
      Z.coordChange (Z.indexAt y) (Z.indexAt x) y := by
    apply ContinuousLinearMap.ext
    intro a
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ (Z.localTriv (Z.indexAt x)) hy a
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
    TangentBundle.continuousLinearMapAt_model_space, hmap, ContinuousLinearMap.comp_apply]
  exact he

include hZ hshift hq in
/-- Genuine C∞ of the actual native Hom(TM,V) section is derived from local
primitive regularity and the proved derivative transition law. -/
theorem primitiveDifferential_contMDiff :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x => (⟨x, primitiveDifferential Z q x⟩ :
        TotalSpace (E →L[ℝ] F) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x))) := by
  intro x
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] F) ∞
    (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) F Z.Fiber x y x y
      (primitiveDifferential Z q y)) x
  have hd := (hq (Z.indexAt x) x (Z.mem_baseSet_at x)).mfderiv_const (m := ∞) (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(Z.isOpen_baseSet (Z.indexAt x)).mem_nhds (Z.mem_baseSet_at x)] with y hy
  exact primitiveDifferential_hom_coordinates Z q hZ hshift hq x y hy

end KnotHolonomy.Dots.Development.FlatCorrespondence
