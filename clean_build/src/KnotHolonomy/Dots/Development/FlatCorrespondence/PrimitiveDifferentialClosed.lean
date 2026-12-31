import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveDifferential
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeFlatComplex

/-!
# Actual native closedness of the form constructed from local primitives

Local differentiation has already glued to a genuine smooth native Hom section.
In actual base charts its coefficients are the true derivative of the actual
local primitive. Symmetry of the second derivative proves genuine native D1=0.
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
include hZ hshift hq

/-- The constructed differential packaged on the existing actual native smooth Hom carrier. -/
def primitiveSmoothDifferential :
    ContMDiffSection 𝓘(ℝ, E) (E →L[ℝ] F) ∞
      (fun x : M => TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x) :=
  ⟨primitiveDifferential Z q, primitiveDifferential_contMDiff Z q hZ hshift hq⟩

/-- The literal coordinate form is the actual Frechet derivative of the actual
local primitive, including the true tangent derivative of the parametrization. -/
theorem primitiveDifferential_coordinate_eq_fderiv (i : ι) (φ : E → M) {x : E}
    (hi : φ x ∈ Z.baseSet i) (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) :
    coordinateBundleForm 𝓘(ℝ, E) Z i (primitiveDifferential Z q) φ x =
      fderiv ℝ (fun y => q i (φ y)) x := by
  have hs := sectionFromCoordinate_contMDiffAt 𝓘(ℝ, E) Z i (q i) hi (hq i (φ x) hi)
  have hd := coordinateBundleForm_nativeDerivative 𝓘(ℝ, E) Z hZ i φ
    (sectionFromCoordinate Z i (q i)) hi (hs.mdifferentiableAt (by simp)) hφ
  have he : (fun y => sectionCoordinate Z i (sectionFromCoordinate Z i (q i)) (φ y)) =ᶠ[𝓝 x]
      (fun y => q i (φ y)) := by
    filter_upwards [hφ.continuousAt.preimage_mem_nhds ((Z.isOpen_baseSet i).mem_nhds hi)] with y hy
    exact sectionCoordinate_fromCoordinate Z i (q i) hy
  rw [he.fderiv_eq] at hd
  unfold coordinateBundleForm at hd ⊢
  rw [primitiveDifferential_localPrimitive Z q hZ hshift hq i hi] at hd
  exact hd

/-- The coordinate derivative identity holds as an actual chart germ. -/
theorem primitiveDifferential_coordinate_eventuallyEq (i : ι) (a : M) {x : E}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) a).target)
    (hi : (extChartAt 𝓘(ℝ, E) a).symm x ∈ Z.baseSet i) :
    coordinateBundleForm 𝓘(ℝ, E) Z i (primitiveDifferential Z q) (extChartAt 𝓘(ℝ, E) a).symm =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fun z => q i ((extChartAt 𝓘(ℝ, E) a).symm z)) y) := by
  have hφ : ContinuousAt (extChartAt 𝓘(ℝ, E) a).symm x :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) a x hx).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a).mem_nhds hx)).continuousAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a).mem_nhds hx,
    hφ.preimage_mem_nhds ((Z.isOpen_baseSet i).mem_nhds hi)] with y hy hyi
  exact primitiveDifferential_coordinate_eq_fderiv Z q hZ hshift hq i _ hyi
    (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) a y hy).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) a).mem_nhds hy)).mdifferentiableAt (by simp))

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The constructed form is genuinely native covariantly closed. Actual
second-derivative symmetry proves the zero tensor in every true chart. -/
theorem primitiveSmoothDifferential_closed :
    nativeSmoothD1 (coreChartConnection 𝓘(ℝ, E) Z) (primitiveSmoothDifferential Z q hZ hshift hq) = 0 := by
  funext p
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  let x := extChartAt 𝓘(ℝ, E) p p
  have hx : x ∈ (extChartAt 𝓘(ℝ, E) p).target := mem_extChartAt_target p
  have hi : (extChartAt 𝓘(ℝ, E) p).symm x ∈ Z.baseSet (Z.indexAt p) := by
    simpa only [x, extChartAt_to_inv] using Z.mem_baseSet_at p
  have hf : ContDiffAt ℝ ∞ (fun y => q (Z.indexAt p) ((extChartAt 𝓘(ℝ, E) p).symm y)) x :=
    ((hq (Z.indexAt p) _ hi).comp x
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p x hx).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).mem_nhds hx))).contDiffAt
  have he := primitiveDifferential_coordinate_eventuallyEq Z q hZ hshift hq (Z.indexAt p) p hx hi
  have hC := (hf.fderiv_right (m := ∞) (by simp)).congr_of_eventuallyEq he
  have hB := (nativeSmoothOneForm_evaluation_contMDiff (primitiveSmoothDifferential Z q hZ hshift hq)).mdifferentiable (by simp)
  have hc := nativeCovariantExteriorDerivative_flat_chart 𝓘(ℝ, E) Z hZ (Z.indexAt p) p
    (primitiveDifferential Z q) hB hx hi (hC.differentiableAt (by simp))
    (mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p u)
    (mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p w)
  rw [he.fderiv_eq, (hf.isSymmSndFDerivAt (by simp)).eq, sub_self] at hc
  let value : M → F := fun y =>
    nativeSmoothD1 (coreChartConnection 𝓘(ℝ, E) Z) (primitiveSmoothDifferential Z q hZ hshift hq) y
      (nativeChartCoordinateField 𝓘(ℝ, E) p (mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p u) y)
      (nativeChartCoordinateField 𝓘(ℝ, E) p (mvfderiv 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) p w) y)
  change Z.coordChange (Z.indexAt ((extChartAt 𝓘(ℝ, E) p).symm x)) (Z.indexAt p)
    ((extChartAt 𝓘(ℝ, E) p).symm x) (value ((extChartAt 𝓘(ℝ, E) p).symm x)) = 0 at hc
  rw [show (extChartAt 𝓘(ℝ, E) p).symm x = p from extChartAt_to_inv (I := 𝓘(ℝ, E)) p,
    Z.coordChange_self _ _ (Z.mem_baseSet_at p)] at hc
  change value p = 0 at hc
  dsimp only [value] at hc
  rw [nativeChartCoordinateField_mvfderiv 𝓘(ℝ, E) p (mem_extChartAt_source p) u,
    nativeChartCoordinateField_mvfderiv 𝓘(ℝ, E) p (mem_extChartAt_source p) w] at hc
  exact hc

end KnotHolonomy.Dots.Development.FlatCorrespondence
