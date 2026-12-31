import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveOverlap

/-!
# An actual continuous primitive-cover section glues an actual smooth primitive

The global section is explicitly reconstructed in the existing native vector
bundle. Its smoothness and native derivative equation follow from local constants
of the tagged discrete correction bundle. The hypothesis of a covering section
will be discharged by monodromy, not supplied as a final exactness certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Bundle Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff 𝓘(ℝ, E) ∞]
  (q : ι → M → F)
  (hlinear : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x.val))
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val))

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

local instance gluingLocalTriv_memAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- The actual corrected primitive in the native distinguished fiber coordinate. -/
def primitiveGluedSection (c : M → DiscretePrimitiveFiber F) (x : M) : Z.Fiber x :=
  show F from q (Z.indexAt x) x + (c x).value

/-- Actual affine transition cancellation makes the corrected primitive a genuine
section in every local vector-bundle chart. -/
theorem sectionCoordinate_primitiveGluedSection (c : M → DiscretePrimitiveFiber F)
    (i : ι) (x : M) :
    sectionCoordinate Z i (primitiveGluedSection Z q c) x = q i x +
      (((primitiveTorsorCore Z q hlinear hshift).localTriv i
        (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)).2).value := by
  change Z.coordChange (Z.indexAt x) i x (q (Z.indexAt x) x + (c x).value) =
    q i x + (Z.coordChange (Z.indexAt x) i x (c x).value -
      (q i x - Z.coordChange (Z.indexAt x) i x (q (Z.indexAt x) x)))
  rw [map_add]
  abel

/-- Continuity in the actual correction-cover topology gives constant local
correction coordinates. No global continuity of the raw chosen coordinates is assumed. -/
theorem correction_local_germ (c : M → DiscretePrimitiveFiber F)
    (hc : Continuous (fun x => (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)))
    (i : ι) {x : M} (hx : x ∈ Z.baseSet i) :
    ∀ᶠ y in 𝓝 x,
      ((primitiveTorsorCore Z q hlinear hshift).localTriv i
        (⟨y, c y⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)).2 =
      ((primitiveTorsorCore Z q hlinear hshift).localTriv i
        (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)).2 := by
  let e := (primitiveTorsorCore Z q hlinear hshift).localTriv i
  have he : ContinuousAt e (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hx)
  have hcomp : ContinuousAt
      (fun y : M => e (⟨y, c y⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)) x :=
    he.comp (f := fun y : M => (⟨y, c y⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace))
      hc.continuousAt
  have hcoord := hcomp.snd
  exact hcoord.preimage_mem_nhds
    ((isOpen_discrete { (e (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)).2 }).mem_nhds rfl)

/-- The actual local coordinate is a primitive function plus an actual constant germ. -/
theorem primitiveGluedSection_coordinate_germ (c : M → DiscretePrimitiveFiber F)
    (hc : Continuous (fun x => (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)))
    (i : ι) {x : M} (hx : x ∈ Z.baseSet i) :
    sectionCoordinate Z i (primitiveGluedSection Z q c) =ᶠ[𝓝 x]
      (fun y => q i y +
        (((primitiveTorsorCore Z q hlinear hshift).localTriv i
          (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)).2).value) := by
  filter_upwards [correction_local_germ Z q hlinear hshift c hc i hx] with y hy
  rw [sectionCoordinate_primitiveGluedSection Z q hlinear hshift c i y, hy]

/-- Genuine native smoothness of the explicitly glued section follows from local
primitive smoothness and continuity of the actual discrete-cover section. -/
theorem primitiveGluedSection_contMDiff
    (hq : ∀ i x, x ∈ Z.baseSet i → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (q i) x)
    (c : M → DiscretePrimitiveFiber F)
    (hc : Continuous (fun x => (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace))) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, primitiveGluedSection Z q c x⟩ : Z.TotalSpace)) := by
  intro x
  apply ((Z.localTriv (Z.indexAt x)).contMDiffAt_section_iff (Z.mem_baseSet_at x)).mpr
  exact ((hq (Z.indexAt x) x (Z.mem_baseSet_at x)).add contMDiffAt_const).congr_of_eventuallyEq
    (primitiveGluedSection_coordinate_germ Z q hlinear hshift c hc (Z.indexAt x) (Z.mem_baseSet_at x))

/-- The actual native derivative of the glued primitive equals the original form.
The global exactness conclusion is proved from, rather than placed into, the input. -/
theorem primitiveGluedSection_covariantDerivative
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (hq : ∀ i x, x ∈ Z.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B x)
    (c : M → DiscretePrimitiveFiber F)
    (hc : Continuous (fun x => (⟨x, c x⟩ : (primitiveTorsorCore Z q hlinear hshift).TotalSpace)))
    (x : M) : coreChartConnection 𝓘(ℝ, E) Z (primitiveGluedSection Z q c) x = B x := by
  change mvfderiv 𝓘(ℝ, E) (sectionCoordinate Z (Z.indexAt x) (primitiveGluedSection Z q c)) x = B x
  rw [mvfderiv_eq_of_eventuallyEq 𝓘(ℝ, E)
      (primitiveGluedSection_coordinate_germ Z q hlinear hshift c hc (Z.indexAt x) (Z.mem_baseSet_at x)),
    mvfderiv_fun_add (hq (Z.indexAt x) x (Z.mem_baseSet_at x)) mdifferentiableAt_const,
    mvfderiv_const, add_zero,
    primitive_coordinate_derivative Z hZ (Z.indexAt x) (q (Z.indexAt x))
      (Z.mem_baseSet_at x) (hq (Z.indexAt x) x (Z.mem_baseSet_at x)) (B x)
      (hB (Z.indexAt x) x (Z.mem_baseSet_at x))]
  ext w
  exact Z.coordChange_self (Z.indexAt x) x (Z.mem_baseSet_at x) (B x w)

end KnotHolonomy.Dots.Development.FlatCorrespondence
