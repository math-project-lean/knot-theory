import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveGlobalExactness

/-!
# A genuine global primitive constructs a continuous correction-cover section

Actual equal native derivatives make the local correction functions locally
constant. This proves continuity in the tagged affine-cover topology; raw global
fiber coordinates are never presumed continuous.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Bundle Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- Local constancy on an actual open subtype gives an ambient constant germ. -/
theorem locallyConstant_open_germ {X A : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) (f : X → A)
    (hf : IsLocallyConstant (fun x : U => f x.val)) {x : X} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have ho := hU.isOpenMap_subtype_val _ (hf {f x})
  have hm : x ∈ Subtype.val '' ((fun y : U => f y.val) ⁻¹' {f x}) :=
    ⟨⟨x, hx⟩, rfl, rfl⟩
  filter_upwards [ho.mem_nhds hm] with y hy
  rcases hy with ⟨z, hz, rfl⟩
  exact hz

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
local instance correctionLocalTriv_memAtlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- Actual pointwise correction to the supplied local primitive functions. -/
def primitiveCorrectionMap (sectionField : (x : M) → Z.Fiber x) (x : M) :
    (primitiveTorsorCore Z q hlinear hshift).TotalSpace :=
  ⟨x, ⟨(show F from sectionField x) - q (Z.indexAt x) x⟩⟩

/-- Its actual affine-cover coordinate is the genuine local primitive difference. -/
theorem primitiveCorrectionMap_chart (sectionField : (x : M) → Z.Fiber x) (i : ι) (x : M) :
    (((primitiveTorsorCore Z q hlinear hshift).localTriv i
      (primitiveCorrectionMap Z q hlinear hshift sectionField x)).2).value =
      sectionCoordinate Z i sectionField x - q i x := by
  change Z.coordChange (Z.indexAt x) i x ((show F from sectionField x) - q (Z.indexAt x) x) -
    (q i x - Z.coordChange (Z.indexAt x) i x (q (Z.indexAt x) x)) =
      Z.coordChange (Z.indexAt x) i x (show F from sectionField x) - q i x
  rw [map_sub]
  abel

/-- Actual primitive equality forces local constancy of the correction in every chart. -/
theorem primitiveCorrection_locallyConstant
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (hq : ∀ i x, x ∈ Z.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B x)
    (sectionField : (x : M) → Z.Fiber x)
    (hsection : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x => (⟨x, sectionField x⟩ : Z.TotalSpace)))
    (hexact : ∀ x, coreChartConnection 𝓘(ℝ, E) Z sectionField x = B x) (i : ι) :
    IsLocallyConstant (fun x : Z.baseSet i => sectionCoordinate Z i sectionField x.val - q i x.val) := by
  have hc (x : M) (hx : x ∈ Z.baseSet i) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (sectionCoordinate Z i sectionField) x :=
    ((Z.localTriv i).mdifferentiableAt_section_iff 𝓘(ℝ, E) sectionField hx).mp (hsection x)
  apply locallyConstant_on_of_mvfderiv_zero (E := E) (Z.isOpen_baseSet i)
    (fun x => sectionCoordinate Z i sectionField x - q i x)
  · intro x hx
    exact (hc x hx).sub (hq i x hx)
  · intro x hx
    rw [mvfderiv_fun_sub (hc x hx) (hq i x hx),
      ← coreChartConnection_in_chart 𝓘(ℝ, E) Z hZ sectionField i hx (hsection x), hexact x,
      primitive_coordinate_derivative Z hZ i (q i) hx (hq i x hx) (B x) (hB i x hx), sub_self]

/-- A genuine native primitive determines a continuous section of the actual
primitive cover. This is a theorem, not an assumed exactness certificate. -/
theorem primitiveCorrectionMap_continuous
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (hq : ∀ i x, x ∈ Z.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B x)
    (sectionField : (x : M) → Z.Fiber x)
    (hsection : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x => (⟨x, sectionField x⟩ : Z.TotalSpace)))
    (hexact : ∀ x, coreChartConnection 𝓘(ℝ, E) Z sectionField x = B x) :
    Continuous (primitiveCorrectionMap Z q hlinear hshift sectionField) := by
  apply continuous_discreteCurve_of_local_germs (primitiveTorsorCore Z q hlinear hshift)
    (primitiveCorrectionMap Z q hlinear hshift sectionField) continuous_id
  intro x i hx
  have he := locallyConstant_open_germ (Z.isOpen_baseSet i)
    (fun y => sectionCoordinate Z i sectionField y - q i y)
    (primitiveCorrection_locallyConstant Z q hZ hq B hB sectionField hsection hexact i) hx
  filter_upwards [he] with y hy
  apply DiscretePrimitiveFiber.ext
  rw [primitiveCorrectionMap_chart, primitiveCorrectionMap_chart]
  exact hy

end KnotHolonomy.Dots.Development.FlatCorrespondence
