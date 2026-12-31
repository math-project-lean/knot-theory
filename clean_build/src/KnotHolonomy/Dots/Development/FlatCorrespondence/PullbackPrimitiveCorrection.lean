import KnotHolonomy.Dots.Development.FlatCorrespondence.PullbackRegularity
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveCorrectionSection

/-! Native primitives on an actual pullback bundle lift the original primitive cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Bundle Filter
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι) [Z.IsContMDiff 𝓘(ℝ, E) ∞]
  (f : ContMDiffMap 𝓘(ℝ, V) 𝓘(ℝ, E) N M ∞)
  (q : ι → M → F)
  (hlinear : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x.val))
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val))
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

/-- Actual correction to the original local primitives, over the actual map f. -/
def pullbackPrimitiveCorrectionMap (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) (x : N) :
    (primitiveTorsorCore Z q hlinear hshift).TotalSpace :=
  ⟨f x, ⟨(show F from σ x) - q (Z.indexAt (f x)) (f x)⟩⟩

/-- Its original-cover chart coordinate is the actual pulled-back primitive difference. -/
theorem pullbackPrimitiveCorrectionMap_chart
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x) (i : ι) (x : N) :
    (((primitiveTorsorCore Z q hlinear hshift).localTriv i
      (pullbackPrimitiveCorrectionMap Z f q hlinear hshift σ x)).2).value =
      pullbackSectionCoordinate 𝓘(ℝ, E) 𝓘(ℝ, V) Z f i σ x - q i (f x) := by
  change Z.coordChange (Z.indexAt (f x)) i (f x)
    ((show F from σ x) - q (Z.indexAt (f x)) (f x)) -
      (q i (f x) - Z.coordChange (Z.indexAt (f x)) i (f x) (q (Z.indexAt (f x)) (f x))) = _
  rw [map_sub]
  change _ = Z.coordChange (Z.indexAt (f x)) i (f x) (show F from σ x) - q i (f x)
  abel

/-- Native pullback primitive equality makes the actual local corrections constant. -/
theorem pullbackPrimitiveCorrection_locallyConstant
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (hq : ∀ i x, x ∈ Z.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B x)
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x)
    (hσ : MDifferentiable 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F))
      (fun x => (⟨x, σ x⟩ : TotalSpace F ((f : N → M) *ᵖ Z.Fiber))))
    (hexact : ∀ x, pullbackCoreConnection 𝓘(ℝ, E) 𝓘(ℝ, V) Z f σ x =
      pullbackBundleForm 𝓘(ℝ, E) 𝓘(ℝ, V) Z f B x) (i : ι) :
    IsLocallyConstant (fun x : f ⁻¹' Z.baseSet i =>
      pullbackSectionCoordinate 𝓘(ℝ, E) 𝓘(ℝ, V) Z f i σ x.val - q i (f x.val)) := by
  have hc (x : N) (hx : f x ∈ Z.baseSet i) :
      MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F) (pullbackSectionCoordinate 𝓘(ℝ, E) 𝓘(ℝ, V) Z f i σ) x :=
    (((Z.localTriv i).pullback f).mdifferentiableAt_section_iff 𝓘(ℝ, V) σ hx).mp (hσ x)
  have hqf (x : N) (hx : f x ∈ Z.baseSet i) :
      MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F) ((q i) ∘ f) x :=
    (hq i (f x) hx).comp x (f.contMDiff.mdifferentiable (by simp) x)
  apply locallyConstant_on_of_mvfderiv_zero (E := V)
    ((Z.isOpen_baseSet i).preimage f.contMDiff.continuous)
    (fun x => pullbackSectionCoordinate 𝓘(ℝ, E) 𝓘(ℝ, V) Z f i σ x - ((q i) ∘ f) x)
  · intro x hx
    exact (hc x hx).sub (hqf x hx)
  · intro x hx
    rw [mvfderiv_fun_sub (hc x hx) (hqf x hx),
      ← pullbackCoreConnection_in_chart 𝓘(ℝ, E) 𝓘(ℝ, V) Z f hZ σ i hx (hσ x), hexact x,
      mvfderiv_comp x (hq i (f x) hx) (f.contMDiff.mdifferentiable (by simp) x),
      primitive_coordinate_derivative Z hZ i (q i) hx (hq i (f x) hx) (B (f x)) (hB i (f x) hx)]
    change (Z.coordChange (Z.indexAt (f x)) i (f x)).comp
      ((B (f x)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f x)) -
      ((Z.coordChange (Z.indexAt (f x)) i (f x)).comp (B (f x))).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f x) = 0
    rw [ContinuousLinearMap.comp_assoc, sub_self]

/-- A genuine pullback primitive gives a continuous lift of f into the actual
original primitive cover, by actual local constancy rather than raw coordinate continuity. -/
theorem pullbackPrimitiveCorrectionMap_continuous
    (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (hq : ∀ i x, x ∈ Z.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B x)
    (σ : (x : N) → ((f : N → M) *ᵖ Z.Fiber) x)
    (hσ : MDifferentiable 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F))
      (fun x => (⟨x, σ x⟩ : TotalSpace F ((f : N → M) *ᵖ Z.Fiber))))
    (hexact : ∀ x, pullbackCoreConnection 𝓘(ℝ, E) 𝓘(ℝ, V) Z f σ x =
      pullbackBundleForm 𝓘(ℝ, E) 𝓘(ℝ, V) Z f B x) :
    Continuous (pullbackPrimitiveCorrectionMap Z f q hlinear hshift σ) := by
  apply continuous_discreteCurve_of_local_germs (primitiveTorsorCore Z q hlinear hshift)
    (pullbackPrimitiveCorrectionMap Z f q hlinear hshift σ) f.contMDiff.continuous
  intro x i hx
  have he := locallyConstant_open_germ ((Z.isOpen_baseSet i).preimage f.contMDiff.continuous)
    (fun y => pullbackSectionCoordinate 𝓘(ℝ, E) 𝓘(ℝ, V) Z f i σ y - q i (f y))
    (pullbackPrimitiveCorrection_locallyConstant Z f q hZ hq B hB σ hσ hexact i) hx
  filter_upwards [he] with y hy
  apply DiscretePrimitiveFiber.ext
  rw [pullbackPrimitiveCorrectionMap_chart, pullbackPrimitiveCorrectionMap_chart]
  exact hy

end KnotHolonomy.Dots.Development.FlatCorrespondence
