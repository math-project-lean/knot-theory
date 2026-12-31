import KnotHolonomy.Dots.Development.FlatCorrespondence.ManifoldLocalConstancy
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveTorsor

/-! Actual primitive differences have locally constant affine overlap shifts,
derived from their actual native covariant derivatives and constant linear transitions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff
open Set Topology Bundle Filter
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} (Z : VectorBundleCore ℝ M F ι)
  (hZ : ∀ (i j : ι) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
    ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)

include hZ

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

/-- Recover the actual derivative of a local coordinate primitive from its
actual native primitive equation, by genuine inverse fiber transitions. -/
theorem primitive_coordinate_derivative (i : ι) (f : M → F) {x : M}
    (hx : x ∈ Z.baseSet i) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x)
    (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i f) x = B) :
    mvfderiv 𝓘(ℝ, E) f x = (Z.coordChange (Z.indexAt x) i x).comp B := by
  rw [coreChartConnection_fromCoordinate 𝓘(ℝ, E) Z hZ i f hx hf] at hB
  ext w
  have h := congrArg (Z.coordChange (Z.indexAt x) i x) (DFunLike.congr_fun hB w)
  change Z.coordChange (Z.indexAt x) i x
    (Z.coordChange i (Z.indexAt x) x (mvfderiv 𝓘(ℝ, E) f x w)) =
      Z.coordChange (Z.indexAt x) i x (B w) at h
  rw [Z.coordChange_comp i (Z.indexAt x) i x ⟨⟨hx, Z.mem_baseSet_at x⟩, hx⟩,
    Z.coordChange_self i x hx] at h
  exact h

/-- Actual differentiability of primitive differences follows from the actual
constant transition germ, without differentiating an arbitrary path frame. -/
theorem primitiveShift_mdifferentiableAt (q : ι → M → F) (i j : ι) {x : M}
    (hx : x ∈ Z.baseSet i ∩ Z.baseSet j)
    (hi : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (hj : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q j) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (primitiveShift Z q i j) x := by
  have hlocal : (fun y => Z.coordChange i j y (q i y)) =ᶠ[𝓝 x]
      (fun y => Z.coordChange i j x (q i y)) :=
    (hZ i j x hx).mono (fun y hy => DFunLike.congr_fun hy (q i y))
  have hfixed := (Z.coordChange i j x).differentiableAt.mdifferentiableAt.comp x hi
  exact hj.sub (hfixed.congr_of_eventuallyEq hlocal)

/-- Equal actual native derivatives imply zero actual derivative of the affine shift. -/
theorem primitiveShift_mvfderiv_zero (q : ι → M → F) (i j : ι) {x : M}
    (hx : x ∈ Z.baseSet i ∩ Z.baseSet j)
    (hi : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (hj : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q j) x)
    (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hiB : coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B)
    (hjB : coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z j (q j)) x = B) :
    mvfderiv 𝓘(ℝ, E) (primitiveShift Z q i j) x = 0 := by
  have hlocal : (fun y => Z.coordChange i j y (q i y)) =ᶠ[𝓝 x]
      (fun y => Z.coordChange i j x (q i y)) :=
    (hZ i j x hx).mono (fun y hy => DFunLike.congr_fun hy (q i y))
  have hfixed := (Z.coordChange i j x).differentiableAt.mdifferentiableAt.comp x hi
  have hvar := hfixed.congr_of_eventuallyEq hlocal
  change mvfderiv 𝓘(ℝ, E) (fun y => q j y - Z.coordChange i j y (q i y)) x = 0
  rw [mvfderiv_fun_sub hj hvar, mvfderiv_eq_of_eventuallyEq 𝓘(ℝ, E) hlocal,
    clm_mvfderiv_comp 𝓘(ℝ, E) _ hi,
    primitive_coordinate_derivative Z hZ j (q j) hx.2 hj B hjB,
    primitive_coordinate_derivative Z hZ i (q i) hx.1 hi B hiB]
  ext w
  change Z.coordChange (Z.indexAt x) j x (B w) -
    Z.coordChange i j x (Z.coordChange (Z.indexAt x) i x (B w)) = 0
  rw [Z.coordChange_comp (Z.indexAt x) i j x ⟨⟨Z.mem_baseSet_at x, hx.1⟩, hx.2⟩, sub_self]

/-- Primitive shifts are genuinely locally constant on every actual open overlap,
with no connected-overlap assumption and no local-constancy conclusion as input. -/
theorem primitiveShift_locallyConstant (q : ι → M → F)
    (hq : ∀ i x, x ∈ Z.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B x)
    (i j : ι) : IsLocallyConstant
      (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val) :=
  locallyConstant_on_of_mvfderiv_zero ((Z.isOpen_baseSet i).inter (Z.isOpen_baseSet j))
    (primitiveShift Z q i j)
    (fun x hx => primitiveShift_mdifferentiableAt Z hZ q i j hx (hq i x hx.1) (hq j x hx.2))
    (fun x hx => primitiveShift_mvfderiv_zero Z hZ q i j hx (hq i x hx.1) (hq j x hx.2)
      (B x) (hB i x hx.1) (hB j x hx.2))

end KnotHolonomy.Dots.Development.FlatCorrespondence
