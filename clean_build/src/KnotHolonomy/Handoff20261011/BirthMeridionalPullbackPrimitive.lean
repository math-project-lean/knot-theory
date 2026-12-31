import KnotHolonomy.Dots.Development.FlatCorrespondence.PullbackPrimitiveCorrection
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveGlobalExactness

/-!
# Gluing a primitive from an actual lift of the original correction covering

Every section below belongs to Mathlib's existing native pullback bundle
f *ᵖ Z.Fiber. The actual continuous lift supplies locally constant affine
corrections to the already existing local primitives. The construction proves
smoothness and the original native covariant derivative equation directly.
Its covering lift is produced from meridional monodromy in the companion file;
no global primitive, dimension, or Hodge conclusion is placed in its inputs.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff
open Set Topology Bundle Filter

namespace KnotHolonomy.Handoff20261011.BirthMeridionalPullbackPrimitive

open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {iota : Type*} (Z : VectorBundleCore ℝ M F iota) [Z.IsContMDiff 𝓘(ℝ, E) ∞]
  (f : ContMDiffMap 𝓘(ℝ, V) 𝓘(ℝ, E) N M ∞) (q : iota → M → F)
  (hlinear : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x.val))
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => primitiveShift Z q i j x.val))
  (lift : C(N, (primitiveTorsorCore Z q hlinear hshift).TotalSpace))
  (hprojection : (primitiveTorsorCore Z q hlinear hshift).proj ∘ lift = f)

attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul
attribute [local instance] pullbackFlatFiber_addCommGroup pullbackFlatFiber_topologicalAddGroup
  pullbackFlatFiber_continuousSMul pullbackSourceTriv_memAtlas pullbackFlatTriv_memAtlas

/-- A literal section of the original native smooth pullback bundle, formed
from its local primitive and the same actual covering correction. -/
def pullbackGluedPrimitive (x : N) : ((f : N → M) *ᵖ Z.Fiber) x :=
  show F from q (Z.indexAt (f x)) (f x) +
    discreteBundleValue (primitiveTorsorCore Z q hlinear hshift) (lift x)

include hprojection

/-- The resulting section recovers precisely the supplied actual covering
lift under the previously defined native primitive correction map. -/
theorem pullbackGluedPrimitive_correction :
    pullbackPrimitiveCorrectionMap Z f q hlinear hshift
      (pullbackGluedPrimitive Z f q hlinear hshift lift) = lift := by
  funext x
  have hpoint := (congrArg Subtype.val
    (discreteFiberPoint_value (primitiveTorsorCore Z q hlinear hshift)
      (⟨lift x, congrFun hprojection x⟩ :
        (primitiveTorsorCore Z q hlinear hshift).proj ⁻¹' {f x})))
  simpa only [pullbackPrimitiveCorrectionMap, pullbackGluedPrimitive,
    add_sub_cancel_left, discreteFiberPoint] using hpoint

/-- In every original pulled-back vector-bundle chart the section is the
same local primitive plus the corresponding affine-cover coordinate. -/
theorem pullbackGluedPrimitive_coordinate (i : iota) (x : N) :
    pullbackSectionCoordinate 𝓘(ℝ, E) 𝓘(ℝ, V) Z f i
        (pullbackGluedPrimitive Z f q hlinear hshift lift) x =
      q i (f x) +
        (((primitiveTorsorCore Z q hlinear hshift).localTriv i (lift x)).2).value := by
  have hc := pullbackPrimitiveCorrectionMap_chart Z f q hlinear hshift
    (pullbackGluedPrimitive Z f q hlinear hshift lift) i x
  rw [pullbackGluedPrimitive_correction Z f q hlinear hshift lift hprojection] at hc
  rw [hc]
  abel

/-- Continuity into the actual discrete correction covering makes its local
fiber coordinate constant on a genuine neighbourhood in the source. -/
theorem pullbackGluedPrimitive_correction_germ (i : iota) {x : N}
    (hx : f x ∈ Z.baseSet i) :
    ∀ᶠ y in 𝓝 x,
      ((primitiveTorsorCore Z q hlinear hshift).localTriv i (lift y)).2 =
      ((primitiveTorsorCore Z q hlinear hshift).localTriv i (lift x)).2 := by
  let e := (primitiveTorsorCore Z q hlinear hshift).localTriv i
  have hx' : lift x ∈ e.source := by
    change (lift x).proj ∈ Z.baseSet i
    rw [show (lift x).proj = f x from congrFun hprojection x]
    exact hx
  have he : ContinuousAt e (lift x) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hx')
  have hc := (he.comp (f := lift) lift.continuous.continuousAt).snd
  exact hc.preimage_mem_nhds
    ((isOpen_discrete {(e (lift x)).2}).mem_nhds rfl)

/-- The native pulled-back section coordinate has the germ of the actual
pulled-back local primitive plus an actual constant. -/
theorem pullbackGluedPrimitive_coordinate_germ (i : iota) {x : N}
    (hx : f x ∈ Z.baseSet i) :
    pullbackSectionCoordinate 𝓘(ℝ, E) 𝓘(ℝ, V) Z f i
      (pullbackGluedPrimitive Z f q hlinear hshift lift) =ᶠ[𝓝 x]
        (fun y => q i (f y) +
          (((primitiveTorsorCore Z q hlinear hshift).localTriv i (lift x)).2).value) := by
  filter_upwards [pullbackGluedPrimitive_correction_germ Z f q hlinear hshift
    lift hprojection i hx] with y hy
  rw [pullbackGluedPrimitive_coordinate Z f q hlinear hshift lift hprojection i y, hy]

/-- Genuine native smoothness follows in the existing pullback-bundle atlas. -/
theorem pullbackGluedPrimitive_contMDiff
    (hq : ∀ i x, x ∈ Z.baseSet i → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (q i) x) :
    ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, pullbackGluedPrimitive Z f q hlinear hshift lift x⟩ :
        TotalSpace F ((f : N → M) *ᵖ Z.Fiber))) := by
  intro x
  apply (((Z.localTriv (Z.indexAt (f x))).pullback f).contMDiffAt_section_iff
    (Z.mem_baseSet_at (f x))).mpr
  exact (((hq (Z.indexAt (f x)) (f x) (Z.mem_baseSet_at (f x))).comp x
    f.contMDiff.contMDiffAt).add contMDiffAt_const).congr_of_eventuallyEq
      (pullbackGluedPrimitive_coordinate_germ Z f q hlinear hshift lift hprojection
        (Z.indexAt (f x)) (Z.mem_baseSet_at (f x)))

/-- The native derivative equation is proved by the manifold chain rule and
the original local primitive equation, retaining the exact tangent pullback. -/
theorem pullbackGluedPrimitive_covariantDerivative
    (hZ : ∀ (i j : iota) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (hq : ∀ i x, x ∈ Z.baseSet i → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (q i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B x)
    (x : N) :
    pullbackCoreConnection 𝓘(ℝ, E) 𝓘(ℝ, V) Z f
      (pullbackGluedPrimitive Z f q hlinear hshift lift) x =
      pullbackBundleForm 𝓘(ℝ, E) 𝓘(ℝ, V) Z f B x := by
  let Bf (y : M) : TangentSpace 𝓘(ℝ, E) y →L[ℝ] F := B y
  have hqf : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F)
      (fun y => q (Z.indexAt (f x)) (f y)) x :=
    (hq (Z.indexAt (f x)) (f x) (Z.mem_baseSet_at (f x))).comp x
      (f.contMDiff.mdifferentiable (by simp) x)
  have hqderiv : mvfderiv 𝓘(ℝ, E) (q (Z.indexAt (f x))) (f x) = Bf (f x) := by
    rw [primitive_coordinate_derivative Z hZ (Z.indexAt (f x)) (q (Z.indexAt (f x)))
      (Z.mem_baseSet_at (f x)) (hq (Z.indexAt (f x)) (f x) (Z.mem_baseSet_at (f x)))
      (B (f x)) (hB (Z.indexAt (f x)) (f x) (Z.mem_baseSet_at (f x)))]
    ext v
    exact Z.coordChange_self (Z.indexAt (f x)) (f x) (Z.mem_baseSet_at (f x))
      (B (f x) v)
  change mvfderiv 𝓘(ℝ, V)
    (pullbackSectionCoordinate 𝓘(ℝ, E) 𝓘(ℝ, V) Z f (Z.indexAt (f x))
      (pullbackGluedPrimitive Z f q hlinear hshift lift)) x =
        (Bf (f x)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f x)
  rw [mvfderiv_eq_of_eventuallyEq 𝓘(ℝ, V)
    (pullbackGluedPrimitive_coordinate_germ Z f q hlinear hshift lift hprojection
      (Z.indexAt (f x)) (Z.mem_baseSet_at (f x))),
    mvfderiv_fun_add hqf mdifferentiableAt_const,
    mvfderiv_const, add_zero]
  exact (mvfderiv_comp x (hq (Z.indexAt (f x)) (f x) (Z.mem_baseSet_at (f x)))
    (f.contMDiff.mdifferentiable (by simp) x)).trans
      (congrArg (fun T : TangentSpace 𝓘(ℝ, E) (f x) →L[ℝ] F =>
        T.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f x)) hqderiv)

/-- A literal native smooth primitive is constructed, with no change of
carrier, from the actual covering lift and the original smooth local primitives. -/
theorem exists_native_pullback_primitive
    (hZ : ∀ (i j : iota) (x : M), x ∈ Z.baseSet i ∩ Z.baseSet j →
      ∀ᶠ y in 𝓝 x, Z.coordChange i j y = Z.coordChange i j x)
    (hq : ∀ i x, x ∈ Z.baseSet i → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (q i) x)
    (B : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] Z.Fiber x)
    (hB : ∀ i x, x ∈ Z.baseSet i →
      coreChartConnection 𝓘(ℝ, E) Z (sectionFromCoordinate Z i (q i)) x = B x) :
    ∃ sigma : ContMDiffSection 𝓘(ℝ, V) F ∞ ((f : N → M) *ᵖ Z.Fiber),
      ∀ x, pullbackCoreConnection 𝓘(ℝ, E) 𝓘(ℝ, V) Z f sigma x =
        pullbackBundleForm 𝓘(ℝ, E) 𝓘(ℝ, V) Z f B x := by
  refine ⟨⟨pullbackGluedPrimitive Z f q hlinear hshift lift,
    pullbackGluedPrimitive_contMDiff Z f q hlinear hshift lift hprojection hq⟩, ?_⟩
  intro x
  exact pullbackGluedPrimitive_covariantDerivative Z f q hlinear hshift lift hprojection
    hZ (fun i y hy => (hq i y hy).mdifferentiableAt (by simp)) B hB x

end KnotHolonomy.Handoff20261011.BirthMeridionalPullbackPrimitive
