import KnotHolonomy.FullContracts20261013.CPDualCharacteristicNumbers

/-!
Restrict the scalar field of the SAME complex vector-bundle atlas to the
real field. The total-space topology, fibers, fiber-bundle atlas and all
coordinate-change functions stay fixed. This is a construction, not a
smoothness/curvature assumption or an identification of unrelated bundles.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeComplexBundleRealStructure

variable {B F : Type*} {E : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]

instance trivializationIsRealLinear
    (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B)) [e.IsLinear ℂ] :
    e.IsLinear ℝ where
  linear b hb := by
    have h := Trivialization.IsLinear.linear (R := ℂ) (e := e) b hb
    exact {
      map_add := h.map_add
      map_smul := by
        intro r x
        simpa only [algebraMap_smul] using h.map_smul (algebraMap ℝ ℂ r) x }

theorem coordChangeL_restrict
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
    [e.IsLinear ℂ] [e'.IsLinear ℂ] (b : B) :
    ((e.coordChangeL ℂ e' b).toContinuousLinearMap.restrictScalars ℝ) =
      (e.coordChangeL ℝ e' b).toContinuousLinearMap := by
  ext x
  change e.coordChangeL ℂ e' b x = e.coordChangeL ℝ e' b x
  by_cases hb : b ∈ e.baseSet ∩ e'.baseSet
  · rw [Trivialization.coordChangeL_apply' (R := ℂ) _ _ hb,
        Trivialization.coordChangeL_apply' (R := ℝ) _ _ hb]
  · simp [Trivialization.coordChangeL, hb]

/-- Actual real vector-bundle structure on the unchanged complex atlas. -/
def realVectorBundle [FiberBundle F E] [VectorBundle ℂ F E] : VectorBundle ℝ F E where
  trivialization_linear' := by
    intro e he
    exact trivializationIsRealLinear e
  continuousOn_coordChange' := by
    intro e e' he he'
    have h := VectorBundle.continuousOn_coordChange' (R := ℂ) e e'
    have hc := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).continuous.comp_continuousOn h
    exact hc.congr (fun b _ => (coordChangeL_restrict e e' b).symm)

end KnotHolonomy.ContractRevision20261024.NativeComplexBundleRealStructure
