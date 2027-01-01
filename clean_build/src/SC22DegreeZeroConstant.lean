import SC221030ActualGluedNativeExteriorV2

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold Convexity CategoryTheory MeasureTheory
open scoped ContDiff Manifold Simplicial Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The genuine constant complex zero-form on the original filled cap. -/
def constantZeroForm (c : ℂ) : SC01.OmegaF x d n hn 0 := by
  letI := capFilledChartedSpace x d n hn
  refine ⟨fun p => ContinuousAlternatingMap.constOfIsEmpty ℝ
    (TangentSpace (𝓡∂4) p) (Fin 0) c, ?_⟩
  intro p
  have hcoord : SC01.nativeCoordinate (𝓡∂4) 0
      (fun p : SC01.Filled x d n => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace (𝓡∂4) p) (Fin 0) c) p =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) c := by
    funext z
    ext v
    rfl
  rw [hcoord]
  exact contDiffOn_const

@[simp] theorem constantZeroForm_apply (c : ℂ) (p : SC01.Filled x d n)
    (v : Fin 0 → E4) :
    (constantZeroForm x d n hn c).val p v = c := rfl

theorem nativeCoordinate_constantZeroForm (c : ℂ) (p : SC01.Filled x d n) :
    letI := capFilledChartedSpace x d n hn
    SC01.nativeCoordinate (𝓡∂4) 0 (constantZeroForm x d n hn c).val p =
      fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E4 (Fin 0) c := by
  letI := capFilledChartedSpace x d n hn
  funext z
  ext v
  rfl

/-- Every local chart extension of every original simplex reads the same
constant zero-form, with no chart or frame regularity hypothesis added. -/
theorem actualAffineReadback_constantZeroForm (m : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (c : ℂ) :
    ActualAffineReadback x d n hn m 0 s (constantZeroForm x d n hn c)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (IF01.Coordinates m) (Fin 0) c) := by
  letI := capFilledChartedSpace x d n hn
  intro p U hU f hf hsrc hread z hz hzU
  ext v
  rfl

#print axioms constantZeroForm
#print axioms actualAffineReadback_constantZeroForm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC22R1
