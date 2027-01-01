import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricCoefficients

/-! Multiplication on the literal original smooth tensor condition. This
preserves its actual native chart and bundle-frame coefficient formula.
Finite Sobolev norm and its completion are separate obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- The original coordinate smoothness condition is preserved by the actual
ordinary smooth scalar. Every coefficient uses the original same chart/frame. -/
theorem smoothTensor_smul {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (phi : M → ℝ) (hphi : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ phi) :
    SmoothTensor F (fun x => phi x • a x) := by
  intro q index
  have hp := (hphi.comp_contMDiffOn
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) q)).contDiffOn
  have h := (hp.mono (Set.inter_subset_left)).smul (ha q index)
  apply h.congr
  intro z hz
  simp only [ContinuousMultilinearMap.smul_apply]
  exact ((trivializationAt F V q).toPretrivialization.linear ℝ hz.2).map_smul
    (phi ((extChartAt (𝓡 n) q).symm z))
    (a ((extChartAt (𝓡 n) q).symm z) (fun j => chartFrame q z (index j)))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
