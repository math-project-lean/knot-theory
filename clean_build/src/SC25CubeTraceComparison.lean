import SC25AffineCubeIntegral

/-! Analytic comparison with the original TF in one actual chart.
The sign is retained explicitly and is supplied by the geometric
normalization of the same fundamental class. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory Manifold
open scoped Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SC01 SC09

theorem affine_cube_injective (b : E4) (r : ℝ) (hr : r ≠ 0) :
    Function.Injective (fun y : IF01.Coordinates 4 => b + r • coordinatesToE4 y) := by
  intro u v h
  have hh : r • coordinatesToE4 u = r • coordinatesToE4 v := add_left_cancel h
  have he : coordinatesToE4 u = coordinatesToE4 v := (smul_right_injective _ hr) hh
  exact (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.injective he

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem filled_chart_target_measurable (p : SC01.Filled x d n) :
    letI := capFilledChartedSpace x d n hn
    MeasurableSet (extChartAt (𝓡∂4) p).target := by
  letI := capFilledChartedSpace x d n hn
  rw [extChartAt_target]
  exact ((chartAt (EuclideanHalfSpace 4) p).open_target.preimage
    (𝓡∂4).continuous_symm).measurableSet.inter (𝓡∂4).isClosed_range.measurableSet

/-- This is a statement about the original TF and SC22 cube integral,
not a replacement definition of either functional. -/
theorem signed_chartCubeIntegral_eq_TF (p : SC01.Filled x d n) (b : E4)
    (r s : ℝ) (hr : 0 < r) (a : OmegaF x d n hn 4) (K : Set (SC01.Filled x d n))
    (hK : IsCompact K) :
    letI := capFilledChartedSpace x d n hn
    K ⊆ (extChartAt (𝓡∂4) p).source →
    (∀ y ∉ K, a.val y = 0) →
    MapsTo (fun y => b + r • coordinatesToE4 y) (Icc 0 1) (extChartAt (𝓡∂4) p).target →
    (∀ y ∈ K, ∃ u ∈ Icc (0 : IF01.Coordinates 4) 1,
      extChartAt (𝓡∂4) p y = b + r • coordinatesToE4 u) →
    (∀ y ∈ K, filledSign x d n p (extChartAt (𝓡∂4) p y) = s) →
    s • (∫ u : IF01.Coordinates 4 in Icc 0 1,
      chartCubePullback x d n hn p b (r • coordinatesToE4) a u (Pi.basisFun ℝ (Fin 4))) =
      actualTF x d n hn a := by
  classical
  letI := capFilledChartedSpace x d n hn
  intro hKS hzero hm hcover hsign
  let e := extChartAt (𝓡∂4) p
  let g : E4 → ℂ := fun z => (nativeCoordinate (𝓡∂4) 4 a.val p z) filledFrame
  let f : E4 → ℂ := e.target.indicator g
  have hg0 : ∀ z, e.symm z ∉ K → g z = 0 := by
    intro z hz
    dsimp only [g,nativeCoordinate]
    rw [hzero _ hz]
    rfl
  have hf0 : ∀ u : IF01.Coordinates 4, u ∉ Icc 0 1 → f (b + r • coordinatesToE4 u) = 0 := by
    intro u hu
    by_cases ht : b + r • coordinatesToE4 u ∈ e.target
    · rw [show f (b + r • coordinatesToE4 u) = g (b + r • coordinatesToE4 u) from indicator_of_mem ht _]
      apply hg0
      intro hku
      obtain ⟨v,hv,hv'⟩ := hcover _ hku
      rw [e.right_inv ht] at hv'
      have huv := affine_cube_injective b r hr.ne' hv'
      exact hu (huv ▸ hv)
    · exact indicator_of_notMem ht _
  have hInt : (∫ u : IF01.Coordinates 4 in Icc 0 1,
      chartCubePullback x d n hn p b (r • coordinatesToE4) a u (Pi.basisFun ℝ (Fin 4))) =
        ∫ z in e.target, g z := by
    calc
      _ = ∫ u : IF01.Coordinates 4 in Icc 0 1, r ^ 4 • f (b + r • coordinatesToE4 u) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro u hu
        dsimp only
        rw [chartCubePullback_dilation x d n hn p b r a u]
        change r ^ 4 • g (b + r • coordinatesToE4 u) = _
        rw [show f (b + r • coordinatesToE4 u) = g (b + r • coordinatesToE4 u) from
          indicator_of_mem (hm hu) _]
      _ = ∫ z, f z := affine_unitCube_integral b r hr f hf0
      _ = ∫ z in e.target, g z := integral_indicator (filled_chart_target_measurable x d n hn p)
  rw [hInt,← integral_smul,actualTF_supported_chart x d n hn p a K hK hKS hzero]
  apply setIntegral_congr_fun (filled_chart_target_measurable x d n hn p)
  intro z hz
  change s • g z = filledSign x d n p z • g z
  by_cases hk : e.symm z ∈ K
  · have hs := hsign _ hk
    rw [e.right_inv hz] at hs
    rw [hs]
  · rw [hg0 z hk, smul_zero, smul_zero]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
