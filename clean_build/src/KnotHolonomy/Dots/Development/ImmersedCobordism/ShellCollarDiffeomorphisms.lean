import KnotHolonomy.Dots.Development.ImmersedCobordism.CollarNeighborhoodManifolds

/-! # Smooth inverse collar coordinates and actual ambient collar diffeomorphisms -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Actual outer inverse coordinates are jointly smooth, including boundary time zero. -/
theorem outerShellCollarHomeomorph_symm_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) sphereCollarModel ∞ (outerShellCollarHomeomorph d).symm := by
  have hv := outerShellNeighborhood_value_smooth d
  have hn : ∀ y : outerShellNeighborhood d, (y.val : E4) ≠ 0 := by
    intro y hy
    have hh : 1 - uniformCollarWidth d < ‖(y.val : E4)‖ := y.property
    rw [hy, norm_zero] at hh
    linarith [(uniformCollarWidth_properties d).2.1]
  have hnorm := contMDiff_norm_of_ne_zero hv hn
  have hnormal := contMDiff_normalize_of_ne_zero hv hn
  have hsval : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞
      (fun y : outerShellNeighborhood d => (((outerShellCollarHomeomorph d).symm y).1 : E4)) :=
    hnormal.congr (fun y => outerShellCollar_inverse_sphere d y)
  have hs : ContMDiff (𝓡∂ 4) (𝓡 3) ∞
      (fun y : outerShellNeighborhood d => ((outerShellCollarHomeomorph d).symm y).1) := by
    exact hsval.codRestrict_sphere (fun y => (((outerShellCollarHomeomorph d).symm y).1).property)
  have ht : ContMDiff (𝓡∂ 4) (𝓡∂ 1) ∞
      (fun y : outerShellNeighborhood d => ((outerShellCollarHomeomorph d).symm y).2) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement (uniformCollarWidth d))]
    refine ⟨(outerShellCollarHomeomorph d).symm.continuous.snd, ?_⟩
    exact (contMDiff_const.sub hnorm).congr (fun y => outerShellCollar_inverse_time d y)
  exact hs.prodMk ht

/-- Actual inner inverse coordinates are jointly smooth on their proved open
chart neighborhood. The nonzero normalization radius follows from r>0. -/
theorem innerShellCollarHomeomorph_symm_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 4) sphereCollarModel ∞ (innerShellCollarHomeomorph d).symm := by
  let g := punctureGeometry d
  have hv : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞
      (fun y : innerShellNeighborhood d => g.chart.symm (y.val : E4)) :=
    g.smooth_symm.contMDiffOn.comp_contMDiff (innerShellNeighborhood_value_smooth d) (fun y => y.property.1)
  have hn : ∀ y : innerShellNeighborhood d, g.chart.symm (y.val : E4) ≠ 0 := by
    intro y hy
    have hh : g.radius ≤ dist (g.chart.symm (y.val : E4)) 0 :=
      ((innerBandToShellNeighborhood d).symm y).property.1
    rw [hy, dist_self] at hh
    linarith [g.radius_pos]
  have hnorm := contMDiff_norm_of_ne_zero hv hn
  have hnormal := contMDiff_normalize_of_ne_zero hv hn
  have hsval : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞
      (fun y : innerShellNeighborhood d => (((innerShellCollarHomeomorph d).symm y).1 : E4)) :=
    hnormal.congr (fun y => innerShellCollar_inverse_sphere d y)
  have hs : ContMDiff (𝓡∂ 4) (𝓡 3) ∞
      (fun y : innerShellNeighborhood d => ((innerShellCollarHomeomorph d).symm y).1) := by
    exact hsval.codRestrict_sphere (fun y => (((innerShellCollarHomeomorph d).symm y).1).property)
  have ht : ContMDiff (𝓡∂ 4) (𝓡∂ 1) ∞
      (fun y : innerShellNeighborhood d => ((innerShellCollarHomeomorph d).symm y).2) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement (uniformCollarWidth d))]
    refine ⟨(innerShellCollarHomeomorph d).symm.continuous.snd, ?_⟩
    exact (hnorm.sub contMDiff_const).congr (fun y => innerShellCollar_inverse_time d y)
  exact hs.prodMk ht

/-- A genuine smooth collar diffeomorphism onto the actual outer neighborhood. -/
def outerShellCollarDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph sphereCollarModel (𝓡∂ 4)
      (UnitS3 × CollarTime (uniformCollarWidth d)) (outerShellNeighborhood d) ∞ where
  toEquiv := (outerShellCollarHomeomorph d).toEquiv
  contMDiff_toFun := outerShellCollarHomeomorph_smooth d
  contMDiff_invFun := outerShellCollarHomeomorph_symm_smooth d

/-- A genuine smooth collar diffeomorphism onto the actual inner neighborhood.
It is a local collar product, with no global product assertion about the shell. -/
def innerShellCollarDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph sphereCollarModel (𝓡∂ 4)
      (UnitS3 × CollarTime (uniformCollarWidth d)) (innerShellNeighborhood d) ∞ where
  toEquiv := (innerShellCollarHomeomorph d).toEquiv
  contMDiff_toFun := innerShellCollarHomeomorph_smooth d
  contMDiff_invFun := innerShellCollarHomeomorph_symm_smooth d

end KnotHolonomy.Dots.Development.ImmersedCobordism
