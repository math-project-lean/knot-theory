import KnotHolonomy.Dots.Development.ImmersedCobordism.ShellCollarDiffeomorphisms

/-! # Actual smooth inverse source collar coordinates and collar diffeomorphisms -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

theorem outerSourceCollar_inverse_time (d : ImmersedDisk K) (x : outerSourceNeighborhood d) :
    (((outerSourceCollarHomeomorph d).symm x).2 : ℝ) = 1 - ‖(x.val : E2)‖ := by
  change 1 - dist (x.val : E2) 0 = _
  rw [dist_zero_right]

theorem innerSourceCollar_inverse_time (d : ImmersedDisk K) (x : innerSourceNeighborhood d) :
    (((innerSourceCollarHomeomorph d).symm x).2 : ℝ) =
      ‖(x.val : E2) - (punctureGeometry d).center‖ - (punctureGeometry d).radius := by
  change dist (x.val : E2) (punctureGeometry d).center - (punctureGeometry d).radius = _
  rw [dist_eq_norm]

/-- The actual original Circle coordinate of the outer inverse. -/
theorem outerSourceCollar_inverse_circle (d : ImmersedDisk K) (x : outerSourceNeighborhood d) :
    (((outerSourceCollarHomeomorph d).symm x).1 : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm (‖(x.val : E2)‖⁻¹ • (x.val : E2)) := by
  change Complex.orthonormalBasisOneI.repr.symm ((dist (x.val : E2) 0)⁻¹ • ((x.val : E2) - 0)) = _
  rw [dist_zero_right, sub_zero]

/-- The actual original Circle coordinate of the inner inverse. -/
theorem innerSourceCollar_inverse_circle (d : ImmersedDisk K) (x : innerSourceNeighborhood d) :
    (((innerSourceCollarHomeomorph d).symm x).1 : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm
        (‖(x.val : E2) - (punctureGeometry d).center‖⁻¹ • ((x.val : E2) - (punctureGeometry d).center)) := by
  change Complex.orthonormalBasisOneI.repr.symm
    ((dist (x.val : E2) (punctureGeometry d).center)⁻¹ • ((x.val : E2) - (punctureGeometry d).center)) = _
  rw [dist_eq_norm]

theorem outerSourceCollarHomeomorph_symm_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) sourceCollarModel ∞ (outerSourceCollarHomeomorph d).symm := by
  have hv := outerSourceNeighborhood_value_smooth d
  have hn : ∀ x : outerSourceNeighborhood d, (x.val : E2) ≠ 0 := by
    intro x hx
    have hh : 1 - uniformCollarWidth d < ‖(x.val : E2)‖ := x.property
    rw [hx, norm_zero] at hh
    linarith [(uniformCollarWidth_properties d).2.1]
  have hnorm := contMDiff_norm_of_ne_zero hv hn
  have hnormal := contMDiff_normalize_of_ne_zero hv hn
  have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
      (fun x : outerSourceNeighborhood d => (((outerSourceCollarHomeomorph d).symm x).1 : ℂ)) :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hnormal).congr
      (fun x => outerSourceCollar_inverse_circle d x)
  have hs : ContMDiff (𝓡∂ 2) (𝓡 1) ∞
      (fun x : outerSourceNeighborhood d => ((outerSourceCollarHomeomorph d).symm x).1) := by
    exact hc.codRestrict_sphere (fun x => (((outerSourceCollarHomeomorph d).symm x).1).property)
  have ht : ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞
      (fun x : outerSourceNeighborhood d => ((outerSourceCollarHomeomorph d).symm x).2) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement (uniformCollarWidth d))]
    refine ⟨(outerSourceCollarHomeomorph d).symm.continuous.snd, ?_⟩
    exact (contMDiff_const.sub hnorm).congr (fun x => outerSourceCollar_inverse_time d x)
  exact hs.prodMk ht

theorem innerSourceCollarHomeomorph_symm_smooth (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) sourceCollarModel ∞ (innerSourceCollarHomeomorph d).symm := by
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E2) ∞
      (fun x : innerSourceNeighborhood d => (x.val : E2) - (punctureGeometry d).center) :=
    (innerSourceNeighborhood_value_smooth d).sub contMDiff_const
  have hn : ∀ x : innerSourceNeighborhood d, (x.val : E2) - (punctureGeometry d).center ≠ 0 := by
    intro x hx
    have hh : (punctureGeometry d).radius ≤ dist (x.val : E2) (punctureGeometry d).center :=
      not_lt.mp x.val.property.2
    rw [dist_eq_norm, hx, norm_zero] at hh
    linarith [(punctureGeometry d).radius_pos]
  have hnorm := contMDiff_norm_of_ne_zero hv hn
  have hnormal := contMDiff_normalize_of_ne_zero hv hn
  have hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
      (fun x : innerSourceNeighborhood d => (((innerSourceCollarHomeomorph d).symm x).1 : ℂ)) :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp hnormal).congr
      (fun x => innerSourceCollar_inverse_circle d x)
  have hs : ContMDiff (𝓡∂ 2) (𝓡 1) ∞
      (fun x : innerSourceNeighborhood d => ((innerSourceCollarHomeomorph d).symm x).1) := by
    exact hc.codRestrict_sphere (fun x => (((innerSourceCollarHomeomorph d).symm x).1).property)
  have ht : ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞
      (fun x : innerSourceNeighborhood d => ((innerSourceCollarHomeomorph d).symm x).2) := by
    rw [ContMDiff.iff_comp_isImmersionOfComplement (collarTime_value_isImmersionOfComplement (uniformCollarWidth d))]
    refine ⟨(innerSourceCollarHomeomorph d).symm.continuous.snd, ?_⟩
    exact (hnorm.sub contMDiff_const).congr (fun x => innerSourceCollar_inverse_time d x)
  exact hs.prodMk ht

def outerSourceCollarDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph sourceCollarModel (𝓡∂ 2)
      (Circle × CollarTime (uniformCollarWidth d)) (outerSourceNeighborhood d) ∞ where
  toEquiv := (outerSourceCollarHomeomorph d).toEquiv
  contMDiff_toFun := outerSourceCollarHomeomorph_smooth d
  contMDiff_invFun := outerSourceCollarHomeomorph_symm_smooth d

def innerSourceCollarDiffeomorph (d : ImmersedDisk K) :
    Diffeomorph sourceCollarModel (𝓡∂ 2)
      (Circle × CollarTime (uniformCollarWidth d)) (innerSourceNeighborhood d) ∞ where
  toEquiv := (innerSourceCollarHomeomorph d).toEquiv
  contMDiff_toFun := innerSourceCollarHomeomorph_smooth d
  contMDiff_invFun := innerSourceCollarHomeomorph_symm_smooth d

end KnotHolonomy.Dots.Development.ImmersedCobordism
