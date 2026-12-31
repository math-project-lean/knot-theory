import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLineConnectionOverlap

/-! # Actual unit and parallel frame on the exterior and both retained collars -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalSiteLineExteriorUnit (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) : GlobalSiteLineFiber d y q := globalSiteLineFromCoordinateReal d y none q 1

theorem globalSiteLineExteriorUnit_coordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalSiteLineSectionCoordinate d y none (globalSiteLineExteriorUnit d y) q = 1 :=
  globalSiteLineFromCoordinateReal_right_inverse d y none q he 1

theorem globalSiteLineExteriorUnit_smoothAt (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    ContMDiffAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞
      (globalSiteLineSectionTotal d y (globalSiteLineExteriorUnit d y)) q := by
  apply ((globalSiteLineTrivialization d y none).contMDiffAt_iff
    (show globalSiteLineSectionTotal d y (globalSiteLineExteriorUnit d y) q ∈
      (globalSiteLineTrivialization d y none).source from he)).mpr
  refine ⟨contMDiffAt_id, ?_⟩
  apply (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
  filter_upwards [(globalSiteLineBaseSet_isOpen d y none).mem_nhds he] with z hz
  exact globalSiteLineExteriorUnit_coordinate d y z hz

theorem globalSiteLineExteriorUnit_hermitian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalSiteLineHermitian d y q (globalSiteLineExteriorUnit d y q) (globalSiteLineExteriorUnit d y q) = 1 := by
  have hh := globalSiteLineTrivialization_hermitian d y none q he
    (globalSiteLineExteriorUnit d y q) (globalSiteLineExteriorUnit d y q)
  change star (globalSiteLineSectionCoordinate d y none (globalSiteLineExteriorUnit d y) q) *
    globalSiteLineSectionCoordinate d y none (globalSiteLineExteriorUnit d y) q = _ at hh
  rw [globalSiteLineExteriorUnit_coordinate d y q he] at hh
  simpa using hh.symm

theorem globalSiteLineExteriorUnit_parallel (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalSiteLineConnection d y (globalSiteLineExteriorUnit d y) q = 0 := by
  rw [globalSiteLineConnection_on_exterior d y _ q he
    ((globalSiteLineExteriorUnit_smoothAt d y q he).mdifferentiableAt (by simp))]
  have hc : globalSiteLineSectionCoordinate d y none (globalSiteLineExteriorUnit d y) =ᶠ[𝓝 q]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [(globalSiteLineBaseSet_isOpen d y none).mem_nhds he] with z hz
    exact globalSiteLineExteriorUnit_coordinate d y z hz
  have hd : mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none (globalSiteLineExteriorUnit d y)) q = 0 := by
    unfold mvfderiv
    rw [hc.mfderiv_eq]
    simp
  unfold globalSiteLineExteriorDerivative
  rw [hd]
  ext v
  exact map_zero (globalSiteLineFromCoordinateReal d y none q)

theorem globalSiteLineExteriorUnit_outer_collar_parallel (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalSiteLineConnection d y (globalSiteLineExteriorUnit d y) (globalOuterCollar d p) = 0 :=
  globalSiteLineExteriorUnit_parallel d y _ (globalSiteLineExterior_outer_collar d y p)

theorem globalSiteLineExteriorUnit_inner_collar_parallel (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : UnitS3 × CollarTime (globalCollarWidth d)) :
    globalSiteLineConnection d y (globalSiteLineExteriorUnit d y) (globalInnerCollar d p) = 0 :=
  globalSiteLineExteriorUnit_parallel d y _ (globalSiteLineExterior_inner_collar d y p)

end KnotHolonomy.Dots.Development.ImmersedCobordism
