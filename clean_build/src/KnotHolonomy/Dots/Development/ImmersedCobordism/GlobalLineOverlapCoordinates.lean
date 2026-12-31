import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalLinePhysicalFrame

/-! # Actual overlap coordinate and differential squares -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteLineFromCoordinateReal_right_inverse (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hi : q ∈ globalSiteLineBaseSet d y i) (c : ℂ) :
    globalSiteLineCoordinateReal d y i q (globalSiteLineFromCoordinateReal d y i q c) = c := by
  change ((globalSiteLineTrivialization d y i)
    ⟨q,(globalSiteLineTrivialization d y i).symmL ℂ q c⟩).2 = c
  rw [Bundle.Trivialization.symmL_apply _ hi]
  exact congrArg Prod.snd ((globalSiteLineTrivialization d y i).apply_mk_symm hi c)

theorem globalSiteLineFromLocalReal_physical_frame (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (he : q ∈ globalSiteLineBaseSet d y none) (c : ℂ) :
    globalSiteLineFromLocalReal d y q hq (c • blowupPhysicalUnitSection (globalFormSiteInverse d y q)) =
      globalSiteLineFromCoordinateReal d y none q c := by
  apply (globalSiteLineFiberToLocal d y q hq).injective
  change globalSiteLineFiberToLocal d y q hq ((globalSiteLineFiberToLocal d y q hq).symm
      (c • blowupPhysicalUnitSection (globalFormSiteInverse d y q))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,
    globalSiteLineFiberToLocal_chart d y none q hq he]
  have hc : ((globalSiteLineTrivialization d y none)
      ⟨q,globalSiteLineFromCoordinateReal d y none q c⟩).2 = c :=
    globalSiteLineFromCoordinateReal_right_inverse d y none q he c
  rw [hc]
  rfl

theorem globalSiteLineLocalValue_overlap_derivative (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y) (he : q ∈ globalSiteLineBaseSet d y none)
    (hσ : MDifferentiableAt (𝓡∂ 4) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) (globalSiteLineSectionTotal d y σ) q)
    (v : TangentSpace (𝓡∂ 4) q) :
    mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q v =
      globalSiteLineSectionCoordinate d y none σ q • mvfderiv (𝓡∂ 4) (globalSitePhysicalUnitValue d y) q v +
        (mvfderiv (𝓡∂ 4) (globalSiteLineSectionCoordinate d y none σ) q v) • globalSitePhysicalUnitValue d y q := by
  have hg := globalSiteLineSectionCoordinate_mdifferentiableAt d y none σ q he hσ
  have hE := (globalSitePhysicalUnitValue_smoothAt d y q hq he).mdifferentiableAt (by simp)
  have hd := lineConnection_mvfderiv_bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
    (globalSiteLineSectionCoordinate d y none σ) (globalSitePhysicalUnitValue d y) q hg hE v
  have hf : mvfderiv (𝓡∂ 4) (globalSiteLineSectionLocalValue d y σ) q =
      mvfderiv (𝓡∂ 4) ((globalSiteLineSectionCoordinate d y none σ) • globalSitePhysicalUnitValue d y) q := by
    have heq := globalSiteLineSectionLocalValue_overlap_eventually d y σ q hq he
    unfold mvfderiv
    rw [heq.mfderiv_eq, heq.eq_of_nhds]
    rfl
  rw [hf]
  exact hd

theorem globalSiteLineToLocalReal_overlap (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (σ : ∀ q : GlobalBlowup d, GlobalSiteLineFiber d y q) (q : GlobalBlowup d)
    (hq : q ∈ globalLocalSiteImage d y) (he : q ∈ globalSiteLineBaseSet d y none) :
    globalSiteLineToLocalReal d y q hq (σ q) =
      globalSiteLineSectionCoordinate d y none σ q • blowupPhysicalUnitSection (globalFormSiteInverse d y q) :=
  globalSiteLineFiberToLocal_chart d y none q hq he (σ q)

end KnotHolonomy.Dots.Development.ImmersedCobordism
