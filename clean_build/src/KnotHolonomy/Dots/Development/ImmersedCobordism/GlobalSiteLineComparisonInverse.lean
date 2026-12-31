import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineComparisonEquiv

/-! # Smoothness of the actual inverse local bundle comparison -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteLineFiberToLocal_inverse_coordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (v : BlowupLineFiber (globalFormSiteInverse d y q)) :
    globalSiteLineRawCoordinate d y q ((globalSiteLineFiberToLocal d y q hq).symm v) =
      physicalHermitian (globalSiteLineFrame d y ((globalSiteLineCore d y).indexAt q) q).val v.val := by
  change globalSiteLineRawCoordinate d y q ((globalSiteLineRawCoordinate d y q).symm
    (physicalHermitian (globalSiteLineFrame d y ((globalSiteLineCore d y).indexAt q) q).val v.val)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem globalSiteLineComparisonInverse_coordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (p : GlobalSitePulledLocalTotal d y)
    (hi : p.proj.val ∈ globalSiteLineBaseSet d y i) :
    ((globalSiteRestrictedTrivialization d y i) ((globalSiteLineComparisonEquiv d y).symm p)).2 =
      physicalHermitian (globalSiteLineFrame d y i p.proj.val).val p.snd.val := by
  let q := p.proj.val
  let j := (globalSiteLineCore d y).indexAt q
  have hj : q ∈ globalSiteLineBaseSet d y j := (globalSiteLineCore d y).mem_baseSet_at q
  change globalSiteLineTransitionCoefficient d y j i q *
    globalSiteLineRawCoordinate d y q ((globalSiteLineFiberToLocal d y q p.proj.property).symm p.snd) = _
  rw [globalSiteLineFiberToLocal_inverse_coordinate,
    globalSiteLineTransitionCoefficient_local d y j i q p.proj.property hj hi]
  exact tautological_unit_transition_product (localBlowupSphere (globalFormSiteInverse d y q))
    p.snd (globalSiteLineFrame d y j q) (globalSiteLineFrame d y i q)
    (globalSiteLineFrame_unit d y j q p.proj.property hj)

theorem globalSiteLineComparisonEquiv_inverse_smooth (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) ∞
      (globalSiteLineComparisonEquiv d y).symm := by
  intro p
  let i := (globalSiteLineCore d y).indexAt p.proj.val
  have hi : p.proj.val ∈ globalSiteLineBaseSet d y i := (globalSiteLineCore d y).mem_baseSet_at p.proj.val
  have hp := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓡∂ 4) (n := ∞) (GlobalSitePulledLocalFiber d y)
  have hq := (globalLineImageInclusion d y).contMDiff.comp hp
  have hframe := (globalSiteLineFrame_value_smoothAt d y i p.proj.val p.proj.property hi).comp p (hq p)
  have hvalue := globalSitePulledLocalTotal_value_smooth d y
  apply ((globalSiteRestrictedTrivialization d y i).contMDiffAt_iff
    (show (globalSiteLineComparisonEquiv d y).symm p ∈ (globalSiteRestrictedTrivialization d y i).source from hi)).mpr
  refine ⟨hp p, ?_⟩
  have hh := (physicalHermitianBilinear.contDiff.contMDiff.contMDiffAt.comp p hframe).clm_apply (hvalue p)
  apply hh.congr_of_eventuallyEq
  filter_upwards [((globalSiteLineBaseSet_isOpen d y i).preimage hq.continuous).mem_nhds hi] with q hqi
  exact globalSiteLineComparisonInverse_coordinate d y i q hqi

end KnotHolonomy.Dots.Development.ImmersedCobordism
