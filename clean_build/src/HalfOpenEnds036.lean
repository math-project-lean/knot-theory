import P044CompactIntegrationGeometry

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Filter MeasureTheory
open scoped Topology

namespace Knot036.Chart

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry Completion EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020 NativeSurfaceEndRegularity
open KnotHolonomy.ContractRevision20261029.ActualSurfaceCoreDecomposition
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031047 GP031050 P044SurfaceExtension P044CompactSource
open P044OriginalCoverage P044SurfaceSeams P044IntegrationGeometry

theorem half_end_inj {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) :
    Set.InjOn (surfaceEndParam d side) endFundamentalDomain := by
  intro z hz w hw h
  have hzpos : 0 < z 1 := hz.2.2
  have hwpos : 0 < w 1 := hw.2.2
  have hCoords : originalEndCoordinates (⟨z,hzpos⟩ : positiveSurfaceParameter) =
      originalEndCoordinates (⟨w,hwpos⟩ : positiveSurfaceParameter) := by
    apply original_open_end_injective G side
    rw [← surfaceEndParam_eq_originalEnd (d := d) side ⟨z,hzpos⟩,
      ← surfaceEndParam_eq_originalEnd (d := d) side ⟨w,hwpos⟩]
    exact h
  have hExp : Circle.exp (z 0) = Circle.exp (w 0) := congrArg Prod.fst hCoords
  have hAngle : z 0 = w 0 :=
    Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
      ⟨hz.1,hz.2.1⟩ ⟨hw.1,hw.2.1⟩ hExp
  have hTime : z 1 = w 1 := congrArg (fun a : Circle × PositiveTime => a.2.val) hCoords
  ext i
  fin_cases i
  · exact hAngle
  · exact hTime

theorem half_end_cover {K : Representative} (d : ImmersedDisk K)
    (p : Completion.Surface d) :
    p ∈ Set.range (Completion.surfaceCore d) ∨
      ∃ side : Bool, ∃ z ∈ endFundamentalDomain, surfaceEndParam d side z = p := by
  rcases original_surface_core_or_end d p with hCore | ⟨side,q,hEnd⟩
  · exact Or.inl hCore
  obtain ⟨a,ha,hExp⟩ : ∃ a : ℝ, a ∈ Ico 0 (2 * Real.pi) ∧ Circle.exp a = q.1 := by
    rcases circle_fundamental_domain q.1 with hOne | ⟨a,ha,hExp⟩
    · exact ⟨0,⟨le_rfl,by positivity⟩,Circle.exp_zero.trans hOne.symm⟩
    · exact ⟨a,⟨ha.1.le,ha.2⟩,hExp⟩
  let z : Model 2 := WithLp.toLp 2 ![a,q.2.val]
  have hz : 0 < z 1 := q.2.property
  have hCoords : originalEndCoordinates (⟨z,hz⟩ : positiveSurfaceParameter) = q := by
    apply Prod.ext
    · exact hExp
    · apply Subtype.ext
      rfl
  refine Or.inr ⟨side,z,⟨ha.1,ha.2,hz⟩,?_⟩
  rw [surfaceEndParam_eq_originalEnd (d := d) side ⟨z,hz⟩, hCoords]
  exact hEnd

theorem half_end_measurable : MeasurableSet endFundamentalDomain := by
  have h0 : Continuous (fun z : Model 2 => z 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun z : Model 2 => z 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const h0).measurableSet.inter
    ((isOpen_lt h0 continuous_const).measurableSet.inter
      (isOpen_lt continuous_const h1).measurableSet)

theorem half_end_measure :
    (volume : Measure (Model 2)).restrict endFundamentalDomain = volume.restrict endParameterRegion := by
  have hSub : endParameterRegion ⊆ endFundamentalDomain :=
    fun _ hz => ⟨hz.1.le,hz.2.1,hz.2.2⟩
  have hNull : volume (endFundamentalDomain \ endParameterRegion) = 0 := by
    apply measure_mono_null _ (coordinate_line_volume_zero 0 0)
    rintro z ⟨hz,hOpen⟩
    exact le_antisymm (le_of_not_gt (fun h => hOpen ⟨h,hz.2.1,hz.2.2⟩)) hz.1
  have hEmpty : endParameterRegion \ endFundamentalDomain = ∅ := by
    ext z
    constructor
    · intro hz
      exact (hz.2 (hSub hz.1)).elim
    · simp
  exact Measure.restrict_congr_set (ae_eq_set.mpr
    ⟨hNull, by rw [hEmpty, measure_empty]⟩)

private theorem half_end_image_subset {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    surfaceEndParam d side '' endFundamentalDomain ⊆ Set.range (KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualOpenSurfaceEnd d side) := by
  rintro _ ⟨z,hz,rfl⟩
  have ht : 0 < z 1 := hz.2.2
  refine ⟨originalEndCoordinates (⟨z,ht⟩ : positiveSurfaceParameter), ?_⟩
  exact (surfaceEndParam_eq_originalEnd (d := d) side ⟨z,ht⟩).symm

theorem half_end_disjoint_core {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    Disjoint (Set.range (Completion.surfaceCore d))
      (surfaceEndParam d side '' endFundamentalDomain) :=
  (original_core_positive_end_disjoint d side).mono_right (half_end_image_subset d side)

theorem half_end_disjoint {K : Representative} (d : ImmersedDisk K) :
    Disjoint (surfaceEndParam d false '' endFundamentalDomain)
      (surfaceEndParam d true '' endFundamentalDomain) :=
  (original_positive_ends_disjoint d).mono (half_end_image_subset d false) (half_end_image_subset d true)

#print axioms half_end_inj
#print axioms half_end_cover
#print axioms half_end_measurable
#print axioms half_end_measure
#print axioms half_end_disjoint_core
#print axioms half_end_disjoint

end Knot036.Chart
