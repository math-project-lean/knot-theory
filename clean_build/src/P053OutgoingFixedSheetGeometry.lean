import P053OutgoingDeepEndNativeParameter

/- Original source: P053OutgoingDeepEndFixedSheetLift.lean. Public names and proof bodies preserved. -/
#check "P053OutgoingDeepEndFixedSheetLift_IMPORTS_READY"

/-! The boundary argument remains the literal original GG25/GG41 point.
Its native cap root supplies the P003 Circle-times-normal parameter. Thus
the GG24 sheet remains referenceCover(y), before and after changing time.
No inverse of the coarse boundary covering is selected here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.P002I02 Geometry Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph
open SourceCapFilledTubeDiffeomorph SourceActualCapNativeChartReadout SourceCapFilledChartedSpace
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube SourceCapFilledProjectionNeighborhood
open SourceSphereBoundaryDifferential
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryFullNativeCover
open BoundaryActualNormalIsometry BoundaryConnectionRestriction
open KnotHolonomy.ContractRevision20261020 NativeCoverCoefficientCurvature NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.P002I02
open Geometry
open Geometry.GG13CoverNative Geometry.GG20 Geometry.GG22 Geometry.GG24
open Geometry.GG26CanonicalFibre Geometry.GG41Original Geometry.GG41Product
open P037OriginalProduct P037OriginalFlat P037SameWitness P053OriginalDeepEnd P026Ordinary

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap)

def fixedSheetBoundaryDomain : TopologicalSpace.Opens (OutgoingBoundary x d n) :=
  outgoingNativeBoundaryOpen x d n hn R cap a₀ univ isOpen_univ

def fixedSheetTube (y : OutgoingBoundary x d n) : Source :=
  let a := outgoingBoundaryCollarCoordinates x d n hn cap a₀ y
  (a.1.1,(R.root a).2)

#check "P053OutgoingDeepEndFixedSheetLift_PHYSICAL_BEGIN"
theorem fixedSheetTube_physical (y : fixedSheetBoundaryDomain x d n hn R cap a₀) :
    tubeMap d.representative (tubeSourceCover n
      (fixedSheetTube x d n hn R cap a₀ y.val)) = y.val.val.2 := by
  let a := outgoingBoundaryNativeCoordinates x d n hn cap a₀ y.val
  let q : CollarNormalSource x d :=
    (capIntrinsicCollarInverse x d a.1.val,a.2.val)
  have ha : capFullChartMap x d n cap a = y.val.val.1 :=
    outgoingBoundaryNativeCoordinates_value x d n hn cap a₀ y.val y.property.1
  have hzero : q.1.2.val = 0 := outgoingNativeBoundary_time_zero x d n R cap a y.val
    ha y.property.2.1 y.property.2.2.1 y.property.2.2.2.1
  have hproj : (capBranchedProjection x d n (capFullChartMap x d n cap a)).val =
      capBoundaryTube x d ((q.1.1,coverMap n (R.root q).2),q.1.2.val) := by
    rw [capFilledChart_collar_projection x d n cap a y.property.2.1]
    exact R.projection_eq q.1 y.property.2.2.1 q.2
  rw [hzero,capBoundaryTube_time_zero,ha] at hproj
  apply Subtype.ext
  exact hproj.symm.trans y.val.property

theorem fixedSheetTube_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) sourceModel ∞
      (fun y : fixedSheetBoundaryDomain x d n hn R cap a₀ =>
        fixedSheetTube x d n hn R cap a₀ y.val) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  intro y
  have hq := (outgoingBoundaryCollarCoordinates_smoothAt x d n hn cap a₀ y.val
    y.property.1 y.property.2.1).comp y
      (contMDiff_subtype_val (U := fixedSheetBoundaryDomain x d n hn R cap a₀)).contMDiffAt
  have hsource : outgoingBoundaryCollarCoordinates x d n hn cap a₀ y.val ∈ R.root.source :=
    R.source_on ⟨y.property.2.2.1,mem_univ _⟩
  have hr := (R.root.contMDiffOn_toFun.contMDiffAt
    (R.root.open_source.mem_nhds hsource)).comp y hq
  exact hq.fst.fst.prodMk hr.snd

theorem fixedSheetTube_normal_ne
    (y : fixedSheetBoundaryDomain x d n hn R cap a₀)
    (hy : y.val ∈ outgoingRegularBoundaryOpen x d n) :
    (fixedSheetTube x d n hn R cap a₀ y.val).2 ≠ 0 := by
  intro he
  have hp := fixedSheetTube_physical x d n hn R cap a₀ y
  change tubeMap d.representative
    ((fixedSheetTube x d n hn R cap a₀ y.val).1,
      coverMap n (fixedSheetTube x d n hn R cap a₀ y.val).2) = y.val.val.2 at hp
  rw [he,show coverMap n (0 : KnotHolonomy.Dots.SharedGeometry.E2) = 0 from by simp [coverMap],tubeMap_zero] at hp
  exact hy ⟨(fixedSheetTube x d n hn R cap a₀ y.val).1,hp⟩

def fixedSheetProduct
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) : fullEndSource :=
  (fixedSheetTube x d n hn R cap a₀ q.1.val,q.2)

theorem fixedSheetProduct_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff OutgoingNativeProductModel fullEndModel ∞
      (fixedSheetProduct x d n hn R cap a₀) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (fixedSheetTube_smooth x d n hn R cap a₀).prodMap contMDiff_id

/-- The root and cap chart are selected by the published original boundary
construction at the given actual axis point. -/
theorem exists_fixedSheet_axis_data (y : OutgoingBoundary x d n)
    (hy : y.val.2 ∈ range d.representative) :
    ∃ cap : CapSurface x, ∃ a₀ : CapSmoothFullDomain x d cap, ∃ circle : Circle,
      y ∈ fixedSheetBoundaryDomain x d n hn (capActualBoundaryRoot x d n hn circle) cap a₀ ∧
      fixedSheetTube x d n hn (capActualBoundaryRoot x d n hn circle) cap a₀ y = (circle,0) := by
  have hd : (capBranchedProjection x d n y.val.1).val ∈ sourceCapDivisor x d := by
    have hp : (capBranchedProjection x d n y.val.1).val = y.val.2.val := y.property
    rw [hp]
    exact (sourceCap_boundary_iff x d y.val.2).2 hy
  obtain ⟨cap,hcap⟩ := (capBranchedProjection_divisor_iff x d n y.val.1).1 hd
  have hcb := outgoingAxisBase_boundary x d n cap y hcap
  have hcr := capIntrinsicCollarRegion_contains_boundary x d cap hcb
  let q := capIntrinsicCollarInverse x d cap
  have hzero : q.2.val = 0 := by
    apply (capCollarParameter_boundary_iff x d q).1
    rw [capIntrinsicCollarInverse_right x d cap hcr]
    exact hcb
  let R₀ := capActualBoundaryRoot x d n hn q.1
  have hqR : q ∈ R₀.baseSet := by
    have he : q = collarZero x d q.1 := Prod.ext rfl (Subtype.ext hzero)
    rw [he]
    exact capActualBoundaryRoot_contains x d n hn q.1
  let a₁ : CapSmoothFullDomain x d cap := capFullChartAnchor x d cap
  have ha : capFullChartMap x d n cap a₁ = y.val.1 :=
    (capFullChart_anchor x d n cap).trans hcap
  have hay : outgoingBoundaryNativeCoordinates x d n hn cap a₁ y = a₁ :=
    outgoingBoundaryNativeCoordinates_of_chart x d n hn cap a₁ a₁ y ha
  have hwy : outgoingBoundaryCollarCoordinates x d n hn cap a₁ y = (q,0) := by
    unfold outgoingBoundaryCollarCoordinates
    rw [hay]
    rfl
  refine ⟨cap,a₁,q.1,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,mem_univ _⟩
    · rw [← ha,← capFilledTubeDiffeomorph_actual x d n hn cap]
      exact (capFilledTubeDiffeomorph x d n hn cap a₁).property
    · rw [hay]
      exact hcr
    · rw [hwy]
      exact hqR
    · rw [hay]
      change ‖(0 : KnotHolonomy.Dots.SharedGeometry.E2)‖ < tubeRadius d.representative
      simpa only [norm_zero] using tubeRadius_pos d.representative
  · change ((outgoingBoundaryCollarCoordinates x d n hn cap a₁ y).1.1,
      (R₀.root (outgoingBoundaryCollarCoordinates x d n hn cap a₁ y)).2) = _
    rw [hwy]
    refine Prod.ext (by rfl) ?_
    apply norm_eq_zero.mp
    rw [R₀.norm_eq q hqR (0 : KnotHolonomy.Dots.SharedGeometry.E2),norm_zero]

variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)

def fixedSheetLift
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 :=
  H.chart (fixedSheetProduct x d n hn R cap a₀ q)

def fixedSheetLiftDomain :
    TopologicalSpace.Opens (fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime) :=
  ⟨fixedSheetProduct x d n hn R cap a₀ ⁻¹' H.chart.source,by
    letI := outgoingBoundaryChartedSpace x d n hn
    exact H.chart.open_source.preimage (fixedSheetProduct_smooth x d n hn R cap a₀).continuous⟩

theorem fixedSheetLift_physical
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime)
    (hq : fixedSheetProduct x d n hn R cap a₀ q ∈ H.chart.source) :
    uniformizingMap S.completion n (S.atlas.charts c).chart
      (fixedSheetLift x d n hn R cap a₀ S c b H q) =
        openEndMap (d := d.disk) true (q.1.val.val.2,q.2) := by
  rw [fixedSheetLift,H.physical_square _ hq]
  change openEndMap (d := d.disk) true
    (tubeMap d.representative (tubeSourceCover n
      (fixedSheetTube x d n hn R cap a₀ q.1.val)),q.2) = _
  rw [fixedSheetTube_physical]

theorem fixedSheetLift_smoothAt
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime)
    (hq : fixedSheetProduct x d n hn R cap a₀ q ∈ H.chart.source) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiffAt OutgoingNativeProductModel 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) ∞
      (fixedSheetLift x d n hn R cap a₀ S c b H) q := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (H.chart.contMDiffOn.contMDiffAt (H.chart.open_source.mem_nhds hq)).comp q
    (fixedSheetProduct_smooth x d n hn R cap a₀).contMDiffAt

theorem fixedSheetLift_offAxis
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime)
    (hq : fixedSheetProduct x d n hn R cap a₀ q ∈ H.chart.source)
    (hy : q.1.val ∈ outgoingRegularBoundaryOpen x d n) :
    fixedSheetLift x d n hn R cap a₀ S c b H q ∈ OffAxisSource n (S.atlas.charts c).chart := by
  apply (KnotHolonomy.P002I02.originalOffAxis_iff_normalProjection_ne_zero
    S.bundle (S.atlas.charts c)).mpr
  refine ⟨H.target_uniform (H.chart.map_source hq),?_⟩
  intro he
  have hnrm := H.normal_norm (fixedSheetProduct x d n hn R cap a₀ q) hq
  change ‖normalProjection (fixedSheetLift x d n hn R cap a₀ S c b H q)‖ =
    ‖(fixedSheetTube x d n hn R cap a₀ q.1.val).2‖ at hnrm
  rw [he,norm_zero] at hnrm
  exact fixedSheetTube_normal_ne x d n hn R cap a₀ q.1 hy (norm_eq_zero.mp hnrm.symm)

theorem actual_axis_fixedSheet_lift
    (hS : S.GeometryConditions) (y : OutgoingBoundary x d n)
    (hy : y.val.2 ∈ range d.representative)
    (t : Completion.PositiveTime) (ht : 1 < t.val) :
    ∃ cap : CapSurface x, ∃ a₀ : CapSmoothFullDomain x d cap, ∃ circle : Circle,
      ∃ hdom : y ∈ fixedSheetBoundaryDomain x d n hn
        (capActualBoundaryRoot x d n hn circle) cap a₀,
      (⟨y,hdom⟩,t) ∈ fixedSheetLiftDomain x d n hn
        (capActualBoundaryRoot x d n hn circle) cap a₀ S
        (endSurfacePoint true t circle) (circle,t) (actualFullLift S hS true t ht circle) := by
  obtain ⟨cap,a₀,circle,hdom,haxis⟩ := exists_fixedSheet_axis_data x d n hn y hy
  refine ⟨cap,a₀,circle,hdom,?_⟩
  change (fixedSheetTube x d n hn (capActualBoundaryRoot x d n hn circle) cap a₀ y,t) ∈
    (actualFullLift S hS true t ht circle).chart.source
  rw [haxis]
  exact (actualFullLift S hS true t ht circle).axis_mem

/-- Here p is the original boundary argument, so native_parameter_frame
uses its original referenceCover sheet literally on the entire stated
punctured source. The posting equality is derived, not assumed. -/
theorem fixed_sheet_native_parameter
    (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
    (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (pos : PositiveNormalConvention S)
    (p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → outgoingRegularBoundaryOpen x d n × Completion.PositiveTime)
    (hwindow : ∀ z, (p z).1.val ∈ fixedSheetBoundaryDomain x d n hn R cap a₀)
    (hlift : ∀ z, fixedSheetProduct x d n hn R cap a₀ (⟨(p z).1.val,hwindow z⟩,(p z).2)
      ∈ H.chart.source) :
    let γ := fun z => fixedSheetLift x d n hn R cap a₀ S c b H (⟨(p z).1.val,hwindow z⟩,(p z).2)
    let hoff := fun z => fixedSheetLift_offAxis x d n hn R cap a₀ S c b H
      (⟨(p z).1.val,hwindow z⟩,(p z).2) (hlift z) (p z).1.property
    ∃ J : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel,
      (∀ v z, HEq (((S.atlas.charts c).fiberIsometry ⟨γ z,hoff z⟩).symm (J z v))
        (outgoingFibre x d n S hn anchor w hS hAb (p z).1 (p z).2 v)) ∧
      (∀ z, ContinuousAt p z → ContDiffAt ℝ ∞ γ z →
        ContDiffAt ℝ ∞ (fun y => (J y).toContinuousLinearEquiv.toContinuousLinearMap) z) ∧
      (∀ v z, ContinuousAt p z → ContDiffAt ℝ ∞ γ z → 1 < (p z).2.val →
        ∀ a, fderiv ℝ (fun y => J y v) z a +
          actualReferenceCoverCoefficients S hS c (γ z) (fderiv ℝ γ z a) (J z v) = 0) := by
  dsimp only
  apply native_parameter_frame x d n S hn anchor w hS hAb pos c
  intro z
  apply Subtype.ext
  exact fixedSheetLift_physical x d n hn R cap a₀ S c b H
    (⟨(p z).1.val,hwindow z⟩,(p z).2) (hlift z)

#print axioms fixedSheetTube_physical
#print axioms fixedSheetTube_smooth
#print axioms exists_fixedSheet_axis_data
#print axioms fixedSheetLift_physical
#print axioms fixedSheetLift_offAxis
#print axioms actual_axis_fixedSheet_lift
#print axioms fixed_sheet_native_parameter
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

end -- original top-level noncomputable section

/- Original source: P053OutgoingFixedSheetRootReadback.lean. Public names and proof bodies preserved. -/
#check "P053OutgoingFixedSheetRootReadback_IMPORTS_READY"

/-! The inverse is the original cap root inverse at collar clock zero,
followed by P015's original full GG25 boundary map. It is the inverse of
the fixed-sheet forward parameter, including the axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.P002I02 Geometry Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualSeifertCap SourceActualCapNormalCharts SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceActualCapNativeRootMetric SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph
open SourceCapFilledTubeDiffeomorph SourceActualCapNativeChartReadout SourceCapFilledChartedSpace
open SourceActualCapNativeBoundaryGerm SourceActualCapBoundaryTube SourceCapFilledProjectionNeighborhood
open SourceSphereBoundaryDifferential
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG41Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap)

def fixedSheetRootInput (q : Source) : CollarNormalSource x d :=
  (collarZero x d q.1,q.2)

theorem fixedSheetRootInput_smooth :
    ContMDiff sourceModel CollarNormalModel ∞ (fixedSheetRootInput x d) :=
  (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd

def fixedSheetRootPreimage (q : Source) : CollarNormalSource x d :=
  R.root.symm (fixedSheetRootInput x d q)

def fixedSheetRootSet : Set Source :=
  {q | fixedSheetRootInput x d q ∈ R.root.target ∧
    fixedSheetRootPreimage x d n R q ∈ outgoingRootZeroOpen x d n R cap ∧
    (fixedSheetRootPreimage x d n R q).1 ∈ R.baseSet}

theorem fixedSheetRootSet_open : IsOpen (fixedSheetRootSet x d n R cap) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hi := (fixedSheetRootInput_smooth x d).continuous.continuousAt (x := q)
  have hp : ContinuousAt (fixedSheetRootPreimage x d n R) q :=
    (R.root.contMDiffOn_invFun.contMDiffAt (R.root.open_target.mem_nhds hq.1)).continuousAt.comp hi
  have h₁ : ∀ᶠ p in 𝓝 q, fixedSheetRootInput x d p ∈ R.root.target :=
    hi.preimage_mem_nhds (R.root.open_target.mem_nhds hq.1)
  have h₂ : ∀ᶠ p in 𝓝 q,
      fixedSheetRootPreimage x d n R p ∈ outgoingRootZeroOpen x d n R cap :=
    hp.preimage_mem_nhds ((outgoingRootZeroOpen x d n R cap).isOpen.mem_nhds hq.2.1)
  have h₃ : ∀ᶠ p in 𝓝 q, (fixedSheetRootPreimage x d n R p).1 ∈ R.baseSet :=
    hp.fst.preimage_mem_nhds (R.baseSet_open.mem_nhds hq.2.2)
  exact h₁.and (h₂.and h₃)

def fixedSheetRootDomain : TopologicalSpace.Opens Source :=
  ⟨fixedSheetRootSet x d n R cap,fixedSheetRootSet_open x d n R cap⟩

def fixedSheetRootBoundary (q : fixedSheetRootDomain x d n R cap) : OutgoingBoundary x d n :=
  outgoingRootZeroBoundary x d n R cap a₀
    ⟨fixedSheetRootPreimage x d n R q.val,q.property.2.1⟩

theorem fixedSheetRootBoundary_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff sourceModel (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (fixedSheetRootBoundary x d n R cap a₀) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  have hp : ContMDiff sourceModel CollarNormalModel ∞
      (fun q : fixedSheetRootDomain x d n R cap =>
        (⟨fixedSheetRootPreimage x d n R q.val,q.property.2.1⟩ :
          outgoingRootZeroOpen x d n R cap)) := by
    apply (ContMDiff.subtypeVal_comp_iff (outgoingRootZeroOpen x d n R cap) _).mp
    intro q
    change ContMDiffAt sourceModel CollarNormalModel ∞
      (fun q : fixedSheetRootDomain x d n R cap =>
        R.root.symm (fixedSheetRootInput x d q.val)) q
    have hi := (fixedSheetRootInput_smooth x d).contMDiffAt.comp q
      (contMDiff_subtype_val (U := fixedSheetRootDomain x d n R cap)).contMDiffAt
    exact (R.root.contMDiffOn_invFun.contMDiffAt (R.root.open_target.mem_nhds q.property.1)).comp q hi
  exact (outgoingRootZeroBoundary_smooth x d n hn R cap a₀).comp hp

theorem fixedSheetRootBoundary_physical (q : fixedSheetRootDomain x d n R cap) :
    (fixedSheetRootBoundary x d n R cap a₀ q).val.2 =
      tubeMap d.representative (tubeSourceCover n q.val) := by
  let w := fixedSheetRootPreimage x d n R q.val
  have hr : R.root w = fixedSheetRootInput x d q.val := R.root.right_inv q.property.1
  have hb : w.1 = collarZero x d q.val.1 :=
    (R.base_eq w.1 q.property.2.2 w.2).symm.trans (congrArg Prod.fst hr)
  have hv : (R.root w).2 = q.val.2 := congrArg Prod.snd hr
  change tubeMap d.representative (w.1.1,coverMap n (R.root w).2) = _
  rw [hb,hv]
  rfl

theorem fixedSheetRootPreimage_forward
    (y : fixedSheetBoundaryDomain x d n hn R cap a₀) :
    fixedSheetRootPreimage x d n R (fixedSheetTube x d n hn R cap a₀ y.val) =
      outgoingBoundaryCollarCoordinates x d n hn cap a₀ y.val := by
  let a := outgoingBoundaryNativeCoordinates x d n hn cap a₀ y.val
  let w := outgoingBoundaryCollarCoordinates x d n hn cap a₀ y.val
  have ha := outgoingBoundaryNativeCoordinates_value x d n hn cap a₀ y.val y.property.1
  have hzero : w.1.2.val = 0 := outgoingNativeBoundary_time_zero x d n R cap a y.val
    ha y.property.2.1 y.property.2.2.1 y.property.2.2.2.1
  have hb : collarZero x d w.1.1 = w.1 := Prod.ext rfl (Subtype.ext hzero.symm)
  have hroot : fixedSheetRootInput x d (fixedSheetTube x d n hn R cap a₀ y.val) = R.root w := by
    change (collarZero x d w.1.1,(R.root w).2) = R.root w
    rw [hb]
    exact Prod.ext (R.base_eq w.1 y.property.2.2.1 w.2).symm rfl
  unfold fixedSheetRootPreimage
  rw [hroot]
  exact R.root.left_inv (R.source_on ⟨y.property.2.2.1,mem_univ _⟩)

theorem fixedSheetTube_mem_rootDomain
    (y : fixedSheetBoundaryDomain x d n hn R cap a₀) :
    fixedSheetTube x d n hn R cap a₀ y.val ∈ fixedSheetRootDomain x d n R cap := by
  let a := outgoingBoundaryNativeCoordinates x d n hn cap a₀ y.val
  let w := outgoingBoundaryCollarCoordinates x d n hn cap a₀ y.val
  have ha := outgoingBoundaryNativeCoordinates_value x d n hn cap a₀ y.val y.property.1
  have hzero : w.1.2.val = 0 := outgoingNativeBoundary_time_zero x d n R cap a y.val
    ha y.property.2.1 y.property.2.2.1 y.property.2.2.2.1
  have hb : collarZero x d w.1.1 = w.1 := Prod.ext rfl (Subtype.ext hzero.symm)
  have hinput : fixedSheetRootInput x d (fixedSheetTube x d n hn R cap a₀ y.val) = R.root w := by
    change (collarZero x d w.1.1,(R.root w).2) = R.root w
    rw [hb]
    exact Prod.ext (R.base_eq w.1 y.property.2.2.1 w.2).symm rfl
  refine ⟨?_,?_,?_⟩
  · rw [hinput]
    exact R.root.map_source (R.source_on ⟨y.property.2.2.1,mem_univ _⟩)
  · rw [fixedSheetRootPreimage_forward]
    change outgoingRootZeroInput x d w ∈ outgoingRootValid x d n R cap
    have hzinput : outgoingRootZeroInput x d w = (w,w.1) := Prod.ext rfl hb
    rw [hzinput]
    apply outgoingRootValid_same x d n R cap w y.property.2.2.1
    · change capCollarParameter x d (capIntrinsicCollarInverse x d a.1.val) ∈ _
      rw [capIntrinsicCollarInverse_right x d a.1.val y.property.2.1]
      exact a.1.property
    · exact a.2.property
  · rw [fixedSheetRootPreimage_forward]
    exact y.property.2.2.1

#check "P053OutgoingFixedSheetRootReadback_EXACT_ORIGINAL_POINT_BEGIN"
theorem fixedSheetRootBoundary_forward
    (y : fixedSheetBoundaryDomain x d n hn R cap a₀) :
    fixedSheetRootBoundary x d n R cap a₀
      ⟨fixedSheetTube x d n hn R cap a₀ y.val,
        fixedSheetTube_mem_rootDomain x d n hn R cap a₀ y⟩ = y.val := by
  let a := outgoingBoundaryNativeCoordinates x d n hn cap a₀ y.val
  let w := outgoingBoundaryCollarCoordinates x d n hn cap a₀ y.val
  have ha := outgoingBoundaryNativeCoordinates_value x d n hn cap a₀ y.val y.property.1
  have hzero : w.1.2.val = 0 := outgoingNativeBoundary_time_zero x d n R cap a y.val
    ha y.property.2.1 y.property.2.2.1 y.property.2.2.2.1
  have hb : collarZero x d w.1.1 = w.1 := Prod.ext rfl (Subtype.ext hzero.symm)
  apply outgoingBoundary_eq_of_cap x d n
  change outgoingRootMoveCap x d n R cap a₀
    (outgoingRootZeroInput x d
      (fixedSheetRootPreimage x d n R (fixedSheetTube x d n hn R cap a₀ y.val))) = y.val.val.1
  rw [fixedSheetRootPreimage_forward]
  have hzinput : outgoingRootZeroInput x d w = (w,w.1) := Prod.ext rfl hb
  rw [hzinput]
  exact (outgoingRootMoveCap_same x d n R cap a₀ a y.property.2.1 y.property.2.2.1).trans ha

theorem fixedSheetRootPreimage_base (q : fixedSheetRootDomain x d n R cap) :
    (fixedSheetRootPreimage x d n R q.val).1 = collarZero x d q.val.1 := by
  have hr := R.root.right_inv q.property.1
  exact (R.base_eq (fixedSheetRootPreimage x d n R q.val).1 q.property.2.2
    (fixedSheetRootPreimage x d n R q.val).2).symm.trans (congrArg Prod.fst hr)

theorem fixedSheetRootBoundary_native_coordinates (q : fixedSheetRootDomain x d n R cap) :
    ((outgoingBoundaryNativeCoordinates x d n hn cap a₀
        (fixedSheetRootBoundary x d n R cap a₀ q)).1.val,
      (outgoingBoundaryNativeCoordinates x d n hn cap a₀
        (fixedSheetRootBoundary x d n R cap a₀ q)).2.val) =
      (capCollarParameter x d (fixedSheetRootPreimage x d n R q.val).1,
        (fixedSheetRootPreimage x d n R q.val).2) := by
  let w := fixedSheetRootPreimage x d n R q.val
  let z := outgoingRootZeroInput x d w
  have hz : z ∈ outgoingRootValid x d n R cap := q.property.2.1
  have hb : w.1 = collarZero x d q.val.1 :=
    fixedSheetRootPreimage_base x d n R cap q
  have hi : z = (w,w.1) := by
    change (w,collarZero x d w.1.1) = (w,w.1)
    refine Prod.ext (by rfl) ?_
    change collarZero x d w.1.1 = w.1
    exact (congrArg (collarZero x d) (congrArg Prod.fst hb)).trans hb.symm
  have hm : outgoingRootMove x d n R z = w := by
    rw [hi]
    exact outgoingRootMove_same x d n R w q.property.2.2
  let a := outgoingRootMoveCoordinates x d n R cap a₀ z
  have hc : outgoingBoundaryNativeCoordinates x d n hn cap a₀
      (fixedSheetRootBoundary x d n R cap a₀ q) = a :=
    outgoingBoundaryNativeCoordinates_of_chart x d n hn cap a₀ a
      (fixedSheetRootBoundary x d n R cap a₀ q) rfl
  rw [hc]
  have hv := outgoingRootMoveCoordinates_value x d n R cap a₀ z
    hz.2.2.2.1 hz.2.2.2.2
  simpa only [hm] using hv

theorem fixedSheetRootBoundary_collar (q : fixedSheetRootDomain x d n R cap) :
    outgoingBoundaryCollarCoordinates x d n hn cap a₀
      (fixedSheetRootBoundary x d n R cap a₀ q) = fixedSheetRootPreimage x d n R q.val := by
  have hv := fixedSheetRootBoundary_native_coordinates x d n hn R cap a₀ q
  change (capIntrinsicCollarInverse x d
      (outgoingBoundaryNativeCoordinates x d n hn cap a₀
        (fixedSheetRootBoundary x d n R cap a₀ q)).1.val,
    (outgoingBoundaryNativeCoordinates x d n hn cap a₀
      (fixedSheetRootBoundary x d n R cap a₀ q)).2.val) = _
  have hv₁ := congrArg Prod.fst hv
  have hv₂ := congrArg Prod.snd hv
  dsimp only [Prod.fst,Prod.snd] at hv₁ hv₂
  rw [hv₁,hv₂,capIntrinsicCollarInverse_left]

/-- The opposite readback uses the same original root on its entire
stated source; no inverse identity is supplied as an assumption. -/
theorem fixedSheetTube_rootBoundary (q : fixedSheetRootDomain x d n R cap) :
    fixedSheetTube x d n hn R cap a₀ (fixedSheetRootBoundary x d n R cap a₀ q) = q.val := by
  change ((outgoingBoundaryCollarCoordinates x d n hn cap a₀
      (fixedSheetRootBoundary x d n R cap a₀ q)).1.1,
    (R.root (outgoingBoundaryCollarCoordinates x d n hn cap a₀
      (fixedSheetRootBoundary x d n R cap a₀ q))).2) = _
  rw [fixedSheetRootBoundary_collar]
  have hb := congrArg Prod.fst (fixedSheetRootPreimage_base x d n R cap q)
  have hnrm := congrArg Prod.snd (R.root.right_inv q.property.1)
  apply Prod.ext
  · exact hb
  · exact hnrm

theorem fixedSheetTube_normal_norm (y : fixedSheetBoundaryDomain x d n hn R cap a₀) :
    ‖(fixedSheetTube x d n hn R cap a₀ y.val).2‖ =
      ‖(outgoingBoundaryNativeCoordinates x d n hn cap a₀ y.val).2.val‖ :=
  R.norm_eq (outgoingBoundaryCollarCoordinates x d n hn cap a₀ y.val).1
    y.property.2.2.1 (outgoingBoundaryCollarCoordinates x d n hn cap a₀ y.val).2

theorem fixedSheetRootBoundary_mem_boundaryDomain
    (q : fixedSheetRootDomain x d n R cap)
    (hradius : ‖q.val.2‖ < tubeRadius d.representative) :
    fixedSheetRootBoundary x d n R cap a₀ q ∈ fixedSheetBoundaryDomain x d n hn R cap a₀ := by
  letI := capFilledChartedSpace x d n hn
  let w := fixedSheetRootPreimage x d n R q.val
  have hv := fixedSheetRootBoundary_native_coordinates x d n hn R cap a₀ q
  have hv₁ := congrArg Prod.fst hv
  have hv₂ := congrArg Prod.snd hv
  dsimp only [Prod.fst,Prod.snd] at hv₁ hv₂
  have hs : w.1 ∈ (capIntrinsicCollar x d).source := by
    change w.1.2.val < capCollarWidth x d
    exact (R.depth q.property.2.2).trans (capNativeCollarWidth_lt x d)
  refine ⟨?_,?_,?_,?_,mem_univ _⟩
  · change capFullChartMap x d n cap
      (outgoingRootMoveCoordinates x d n R cap a₀ (outgoingRootZeroInput x d w)) ∈ _
    rw [← capFilledTubeDiffeomorph_actual x d n hn cap]
    exact (capFilledTubeDiffeomorph x d n hn cap
      (outgoingRootMoveCoordinates x d n R cap a₀ (outgoingRootZeroInput x d w))).property
  · rw [hv₁]
    exact (capIntrinsicCollar x d).map_source hs
  · rw [fixedSheetRootBoundary_collar]
    exact q.property.2.2
  · rw [hv₂]
    have hr : (R.root w).2 = q.val.2 := congrArg Prod.snd (R.root.right_inv q.property.1)
    have he := R.norm_eq w.1 q.property.2.2 w.2
    rw [hr] at he
    exact he.symm.trans_lt hradius

#print axioms fixedSheetRootSet_open
#print axioms fixedSheetRootBoundary_smooth
#print axioms fixedSheetRootBoundary_physical
#print axioms fixedSheetTube_mem_rootDomain
#print axioms fixedSheetRootBoundary_forward
#print axioms fixedSheetRootBoundary_native_coordinates
#print axioms fixedSheetRootBoundary_collar
#print axioms fixedSheetTube_rootBoundary
#print axioms fixedSheetTube_normal_norm
#print axioms fixedSheetRootBoundary_mem_boundaryDomain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

end -- original top-level noncomputable section

/- Original source: P053OutgoingFixedSheetNativeReadback.lean. Public names and proof bodies preserved. -/
#check "P053OutgoingFixedSheetNativeReadback_IMPORTS_READY"

/-! A single full original native neighborhood, including its branch
axis, is read into the original GG25 boundary and arbitrary physical end
time. On forward points this is literally the initial boundary point,
so its reference-band GG24 sheet is unchanged on the whole puncture. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.P002I02 Geometry Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open BoundaryFullNativeCover BoundaryConnectionRestriction
open SourceActualCapNativeRootMetric
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open Geometry.GG41Original

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)

def fixedSheetNativeDomain : TopologicalSpace.Opens (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  ⟨H.chart.target ∩ H.chart.symm ⁻¹'
      (Prod.fst ⁻¹' fixedSheetRootDomain x d n R cap),by
    exact H.chart.symm.contMDiffOn.continuousOn.isOpen_inter_preimage
      H.chart.open_target ((fixedSheetRootDomain x d n R cap).isOpen.preimage continuous_fst)⟩

def fixedSheetNativeParameter (z : fixedSheetNativeDomain x d n R cap S c b H) :
    OutgoingBoundary x d n × Completion.PositiveTime :=
  (fixedSheetRootBoundary x d n R cap a₀
    ⟨(H.chart.symm z.val).1,z.property.2⟩,(H.chart.symm z.val).2)

theorem fixedSheetNativeParameter_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) OutgoingNativeProductModel ∞
      (fixedSheetNativeParameter x d n R cap a₀ S c b H) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  have hH : ContMDiff 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) fullEndModel ∞
      (fun z : fixedSheetNativeDomain x d n R cap S c b H => H.chart.symm z.val) := by
    intro z
    exact (H.chart.symm.contMDiffOn.contMDiffAt (H.chart.open_target.mem_nhds z.property.1)).comp z
      (contMDiff_subtype_val (U := fixedSheetNativeDomain x d n R cap S c b H)).contMDiffAt
  have hroot : ContMDiff 𝓘(ℝ,KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) sourceModel ∞
      (fun z : fixedSheetNativeDomain x d n R cap S c b H =>
        (⟨(H.chart.symm z.val).1,z.property.2⟩ : fixedSheetRootDomain x d n R cap)) := by
    apply (ContMDiff.subtypeVal_comp_iff (fixedSheetRootDomain x d n R cap) _).mp
    exact hH.fst
  exact ((fixedSheetRootBoundary_smooth x d n hn R cap a₀).comp hroot).prodMk hH.snd

theorem fixedSheetNativeParameter_physical
    (z : fixedSheetNativeDomain x d n R cap S c b H) :
    uniformizingMap S.completion n (S.atlas.charts c).chart z.val =
      openEndMap (d := d.disk) true
        ((fixedSheetNativeParameter x d n R cap a₀ S c b H z).1.val.2,
          (fixedSheetNativeParameter x d n R cap a₀ S c b H z).2) := by
  have hp := H.physical_square (H.chart.symm z.val) (H.chart.map_target z.property.1)
  have he := (congrArg (uniformizingMap S.completion n (S.atlas.charts c).chart)
    (H.chart.right_inv z.property.1)).symm.trans hp
  change uniformizingMap S.completion n (S.atlas.charts c).chart z.val =
    openEndMap (d := d.disk) true
      ((fixedSheetRootBoundary x d n R cap a₀ ⟨(H.chart.symm z.val).1,z.property.2⟩).val.2,
        (H.chart.symm z.val).2)
  rw [fixedSheetRootBoundary_physical]
  exact he

theorem fixedSheetNativeParameter_time
    (z : fixedSheetNativeDomain x d n R cap S c b H) :
    1 < (fixedSheetNativeParameter x d n R cap a₀ S c b H z).2.val :=
  H.source_time (H.chart.symm z.val) (H.chart.map_target z.property.1)

theorem fixedSheetNativeParameter_regular
    (z : fixedSheetNativeDomain x d n R cap S c b H)
    (hz : z.val ∈ OffAxisSource n (S.atlas.charts c).chart) :
    (fixedSheetNativeParameter x d n R cap a₀ S c b H z).1 ∈ outgoingRegularBoundaryOpen x d n := by
  intro hy
  have hsurf : uniformizingMap S.completion n (S.atlas.charts c).chart z.val ∈
      range (Completion.surfaceMap d.disk) := by
    rw [fixedSheetNativeParameter_physical x d n R cap a₀ S c b H z]
    change ((fixedSheetNativeParameter x d n R cap a₀ S c b H z).1.val.2,
      (fixedSheetNativeParameter x d n R cap a₀ S c b H z).2) ∈
        Completion.outerOpenEnd d.disk ⁻¹' range (Completion.surfaceMap d.disk)
    rw [S.completion.outerOpenEnd_surface_preimage]
    exact hy
  exact (coverPoint n (S.atlas.charts c).chart ⟨z.val,hz⟩).property hsurf

theorem fixedSheetLift_mem_nativeDomain
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime)
    (hq : fixedSheetProduct x d n hn R cap a₀ q ∈ H.chart.source) :
    fixedSheetLift x d n hn R cap a₀ S c b H q ∈ fixedSheetNativeDomain x d n R cap S c b H := by
  refine ⟨H.chart.map_source hq,?_⟩
  change (H.chart.symm (H.chart (fixedSheetProduct x d n hn R cap a₀ q))).1 ∈
    fixedSheetRootDomain x d n R cap
  have hh : H.chart.symm (H.chart (fixedSheetProduct x d n hn R cap a₀ q)) =
      fixedSheetProduct x d n hn R cap a₀ q := H.chart.left_inv hq
  rw [hh]
  exact fixedSheetTube_mem_rootDomain x d n hn R cap a₀ q.1

#check "P053OutgoingFixedSheetNativeReadback_SAME_BOUNDARY_BEGIN"
theorem fixedSheetNativeParameter_forward
    (q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime)
    (hq : fixedSheetProduct x d n hn R cap a₀ q ∈ H.chart.source) :
    fixedSheetNativeParameter x d n R cap a₀ S c b H
      ⟨fixedSheetLift x d n hn R cap a₀ S c b H q,
        fixedSheetLift_mem_nativeDomain x d n hn R cap a₀ S c b H q hq⟩ = (q.1.val,q.2) := by
  have hh : H.chart.symm (H.chart (fixedSheetProduct x d n hn R cap a₀ q)) =
      fixedSheetProduct x d n hn R cap a₀ q := H.chart.left_inv hq
  change (fixedSheetRootBoundary x d n R cap a₀
    ⟨(H.chart.symm (H.chart (fixedSheetProduct x d n hn R cap a₀ q))).1,_⟩,
    (H.chart.symm (H.chart (fixedSheetProduct x d n hn R cap a₀ q))).2) = (q.1.val,q.2)
  simp only [hh]
  apply Prod.ext
  · exact fixedSheetRootBoundary_forward x d n hn R cap a₀ q.1
  · rfl

/-- Every literal outgoing axis point and every original deep end time
has a full native neighborhood with exactly the same boundary/time
readback. The root and full lift are the original constructed suppliers. -/
theorem actual_axis_fixedSheet_native_neighborhood
    (hS : S.GeometryConditions) (y : OutgoingBoundary x d n)
    (hy : y.val.2 ∈ range d.representative)
    (t : Completion.PositiveTime) (ht : 1 < t.val) :
    ∃ cap : CapSurface x, ∃ a₀ : CapSmoothFullDomain x d cap, ∃ circle : Circle,
    ∃ a : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4,
    ∃ ha : a ∈ fixedSheetNativeDomain x d n
      (capActualBoundaryRoot x d n hn circle) cap S
      (endSurfacePoint true t circle) (circle,t) (actualFullLift S hS true t ht circle),
      normalProjection a = 0 ∧
      fixedSheetNativeParameter x d n (capActualBoundaryRoot x d n hn circle) cap a₀ S
        (endSurfacePoint true t circle) (circle,t) (actualFullLift S hS true t ht circle)
        ⟨a,ha⟩ = (y,t) := by
  obtain ⟨cap,a₀,circle,hdom,haxis⟩ := exists_fixedSheet_axis_data x d n hn y hy
  let R := capActualBoundaryRoot x d n hn circle
  let L := actualFullLift S hS true t ht circle
  let q : fixedSheetBoundaryDomain x d n hn R cap a₀ × Completion.PositiveTime :=
    (⟨y,hdom⟩,t)
  have hq : fixedSheetProduct x d n hn R cap a₀ q ∈ L.chart.source := by
    change (fixedSheetTube x d n hn R cap a₀ y,t) ∈ L.chart.source
    rw [haxis]
    exact L.axis_mem
  let a := fixedSheetLift x d n hn R cap a₀ S
    (endSurfacePoint true t circle) (circle,t) L q
  have ha : a ∈ fixedSheetNativeDomain x d n R cap S
      (endSurfacePoint true t circle) (circle,t) L :=
    fixedSheetLift_mem_nativeDomain x d n hn R cap a₀ S
      (endSurfacePoint true t circle) (circle,t) L q hq
  refine ⟨cap,a₀,circle,a,ha,?_,?_⟩
  · apply norm_eq_zero.mp
    have he := L.normal_norm (fixedSheetProduct x d n hn R cap a₀ q) hq
    change ‖normalProjection a‖ = ‖(fixedSheetTube x d n hn R cap a₀ y).2‖ at he
    rw [haxis] at he
    simpa only [norm_zero] using he
  · exact fixedSheetNativeParameter_forward x d n hn R cap a₀ S
      (endSurfacePoint true t circle) (circle,t) L q hq

#print axioms fixedSheetNativeParameter_smooth
#print axioms fixedSheetNativeParameter_physical
#print axioms fixedSheetNativeParameter_regular
#print axioms fixedSheetNativeParameter_forward
#print axioms actual_axis_fixedSheet_native_neighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

end -- original top-level noncomputable section

/- Original source: P053OutgoingFixedSheetNativeParallel.lean. Public names and proof bodies preserved. -/
#check "P053OutgoingFixedSheetNativeParallel_IMPORTS_READY"

/-! One fixed-sheet frame on the whole puncture of the original native
neighborhood. All local proofs use the same literal root readback map;
the constant totalizer is used only outside that puncture. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.P002I02 Geometry Geometry.GG13 Geometry.GG14 Geometry.GG16
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapNormalCharts SourceActualCapBoundaryNormalTrivialization SourceCapBoundaryRootData
open SourceActualCapNativeChartReadout SourceCapFilledChartedSpace SourceCapNativeTubeDiffeomorph
open KnotHolonomy.ContractRevision20261125.P003
open BoundaryActualFullLift BoundaryActualNormalIsometry
open Geometry.GG13CoverNative Geometry.GG24 Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalProduct P037OriginalFlat P037SameWitness P053OriginalDeepEnd

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (R : CapMetricRootData x d n) (cap : CapSurface x)
  (a₀ : CapSmoothFullDomain x d cap)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (c : Completion.Surface d.disk) (b : normalBase)
  (H : FullLift S.completion (S.atlas.charts c).chart true n b)

def fixedSheetNativePuncture : TopologicalSpace.Opens (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) :=
  ⟨fixedSheetNativeDomain x d n R cap S c b H ∩ OffAxisSource n (S.atlas.charts c).chart,
    (fixedSheetNativeDomain x d n R cap S c b H).isOpen.inter (S.atlas.charts c).offAxis_open⟩

theorem fixedSheetNativePuncture_eq :
    (fixedSheetNativePuncture x d n R cap S c b H : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) =
      (fixedSheetNativeDomain x d n R cap S c b H : Set _) ∩ {z | normalProjection z ≠ 0} := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1,((KnotHolonomy.P002I02.originalOffAxis_iff_normalProjection_ne_zero
      S.bundle (S.atlas.charts c)).mp hz.2).2⟩
  · intro hz
    exact ⟨hz.1,(KnotHolonomy.P002I02.originalOffAxis_iff_normalProjection_ne_zero
      S.bundle (S.atlas.charts c)).mpr ⟨H.target_uniform hz.1.1,hz.2⟩⟩

theorem fixedSheetNativePuncture_nonempty
    (z : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz : z ∈ fixedSheetNativeDomain x d n R cap S c b H) :
    (fixedSheetNativePuncture x d n R cap S c b H : Set (KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)).Nonempty := by
  apply Set.Nonempty.of_closure
  refine ⟨z,?_⟩
  exact KnotHolonomy.P002I02.originalOpenSource_subset_closure_offAxis
    S.bundle (S.atlas.charts c)
    (fixedSheetNativeDomain x d n R cap S c b H).isOpen
    (fun _ hy => H.target_uniform hy.1) hz

variable (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S)

#check "P053OutgoingFixedSheetNativeParallel_WHOLE_PUNCTURE_BEGIN"
include pos in
theorem fixed_sheet_whole_punctured_frame
    (z₀ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4) (hz₀ : z₀ ∈ fixedSheetNativePuncture x d n R cap S c b H) :
    ∃ γ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4,
      ∃ hoff : ∀ z, γ z ∈ OffAxisSource n (S.atlas.charts c).chart,
      ∃ p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → outgoingRegularBoundaryOpen x d n × Completion.PositiveTime,
      ∃ J : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → InitialFibre x d S hS hAb anchor ≃ₗᵢ[ℝ] AdjointModel,
        (∀ z ∈ fixedSheetNativePuncture x d n R cap S c b H, γ z = z) ∧
        (∀ z (hz : z ∈ fixedSheetNativePuncture x d n R cap S c b H),
          ((p z).1.val,(p z).2) = fixedSheetNativeParameter x d n R cap a₀ S c b H ⟨z,hz.1⟩) ∧
        (∀ z, actualNativeParameterPoint S c γ hoff z = outgoingSourcePoint x d n S (p z)) ∧
        (∀ v z, HEq (((S.atlas.charts c).fiberIsometry ⟨γ z,hoff z⟩).symm (J z v))
          (outgoingFibre x d n S hn anchor w hS hAb (p z).1 (p z).2 v)) ∧
        ContDiffOn ℝ ∞ (fun z => (J z).toContinuousLinearEquiv.toContinuousLinearMap)
          (fixedSheetNativePuncture x d n R cap S c b H) ∧
        (∀ v z, z ∈ fixedSheetNativePuncture x d n R cap S c b H → ∀ a,
          fderiv ℝ (fun y => J y v) z a + actualReferenceCoverCoefficients S hS c z a (J z v) = 0) := by
  classical
  letI := outgoingBoundaryChartedSpace x d n hn
  let V := fixedSheetNativePuncture x d n R cap S c b H
  let γ : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 := fun z => if z ∈ V then z else z₀
  have hγV (z) : γ z ∈ V := by
    dsimp only [γ]
    split_ifs with hz
    · exact hz
    · exact hz₀
  let hoff := fun z => (hγV z).2
  let N := fun z => fixedSheetNativeParameter x d n R cap a₀ S c b H ⟨γ z,(hγV z).1⟩
  have hreg (z) : (N z).1 ∈ outgoingRegularBoundaryOpen x d n :=
    fixedSheetNativeParameter_regular x d n R cap a₀ S c b H ⟨γ z,(hγV z).1⟩ (hoff z)
  let p : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4 → outgoingRegularBoundaryOpen x d n × Completion.PositiveTime :=
    fun z => (⟨(N z).1,hreg z⟩,(N z).2)
  have hpoint (z) : actualNativeParameterPoint S c γ hoff z = outgoingSourcePoint x d n S (p z) := by
    apply Subtype.ext
    exact fixedSheetNativeParameter_physical x d n R cap a₀ S c b H ⟨γ z,(hγV z).1⟩
  have hgerm (z) (hz : z ∈ V) : γ =ᶠ[𝓝 z] id := by
    filter_upwards [V.isOpen.mem_nhds hz] with y hy
    exact if_pos hy
  have hγsmooth (z) (hz : z ∈ V) : ContDiffAt ℝ ∞ γ z :=
    contDiffAt_id.congr_of_eventuallyEq (hgerm z hz)
  have hp (z) (hz : z ∈ V) : ContinuousAt p z := by
    have harg : ContinuousAt
        (fun y => (⟨γ y,(hγV y).1⟩ : fixedSheetNativeDomain x d n R cap S c b H)) z :=
      tendsto_subtype_rng.mpr (hγsmooth z hz).continuousAt
    have hN : ContinuousAt N z :=
      (fixedSheetNativeParameter_smooth x d n hn R cap a₀ S c b H).continuous.continuousAt.comp harg
    have hfirst : ContinuousAt
        (fun y => (⟨(N y).1,hreg y⟩ : outgoingRegularBoundaryOpen x d n)) z :=
      tendsto_subtype_rng.mpr hN.fst
    exact hfirst.prodMk hN.snd
  obtain ⟨J,hread,hs,hparallel⟩ :=
    native_parameter_frame x d n S hn anchor w hS hAb pos c γ hoff p hpoint
  refine ⟨γ,hoff,p,J,?_,?_,hpoint,hread,?_,?_⟩
  · intro z hz
    exact if_pos hz
  · intro z hz
    have hγz : γ z = z := if_pos hz
    change fixedSheetNativeParameter x d n R cap a₀ S c b H ⟨γ z,(hγV z).1⟩ = _
    exact congrArg (fixedSheetNativeParameter x d n R cap a₀ S c b H) (Subtype.ext hγz)
  · intro z hz
    exact (hs z (hp z hz) (hγsmooth z hz)).contDiffWithinAt
  · intro v z hz a
    have ht : 1 < (p z).2.val :=
      fixedSheetNativeParameter_time x d n R cap a₀ S c b H ⟨γ z,(hγV z).1⟩
    have hd := hparallel v z (hp z hz) (hγsmooth z hz) ht a
    have hγz : γ z = z := if_pos hz
    have hderiv : fderiv ℝ γ z a = a := by
      rw [(hgerm z hz).fderiv_eq]
      simp only [fderiv_id,ContinuousLinearMap.id_apply]
    simpa only [hγz,hderiv] using hd

#print axioms fixedSheetNativePuncture_eq
#print axioms fixedSheetNativePuncture_nonempty
#print axioms fixed_sheet_whole_punctured_frame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

end -- original top-level noncomputable section
