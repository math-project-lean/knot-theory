import KnotHolonomy.ContractRevision20261030.ActualLocalCoulombWeakSystem
import KnotHolonomy.ContractRevision20261030.ActualAmbientEndTranslation
import KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate

/-!
SOURCE_ONLY: no elaboration, native build or axiom execution.

Choose the actual fixed patches for the original ambient [2,3] end slab.
The outer normal/ordinary coordinate compact sets lie over the strict
open strip 1<t<4. The source cutoff equals one on the compact zero-
extension carrier. After the existing actual local weak-system gain
shrinks the domain, an output cutoff equals one on a smaller compact
neighborhood. Its actual same-value bounded Sobolev readout is selected
before every solution, target and outward translation.

At a surface point, the existing proper normal map and its singleton
axis fiber show that the image of the final shrunk neighborhood still
contains an ambient neighborhood. The inner compact is a full preimage
under the original coordinate cover, so it is saturated for the exact
reverse measure comparison. At a complement point, the original
common ordinary chart gives that neighborhood. Compactness of the SAME
ambient [2,3] slab then selects finitely many actual patches, including
the axis. No local analytic property is left as a new input.

The local bounded-map supplier imported above is still SOURCE_ONLY.
This producer does not promote it to PASS. The translated pair/forcing
must still enter the selected fixed local system, and the physical
finite-jet/overlap consumers remain separate. The closed [1,4] slab is
used only as an energy enclosure; all log/PDE domains are strictly t>1.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory TemperedDistribution
open scoped Topology ContDiff Manifold BigOperators BesselPotentialSpace SchwartzMap

namespace KnotHolonomy.ContractRevision20261030.ActualBaselineFixedLocalPatches
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev ASDDomains
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeCovariantCalculus NativeAxisCurvatureUniqueness
open NativeEndReferenceCalculus NativeEndPhysicalInverse NativeEndTranslationSlabs
open NativeTranslatedSlabGluing NativeFixedChartTensorAssembly NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261029.ActualNormalJetGraphEstimate
open KnotHolonomy.ContractRevision20261030
open ActualLocalCoulombWeakSystem ActualAmbientEndTranslation

/-- The cutoffs needed by the localized carrier and by its output norm.
All sets are in the original model; the outer geometry is supplied by O. -/
structure ActualFixedCutoffNest (O : Set (Model 4)) (z0 : Model 4) where
  outer : Set (Model 4)
  outer_compact : IsCompact outer
  outer_subset : outer ⊆ O
  valueCompact : Set (Model 4)
  value_compact : IsCompact valueCompact
  value_subset_outer : valueCompact ⊆ interior outer
  center_value : z0 ∈ interior valueCompact
  chi : ActualNormalCompactTest (interior outer)
  chi_one : ∀ z ∈ valueCompact, chi.fn z = 1
  gainDomain : Set (Model 4)
  gain_open : IsOpen gainDomain
  center_gain : z0 ∈ gainDomain
  gain_subset : gainDomain ⊆ interior valueCompact
  inner : Set (Model 4)
  inner_compact : IsCompact inner
  center_inner : z0 ∈ interior inner
  inner_subset_gain : inner ⊆ gainDomain
  psi : ActualNormalCompactTest gainDomain
  psi_one : ∀ z ∈ inner, psi.fn z = 1
  psi_one_nhds : ∀ z ∈ inner, psi.fn =ᶠ[𝓝 z] (fun _ => 1)

/-- Preserve the neighborhood equality already obtained in the original
compact-cutoff construction. This is an output for later finite jets,
including the boundary of the inner compact, not a new hypothesis. -/
private theorem compactCutoff_one_neighborhood (C U : Set (Model 4))
    (hC : IsCompact C) (hU : IsOpen U) (hsub : C ⊆ U) :
    ∃ psi : Model 4 → ℝ, ContDiff ℝ ∞ psi ∧ HasCompactSupport psi ∧
      tsupport psi ⊆ U ∧ (∀ z ∈ C, psi z = 1) ∧
      ∀ z ∈ C, psi =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨D,hD,hCD,hDU⟩ := exists_compact_between hC hU hsub
  obtain ⟨psi,hOne,hZero,_⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, Model 4))
      hC.isClosed hCD (n := (⊤ : ℕ∞))
  have hsupport : tsupport (psi : Model 4 → ℝ) ⊆ D := by
    apply closure_minimal _ hD.isClosed
    intro z hz
    by_contra hzD
    exact hz (hZero z hzD)
  refine ⟨psi,contMDiff_iff_contDiff.mp psi.contMDiff,
    hD.of_isClosed_subset (isClosed_tsupport psi) hsupport,
    hsupport.trans hDU,?_,?_⟩
  · intro z hz
    exact hOne.self_of_nhdsSet z hz
  · intro z hz
    exact (nhds_le_nhdsSet hz) hOne

namespace ActualFixedCutoffNest
variable {O : Set (Model 4)} {z0 : Model 4} (a : ActualFixedCutoffNest O z0)

theorem valueDomain_subset : interior a.valueCompact ⊆ O :=
  interior_subset.trans (a.value_subset_outer.trans (interior_subset.trans a.outer_subset))

theorem inner_subset : interior a.inner ⊆ O :=
  interior_subset.trans (a.inner_subset_gain.trans (a.gain_subset.trans a.valueDomain_subset))
end ActualFixedCutoffNest

/-- A saturated compact neighborhood inside the final local gain domain.
The proper map here is the original coordinate map Model 4 -> Model 4,
not a totalized physical coverPoint. In the actual producer below W is
already contained in the original uniformizing source. -/
theorem exists_actualAxisSaturatedCompact (nu : ℕ) (z0 : Model 4)
    (haxis : ASDGeometry.normalProjection z0 = 0)
    (W : Set (Model 4)) (hW : IsOpen W) (hzW : z0 ∈ W) :
    ∃ E : Set (Model 4), IsCompact E ∧ z0 ∈ interior E ∧ E ⊆ W ∧
      ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
        (ASDGeometry.normalUniformizingCoordinates nu '' E) ⊆ E := by
  have hn : {y : Model 4 | ∀ z, ASDGeometry.normalUniformizingCoordinates nu z = y → z ∈ W}
      ∈ 𝓝 z0 :=
    (actualNormalUniformizingCoordinates_isProperMap nu).isClosedMap.eventually_nhds_fiber
      (p := fun z => z ∈ W) z0 (by
        intro z hz
        have he : z = z0 := actualNormalUniformizingCoordinates_axis_fibre nu z0 haxis z hz
        subst z
        exact hW.mem_nhds hzW)
  obtain ⟨V,hVsub,hV,hzV⟩ := mem_nhds_iff.mp hn
  obtain ⟨B,hB,hzB,hBV⟩ := exists_compact_subset hV hzV
  let E := ASDGeometry.normalUniformizingCoordinates nu ⁻¹' B
  have hE : IsCompact E :=
    NativeNormalCoverSections.actualNormalUniformizingCoordinates_preimage_isCompact nu B hB
  have hzE : z0 ∈ interior E := by
    have hzB' : ASDGeometry.normalUniformizingCoordinates nu z0 ∈ interior B := by
      simpa only [normalUniformizingCoordinates_eq_self_of_axis nu z0 haxis] using hzB
    have hBn : B ∈ 𝓝 (ASDGeometry.normalUniformizingCoordinates nu z0) :=
      mem_of_superset (isOpen_interior.mem_nhds hzB') interior_subset
    exact mem_interior_iff_mem_nhds.mpr
      ((ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousAt.preimage_mem_nhds hBn)
  refine ⟨E,hE,hzE,?_,?_⟩
  · intro z hz
    exact hVsub (hBV hz) z rfl
  · rintro z ⟨w,hw,he⟩
    change ASDGeometry.normalUniformizingCoordinates nu z ∈ B
    have hwB : ASDGeometry.normalUniformizingCoordinates nu w ∈ B := hw
    exact he ▸ hwB

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualBaselineTailOpen (side : Bool) : Set (Completion.Ambient d) :=
  actualEndOpen S.completion side ∩ actualAttachedTime d ⁻¹' Ioo (1 : ℝ) 4

theorem actualBaselineTailOpen_isOpen (side : Bool) :
    IsOpen (actualBaselineTailOpen S side) :=
  (actualEndOpen S.completion side).isOpen.inter
    (isOpen_Ioo.preimage (actualAttachedTime_continuous d))

theorem actualBaselineSlab_subset_tailOpen (side : Bool) :
    nativeAmbientEndTimeSlab S.completion side 2 3 ⊆ actualBaselineTailOpen S side := by
  intro p hp
  refine ⟨hp.1,?_,?_⟩ <;> linarith [hp.2.1,hp.2.2]

def actualNormalBaselineDomain (side : Bool) (s : Completion.Surface d) : Set (Model 4) :=
  ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∩
    (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart) ⁻¹'
      actualBaselineTailOpen S side

private theorem actualNormalBaselineDomain_isOpen (side : Bool) (s : Completion.Surface d) :
    IsOpen (actualNormalBaselineDomain S side s) := by
  have hb : ContinuousOn (ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    (S.atlas.charts s).chart.chart.continuousOn.comp
      (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn (fun _ hz => hz)
  exact hb.isOpen_inter_preimage
    (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
    (actualBaselineTailOpen_isOpen S side)

def actualOrdinaryBaselineDomain (side : Bool) (q : ASDGeometry.Complement S.completion) :
    Set (Model 4) :=
  chartDomain AdjointModel (V := Fiber S.bundle) q ∩
    (fun z => ((extChartAt (𝓡 4) q).symm z).val) ⁻¹' actualBaselineTailOpen S side

private theorem actualOrdinaryBaselineDomain_isOpen
    (side : Bool) (q : ASDGeometry.Complement S.completion) :
    IsOpen (actualOrdinaryBaselineDomain S side q) := by
  have hb : ContinuousOn ((extChartAt (𝓡 4) q).symm)
      (chartDomain AdjointModel (V := Fiber S.bundle) q) :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) q).mono (fun _ hz => hz.1)
  exact hb.isOpen_inter_preimage
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) q)
    ((actualBaselineTailOpen_isOpen S side).preimage continuous_subtype_val)

variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

structure ActualNormalBaselinePatch (side : Bool) (k : ℕ) where
  surface : Completion.Surface d
  center : Model 4
  center_source : center ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts surface).chart
  center_axis : ASDGeometry.normalProjection center = 0
  cutoffs : ActualFixedCutoffNest (actualNormalBaselineDomain S side surface) center
  inner_saturated : ASDGeometry.normalUniformizingCoordinates nu ⁻¹'
    (ASDGeometry.normalUniformizingCoordinates nu '' cutoffs.inner) ⊆ cutoffs.inner
  readout : LocalWeakSystemSpace
      (actualReferenceNormalLocalSystem S hS hphi surface center (interior cutoffs.valueCompact)
        isOpen_interior (cutoffs.valueDomain_subset.trans inter_subset_left)) k →L[ℝ]
      (Fin 4 → Fin coefficientDimension → H^{(k : ℝ)+1}(Model 4,ℂ))
  readout_same : ∀ x j out, (readout x j out).toDistr =
    (localWeakSystemCutoffRowMap
      (actualReferenceNormalLocalSystem S hS hphi surface center (interior cutoffs.valueCompact)
        isOpen_interior (cutoffs.valueDomain_subset.trans inter_subset_left))
      k j out cutoffs.psi.fn cutoffs.psi.smooth cutoffs.psi.compact x : 𝓢'(Model 4,ℂ))
  readout_bound : ∀ x, ‖readout x‖ ≤ ‖readout‖ *
    (‖x.val.1‖ + ‖localWeakForcingL2Rows k x.val‖ + ‖localWeakForcingSobolevRows k x.val‖)
  ambient : Set (Completion.Ambient d)
  ambient_open : IsOpen ambient
  center_ambient : ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts surface).chart center ∈ ambient
  ambient_subset : ambient ⊆ ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts surface).chart ''
    interior cutoffs.inner

structure ActualOrdinaryBaselinePatch (side : Bool) (k : ℕ) where
  point : ASDGeometry.Complement S.completion
  cutoffs : ActualFixedCutoffNest (actualOrdinaryBaselineDomain S side point)
    (extChartAt (𝓡 4) point point)
  readout : LocalWeakSystemSpace
      (actualReferenceOrdinaryLocalSystem S hphi point (extChartAt (𝓡 4) point point)
        (interior cutoffs.valueCompact) isOpen_interior
        (cutoffs.valueDomain_subset.trans inter_subset_left)) k →L[ℝ]
      (Fin 4 → Fin coefficientDimension → H^{(k : ℝ)+1}(Model 4,ℂ))
  readout_same : ∀ x j out, (readout x j out).toDistr =
    (localWeakSystemCutoffRowMap
      (actualReferenceOrdinaryLocalSystem S hphi point (extChartAt (𝓡 4) point point)
        (interior cutoffs.valueCompact) isOpen_interior
        (cutoffs.valueDomain_subset.trans inter_subset_left))
      k j out cutoffs.psi.fn cutoffs.psi.smooth cutoffs.psi.compact x : 𝓢'(Model 4,ℂ))
  readout_bound : ∀ x, ‖readout x‖ ≤ ‖readout‖ *
    (‖x.val.1‖ + ‖localWeakForcingL2Rows k x.val‖ + ‖localWeakForcingSobolevRows k x.val‖)
  ambient : Set (Completion.Ambient d)
  ambient_open : IsOpen ambient
  center_ambient : point.val ∈ ambient
  ambient_subset : ambient ⊆ (fun z => ((extChartAt (𝓡 4) point).symm z).val) ''
    interior cutoffs.inner

/-- Actual normal producer. The local analytic readout comes from the
existing actual weak-system theorem, rather than an unspecified local P. -/
theorem exists_actualNormalBaselinePatch_at_surface
    (side : Bool) (k : ℕ) (s : Completion.Surface d)
    (hpA : Completion.surfaceMap d s ∈ actualBaselineTailOpen S side) :
    ∃ a : ActualNormalBaselinePatch S hS hphi side k,
      a.surface = s ∧ Completion.surfaceMap d s ∈ a.ambient := by
  let C := (S.atlas.charts s).chart
  let z0 := C.chart.symm (Completion.surfaceMap d s)
  have hp : Completion.surfaceMap d s ∈ C.chart.target := S.atlas.covers_surface s
  have hzC : z0 ∈ C.chart.source := C.chart.map_target hp
  have haxis : ASDGeometry.normalProjection z0 = 0 := by
    apply (normalProjection_eq_zero_iff z0).mpr
    exact (C.surface_iff z0 hzC).mp (by
      rw [C.chart.right_inv hp]
      exact mem_range_self s)
  have hzSource : z0 ∈ ASDGeometry.uniformizingSource S.completion nu C :=
    actualSurfaceCoordinates_mem_uniformizingSource S.completion nu C s hp
  have hbase : ASDGeometry.uniformizingMap S.completion nu C z0 = Completion.surfaceMap d s := by
    change C.chart (ASDGeometry.normalUniformizingCoordinates nu z0) = _
    rw [normalUniformizingCoordinates_eq_self_of_axis nu z0 haxis]
    exact C.chart.right_inv hp
  let O := actualNormalBaselineDomain S side s
  have hO : IsOpen O := actualNormalBaselineDomain_isOpen S side s
  have hzO : z0 ∈ O := by
    refine ⟨hzSource,?_⟩
    change ASDGeometry.uniformizingMap S.completion nu C z0 ∈ actualBaselineTailOpen S side
    rwa [hbase]
  obtain ⟨Q,hQ,hzQ,hQO⟩ := exists_compact_subset hO hzO
  obtain ⟨P,hP,hzP,hPQ⟩ := exists_compact_subset isOpen_interior hzQ
  obtain ⟨chi,hchi,hchiC,hchiQ,hchiP,_⟩ :=
    nativeCompactCutoff_exists P (interior Q) hP isOpen_interior hPQ
  have hUSource : interior P ⊆ ASDGeometry.uniformizingSource S.completion nu C :=
    interior_subset.trans (hPQ.trans (interior_subset.trans (hQO.trans inter_subset_left)))
  obtain ⟨W,hW,hzW,hWP,hbound⟩ := actualReferenceNormalLocalWeak_bounded_map
    S hS hphi s z0 k (interior P) isOpen_interior hUSource hzP
  obtain ⟨E,hE,hzE,hEW,hEsat⟩ := exists_actualAxisSaturatedCompact nu z0 haxis W hW hzW
  obtain ⟨psi,hpsi,hpsiC,hpsiW,hpsiE,hpsiNear⟩ :=
    compactCutoff_one_neighborhood E W hE hW hEW
  obtain ⟨R,hR,hRn⟩ := hbound psi hpsi hpsiC hpsiW
  let a : ActualFixedCutoffNest O z0 := {
    outer := Q, outer_compact := hQ, outer_subset := hQO
    valueCompact := P, value_compact := hP, value_subset_outer := hPQ, center_value := hzP
    chi := ⟨chi,hchi,hchiC,hchiQ⟩, chi_one := hchiP
    gainDomain := W, gain_open := hW, center_gain := hzW, gain_subset := hWP
    inner := E, inner_compact := hE, center_inner := hzE, inner_subset_gain := hEW
    psi := ⟨psi,hpsi,hpsiC,hpsiW⟩, psi_one := hpsiE, psi_one_nhds := hpsiNear }
  have hn : ASDGeometry.uniformizingMap S.completion nu C '' interior E ∈
      𝓝 (Completion.surfaceMap d s) := by
    rw [← hbase]
    exact actualUniformizingMap_axis_image_mem_nhds S.completion nu hS.metric.1 C
      z0 hzSource haxis (isOpen_interior.mem_nhds hzE)
  obtain ⟨V,hVsub,hV,hpV⟩ := mem_nhds_iff.mp hn
  refine ⟨{
    surface := s, center := z0, center_source := hzSource, center_axis := haxis
    cutoffs := a, inner_saturated := hEsat
    readout := R, readout_same := hR, readout_bound := hRn
    ambient := V, ambient_open := hV, center_ambient := ?_, ambient_subset := hVsub },rfl,hpV⟩
  rwa [hbase]

/-- Actual ordinary producer, using the original common tensor chart.
It supplies the compact complement part remaining beside the axis collar. -/
theorem exists_actualOrdinaryBaselinePatch_at_point
    (side : Bool) (k : ℕ) (q : ASDGeometry.Complement S.completion)
    (hqA : q.val ∈ actualBaselineTailOpen S side) :
    ∃ a : ActualOrdinaryBaselinePatch S hphi side k,
      a.point = q ∧ q.val ∈ a.ambient := by
  let z0 := extChartAt (𝓡 4) q q
  let O := actualOrdinaryBaselineDomain S side q
  have hO : IsOpen O := actualOrdinaryBaselineDomain_isOpen S side q
  have hzChart : z0 ∈ chartDomain AdjointModel (V := Fiber S.bundle) q :=
    nativeTensorChartBase_chart_mem AdjointModel q q
      (nativeTensorChartBase_self (n := 4) AdjointModel (V := Fiber S.bundle) q)
  have hzO : z0 ∈ O := by
    refine ⟨hzChart,?_⟩
    change ((extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q q)).val ∈
      actualBaselineTailOpen S side
    rwa [(extChartAt (𝓡 4) q).left_inv (mem_extChartAt_source q)]
  obtain ⟨Q,hQ,hzQ,hQO⟩ := exists_compact_subset hO hzO
  obtain ⟨P,hP,hzP,hPQ⟩ := exists_compact_subset isOpen_interior hzQ
  obtain ⟨chi,hchi,hchiC,hchiQ,hchiP,_⟩ :=
    nativeCompactCutoff_exists P (interior Q) hP isOpen_interior hPQ
  have hUChart : interior P ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q :=
    interior_subset.trans (hPQ.trans (interior_subset.trans (hQO.trans inter_subset_left)))
  obtain ⟨W,hW,hzW,hWP,hbound⟩ := actualReferenceOrdinaryLocalWeak_bounded_map
    S hphi q z0 k (interior P) isOpen_interior hUChart hzP
  obtain ⟨E,hE,hzE,hEW⟩ := exists_compact_subset hW hzW
  obtain ⟨psi,hpsi,hpsiC,hpsiW,hpsiE,hpsiNear⟩ :=
    compactCutoff_one_neighborhood E W hE hW hEW
  obtain ⟨R,hR,hRn⟩ := hbound psi hpsi hpsiC hpsiW
  let a : ActualFixedCutoffNest O z0 := {
    outer := Q, outer_compact := hQ, outer_subset := hQO
    valueCompact := P, value_compact := hP, value_subset_outer := hPQ, center_value := hzP
    chi := ⟨chi,hchi,hchiC,hchiQ⟩, chi_one := hchiP
    gainDomain := W, gain_open := hW, center_gain := hzW, gain_subset := hWP
    inner := E, inner_compact := hE, center_inner := hzE, inner_subset_gain := hEW
    psi := ⟨psi,hpsi,hpsiC,hpsiW⟩, psi_one := hpsiE, psi_one_nhds := hpsiNear }
  let V0 := (extChartAt (𝓡 4) q).source ∩ (extChartAt (𝓡 4) q) ⁻¹' interior E
  have hV0 : IsOpen V0 := (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_source q) isOpen_interior
  have hqV0 : q ∈ V0 := ⟨mem_extChartAt_source q,hzE⟩
  let V := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) '' V0
  have hV : IsOpen V := S.completion.complementOpen.isOpen.isOpenMap_subtype_val V0 hV0
  have hVsub : V ⊆ (fun z => ((extChartAt (𝓡 4) q).symm z).val) '' interior E := by
    rintro p ⟨r,hr,rfl⟩
    exact ⟨extChartAt (𝓡 4) q r,hr.2,
      congrArg Subtype.val ((extChartAt (𝓡 4) q).left_inv hr.1)⟩
  exact ⟨{
    point := q, cutoffs := a, readout := R, readout_same := hR, readout_bound := hRn
    ambient := V, ambient_open := hV, center_ambient := ⟨q,hqV0,rfl⟩,
    ambient_subset := hVsub },rfl,⟨q,hqV0,rfl⟩⟩

abbrev ActualBaselineFixedPatch (side : Bool) (k : ℕ) :=
  ActualNormalBaselinePatch S hS hphi side k ⊕ ActualOrdinaryBaselinePatch S hphi side k

namespace ActualBaselineFixedPatch
variable {S hS hphi} {side : Bool} {k : ℕ}

def ambient (a : ActualBaselineFixedPatch S hS hphi side k) : Set (Completion.Ambient d) :=
  a.elim (fun p => p.ambient) (fun p => p.ambient)

def constant (a : ActualBaselineFixedPatch S hS hphi side k) : ℝ :=
  a.elim (fun p => ‖p.readout‖) (fun p => ‖p.readout‖)

theorem ambient_open (a : ActualBaselineFixedPatch S hS hphi side k) : IsOpen a.ambient := by
  cases a with
  | inl p => exact p.ambient_open
  | inr p => exact p.ambient_open

theorem constant_nonneg (a : ActualBaselineFixedPatch S hS hphi side k) : 0 ≤ a.constant := by
  cases a with
  | inl p => exact norm_nonneg p.readout
  | inr p => exact norm_nonneg p.readout

theorem ambient_subset_tailOpen (a : ActualBaselineFixedPatch S hS hphi side k) :
    a.ambient ⊆ actualBaselineTailOpen S side := by
  cases a with
  | inl p =>
    intro y hy
    obtain ⟨z,hz,rfl⟩ := p.ambient_subset hy
    exact (p.cutoffs.inner_subset hz).2
  | inr p =>
    intro y hy
    obtain ⟨z,hz,rfl⟩ := p.ambient_subset hy
    exact (p.cutoffs.inner_subset hz).2
end ActualBaselineFixedPatch

/-- The actual axis/ordinary local choice is made before compactness,
without a caller-supplied local PDE or local-cover hypothesis. -/
theorem exists_actualBaselineFixedPatch_at_point
    (side : Bool) (k : ℕ) (p : Completion.Ambient d)
    (hp : p ∈ actualBaselineTailOpen S side) :
    ∃ a : ActualBaselineFixedPatch S hS hphi side k, p ∈ a.ambient := by
  classical
  by_cases hs : p ∈ range (Completion.surfaceMap d)
  · obtain ⟨s,rfl⟩ := hs
    obtain ⟨a,_,ha⟩ := exists_actualNormalBaselinePatch_at_surface S hS hphi side k s hp
    exact ⟨Sum.inl a,ha⟩
  · let q : ASDGeometry.Complement S.completion := ⟨p,hs⟩
    obtain ⟨a,_,ha⟩ := exists_actualOrdinaryBaselinePatch_at_point S hphi side k q hp
    exact ⟨Sum.inr a,ha⟩

/-- A finite actual collar/body cover of the SAME compact [2,3] slab.
Its data and finite bound are chosen before all translated PDE arguments.
The number of patches may depend on this Raw and finite order; it is not
the original universal N and is never used as an order-dependent tail. -/
theorem actualBaselineSlab_finite_fixed_patches (side : Bool) (k : ℕ) :
    ∃ t : Finset (nativeAmbientEndTimeSlab S.completion side 2 3),
      ∃ a : t → ActualBaselineFixedPatch S hS hphi side k,
        ∃ C : ℝ, 0 ≤ C ∧ (∀ i, (a i).constant ≤ C) ∧
          (∀ p ∈ nativeAmbientEndTimeSlab S.completion side 2 3,
            ∃ i : t, p ∈ (a i).ambient) ∧
          ∀ (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c),
            nativePhysicalEndTranslation S.completion side anchor c hc ''
                nativePhysicalEndTimeSlab S.completion side 2 3 ⊆
              ⋃ i : t, nativePhysicalEndTranslation S.completion side anchor c hc ''
                ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹'
                  (a i).ambient) := by
  classical
  let A := nativeAmbientEndTimeSlab S.completion side 2 3
  have hA : IsCompact A := nativeAmbientEndTimeSlab_isCompact S.completion side 2 3 (by norm_num)
  have hlocal (p : A) : ∃ a : ActualBaselineFixedPatch S hS hphi side k, p.val ∈ a.ambient :=
    exists_actualBaselineFixedPatch_at_point S hS hphi side k p.val
      (actualBaselineSlab_subset_tailOpen S side p.property)
  choose a ha using hlocal
  obtain ⟨t,ht⟩ := hA.elim_finite_subcover (fun p : A => (a p).ambient)
    (fun p => (a p).ambient_open) (by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,ha ⟨p,hp⟩⟩)
  let b : t → ActualBaselineFixedPatch S hS hphi side k := fun i => a i.val
  let C : ℝ := ∑ i : t, (b i).constant
  have hcover : ∀ p ∈ nativeAmbientEndTimeSlab S.completion side 2 3,
      ∃ i : t, p ∈ (b i).ambient := by
    intro p hp
    obtain ⟨i,hit,hpi⟩ := Set.mem_iUnion₂.mp (ht hp)
    exact ⟨⟨i,hit⟩,hpi⟩
  refine ⟨t,b,C,Finset.sum_nonneg (fun i _ => (b i).constant_nonneg),?_,hcover,?_⟩
  · intro i
    exact Finset.single_le_sum (fun j _ => (b j).constant_nonneg) (Finset.mem_univ i)
  · intro anchor c hc q hq
    obtain ⟨r,hr,rfl⟩ := hq
    obtain ⟨i,hi⟩ := hcover r.val hr
    exact Set.mem_iUnion.mpr ⟨i,⟨r,hi,rfl⟩⟩

/-- The strict open strip is enclosed by the old closed [1,4] slab only
when bounding physical support energy after the actual translation. -/
theorem actualBaselineTailOpen_translation_subset_expanded
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (n : ℕ) (hn : 2 ≤ n) :
    nativePhysicalEndTranslation S.completion side anchor ((n : ℝ)-2)
        (nativeTailTranslationAmount_nonneg n hn) ''
      ((Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹'
        actualBaselineTailOpen S side) ⊆ actualExpandedTimeSlab S.completion n := by
  have hsub : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹'
      actualBaselineTailOpen S side ⊆ nativePhysicalEndTimeSlab S.completion side 1 4 := by
    intro q hq
    exact ⟨hq.1,hq.2.1.le,hq.2.2.le⟩
  exact (image_mono hsub).trans
    (nativePhysicalEndTranslation_baseline_expanded_image_subset S.completion side anchor n hn)

#print axioms exists_actualAxisSaturatedCompact
#print axioms actualBaselineTailOpen_isOpen
#print axioms actualBaselineSlab_subset_tailOpen
#print axioms exists_actualNormalBaselinePatch_at_surface
#print axioms exists_actualOrdinaryBaselinePatch_at_point
#print axioms exists_actualBaselineFixedPatch_at_point
#print axioms actualBaselineSlab_finite_fixed_patches
#print axioms actualBaselineTailOpen_translation_subset_expanded
end KnotHolonomy.ContractRevision20261030.ActualBaselineFixedLocalPatches
end
