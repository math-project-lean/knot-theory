import CT04ActualOriginalXNamedTop
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 265000
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ExactActualXChartPropagation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph





open KnotHolonomy.ContractRevision20261027.NativeActualAmbientRelativeFourClass
open KnotHolonomy.ContractRevision20261027.NativeActualRelativeFourChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientInteriorCharts
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCubeBall
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientClassNormalization
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientChartRegularComparison
open CT04PhysicalCubeCarrierTransport CT04ActualPhysicalFrozenCube
open CT04OriginalPointExcision CT04ActualXSamePointH4Injectivity CT04ActualSamePointAbsoluteCalibration
open CT04ActualOriginalWRegularPointInjection CT04ActualOriginalWAllPointInjection
open CT04OriginalCubeNativePrimitive CT04SharedLocalAndRelativePrimal
open CT05Packet CT06NativeCapHomology CT06OriginalCapNaturality CT06OriginalFrontCap24
open KnotHolonomy.Unknotting.KnotType


open Metric CT04ActualOriginalXNamedTop CT04OriginalAmbientAbsoluteLift
open CT04ActualPhysicalSamePrimal

/-- All point restrictions of a *fixed* compact coordinate ball class
are the same after translation to the native origin. The homotopy is
performed in the complementary puncture on the actual fixed ball. -/
theorem actual_translation_normalized_ball_restrictions
    (c : E4) (r : ℝ) {p q : E4}
    (hp : p ∈ closedBall c r) (hq : q ∈ closedBall c r)
    (u : integralRelativeHomology 4 (closedBall c r)ᶜ) :
    actualAmbientFourLocalNormalization p
      (nativeSupportRestrict 4 (singleton_subset_iff.mpr hp) u) =
    actualAmbientFourLocalNormalization q
      (nativeSupportRestrict 4 (singleton_subset_iff.mpr hq) u) := by
  let K := closedBall c r
  let R : Set E4 := ({(0:E4)}:Set E4)ᶜ
  let f : C(E4,E4) := (Homeomorph.subRight p : E4 ≃ₜ E4)
  let g : C(E4,E4) := (Homeomorph.subRight q : E4 ≃ₜ E4)
  have forbid (a : E4) (ha : a ∈ K) :
      MapsTo (Homeomorph.subRight a : E4 ≃ₜ E4) Kᶜ R := by
    intro z hz hzero
    apply hz
    have e : z - a = 0 := hzero
    exact (sub_eq_zero.mp e).symm ▸ ha
  let hf : MapsTo f Kᶜ R := forbid p hp
  let hg : MapsTo g Kᶜ R := forbid q hq
  let H0 : C(unitInterval × ↥(Kᶜ),E4) :=
    ⟨fun w => w.2.val - ((1-w.1.val) • p + w.1.val • q),by fun_prop⟩
  have h0 (w : unitInterval × ↥(Kᶜ)) : H0 w ∈ R := by
    intro hzero
    have e : w.2.val - ((1-w.1.val) • p + w.1.val • q) = 0 := hzero
    have hmem : (1-w.1.val) • p + w.1.val • q ∈ K :=
      (convex_closedBall c r) hp hq (sub_nonneg.mpr w.1.property.2) w.1.property.1
        (sub_add_cancel 1 w.1.val)
    exact w.2.property ((sub_eq_zero.mp e).symm ▸ hmem)
  let H : C(unitInterval × ↥(Kᶜ),↥R) :=
    ⟨fun w => ⟨H0 w,h0 w⟩,H0.continuous.subtype_mk h0⟩
  have ho : (singularPairRestriction f hf).Homotopic (singularPairRestriction g hg) := by
    refine ⟨⟨H,?_,?_⟩⟩
    · intro z
      apply Subtype.ext
      change z.val - ((1-(0:ℝ)) • p + (0:ℝ) • q) = z.val - p
      simp
    · intro z
      apply Subtype.ext
      change z.val - ((1-(1:ℝ)) • p + (1:ℝ) • q) = z.val - q
      simp
  let : Subsingleton (integralSingularHomology 4 E4) :=
    integralSingularHomology_subsingleton_of_contractible 4 (by decide) E4
  have e := integralRelativeHomologyMap_eq_of_restriction_homotopic 3 f g Kᶜ R hf hg ho
  have read (a : E4) (ha : a ∈ K) :
      integralRelativeHomologyMap 4 ((Homeomorph.subRight a : E4 ≃ₜ E4) : C(E4,E4))
        (forbid a ha) u = actualAmbientFourLocalNormalization a
          (nativeSupportRestrict 4 (singleton_subset_iff.mpr ha) u) := by
    let hA : MapsTo (ContinuousMap.id E4) Kᶜ ({a}:Set E4)ᶜ := by
      intro z hz he
      have ea : z = a := Set.mem_singleton_iff.mp he
      exact hz (ea.symm ▸ ha)
    let A : C(E4,E4) := (Homeomorph.subRight a : E4 ≃ₜ E4)
    have hA0 : MapsTo A ({a}:Set E4)ᶜ R := by
      intro z hz he
      have eq : z - a = 0 := he
      exact hz (Set.mem_singleton_iff.mpr (sub_eq_zero.mp eq))
    exact DFunLike.congr_fun (integralRelativeHomologyMap_comp 4 (ContinuousMap.id E4)
      A hA hA0) u
  exact (read p hp).symm.trans ((DFunLike.congr_fun e u).trans (read q hq))

section Chart
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

/-- The native degree-four absolute class, read at a true point of this
specific actual chart and recentered at the native Euclidean origin. -/
def actualChartFourRead (e : OpenPartialHomeomorph Y E4) (p : Y) (hp : p ∈ e.source)
    (u : integralSingularHomology 4 Y) : integralLocalHomology 4 (0:E4) :=
  actualAmbientFourLocalNormalization (e p)
    ((integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp).toLinearEquiv
      (integralAbsoluteToRelative 4 ({p}:Set Y)ᶜ u))

/-- Local constancy in one literal chart, without any assumption about
cap orientations, global predicates, or the choice of the absolute class. -/
theorem actual_original_chart_four_read_constant
    (e : OpenPartialHomeomorph Y E4) (c : E4) (r : ℝ)
    (h : closedBall c r ⊆ e.target) {p q : Y}
    (hp : p ∈ e.symm '' closedBall c r) (hq : q ∈ e.symm '' closedBall c r)
    (u : integralSingularHomology 4 Y) :
    let ep : p ∈ e.source := by
      obtain ⟨y,hy,rfl⟩ := hp
      exact e.map_target (h hy)
    let eq : q ∈ e.source := by
      obtain ⟨y,hy,rfl⟩ := hq
      exact e.map_target (h hy)
    actualChartFourRead e p ep u = actualChartFourRead e q eq u := by
  let K := closedBall c r
  let B := e.symm '' K
  let uB := integralAbsoluteToRelative 4 Bᶜ u
  let v := (integralRelativeHomologyOpenPartialHomeomorphIso 4 e K
    (isCompact_closedBall c r) h).toLinearEquiv uB
  have k (w : Y) (hw : w ∈ B) : e w ∈ K := by
    obtain ⟨y,hy,rfl⟩ := hw
    rw [e.right_inv (h hy)]
    exact hy
  have read (w : Y) (hw : w ∈ B) (ws : w ∈ e.source) :
      actualChartFourRead e w ws u = actualAmbientFourLocalNormalization (e w)
        (nativeSupportRestrict 4 (singleton_subset_iff.mpr (k w hw)) v) := by
    let hw' : MapsTo (ContinuousMap.id Y) Bᶜ ({w}:Set Y)ᶜ :=
      fun _ hb hw0 => hb ((singleton_subset_iff.mpr hw) hw0)
    have eq := integralAbsoluteToRelative_natural 4 (ContinuousMap.id Y) hw'
    rw [integralSingularHomologyMap_id,LinearMap.comp_id] at eq
    have Rw : integralAbsoluteToRelative 4 ({w}:Set Y)ᶜ u =
        nativeSupportRestrict 4 (singleton_subset_iff.mpr hw) uB :=
      DFunLike.congr_fun eq u
    unfold actualChartFourRead
    rw [Rw]
    apply congrArg (actualAmbientFourLocalNormalization (e w))
    exact DFunLike.congr_fun
      (integralRelativeHomologyOpenPartialHomeomorphIso_local_restriction 4 e K
        (isCompact_closedBall c r) h w hw) uB
  dsimp only
  exact (read p hp _).trans ((actual_translation_normalized_ball_restrictions c r
    (k p hp) (k q hq) v).trans (read q hq _).symm)
end Chart

/-- Instantiate chart propagation on the concrete actual closed original X,
for the independent native W-to-X lift and the unchanged raw K. This does
not take, or choose, a different orientation class to make signs agree. -/
theorem actual_CT04_original_X_independent_lift_chart_motion
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
    (K : CT01Data x d G) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    ∀ (e : OpenPartialHomeomorph (ActualTwoCapAttachment x d G) E4)
      (c : E4) (r : ℝ) (h : closedBall c r ⊆ e.target) (p q : ActualTwoCapAttachment x d G)
      (hp : p ∈ e.symm '' closedBall c r) (hq : q ∈ e.symm '' closedBall c r),
      let ep : p ∈ e.source := by
        obtain ⟨y,hy,rfl⟩ := hp
        exact e.map_target (h hy)
      let eq : q ∈ e.source := by
        obtain ⟨y,hy,rfl⟩ := hq
        exact e.map_target (h hy)
      actualChartFourRead e p ep (actual_CT04_original_ambient_absolute_lift x d G K) =
        actualChartFourRead e q eq (actual_CT04_original_ambient_absolute_lift x d G K) := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  dsimp only
  intro e c r h p q hp hq
  exact actual_original_chart_four_read_constant e c r h hp hq _

#print axioms actual_translation_normalized_ball_restrictions
#print axioms actual_original_chart_four_read_constant
#print axioms actual_CT04_original_X_independent_lift_chart_motion
section PointMarks
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

/-- Exact native orientation coordinate of an independently supplied
point-local integral class, before reading any absolute cycle. -/
def actualMarkedChartFourCoordinate
    (e : OpenPartialHomeomorph Y E4) (p : Y) (hp : p ∈ e.source)
    (m : integralLocalHomology 4 p) : integralLocalHomology 4 (0:E4) :=
  actualAmbientFourLocalNormalization (e p)
    ((integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp).toLinearEquiv m)

theorem actualMarkedChartFourCoordinate_injective
    (e : OpenPartialHomeomorph Y E4) (p : Y) (hp : p ∈ e.source) :
    Injective (actualMarkedChartFourCoordinate e p hp) :=
  (actualAmbientFourLocalNormalization_injective (e p)).comp
    (integralLocalHomologyOpenPartialHomeomorphIso 4 e p hp).toLinearEquiv.injective

/-- This packet concerns the mark family alone, not the absolute class.
For an oriented GP02 patch it is the exact locally constant sign times
the fixed native cube generator in the native recentered coordinates. -/
structure ActualIntegralMarkedChartNeighborhood
    (m : (p : Y) → integralLocalHomology 4 p) (p : Y) where
  chart : OpenPartialHomeomorph Y E4
  center : E4
  radius : ℝ
  ballInChart : closedBall center radius ⊆ chart.target
  small : Set Y
  small_open : IsOpen small
  p_small : p ∈ small
  small_in_ball : small ⊆ chart.symm '' closedBall center radius
  small_in_chart : small ⊆ chart.source
  actual_mark_readback (q : Y) (hq : q ∈ small) :
    actualMarkedChartFourCoordinate chart p (small_in_chart p_small) (m p) =
      actualMarkedChartFourCoordinate chart q (small_in_chart hq) (m q)

theorem actual_marked_chart_perturb_preserves_agreement
    (m : (p : Y) → integralLocalHomology 4 p) (u : integralSingularHomology 4 Y)
    {p : Y} (N : ActualIntegralMarkedChartNeighborhood m p) {q : Y} (hq : q ∈ N.small) :
    (integralAbsoluteToRelative 4 ({p}:Set Y)ᶜ u = m p) ↔
      (integralAbsoluteToRelative 4 ({q}:Set Y)ᶜ u = m q) := by
  let a := actualMarkedChartFourCoordinate N.chart p (N.small_in_chart N.p_small)
  let b := actualMarkedChartFourCoordinate N.chart q (N.small_in_chart hq)
  have emp : a (m p) = b (m q) := N.actual_mark_readback q hq
  have eu : a (integralAbsoluteToRelative 4 ({p}:Set Y)ᶜ u) =
      b (integralAbsoluteToRelative 4 ({q}:Set Y)ᶜ u) :=
    actual_original_chart_four_read_constant N.chart N.center N.radius N.ballInChart
      (N.small_in_ball N.p_small) (N.small_in_ball hq) u
  constructor
  · intro ep
    exact actualMarkedChartFourCoordinate_injective N.chart q (N.small_in_chart hq)
      (eu.symm.trans ((congrArg a ep).trans emp))
  · intro eq
    exact actualMarkedChartFourCoordinate_injective N.chart p (N.small_in_chart N.p_small)
      (eu.trans ((congrArg b eq).trans emp.symm))

/-- The absolute class and an independent marked family cannot begin or
cease to agree inside a genuine compact coordinate ball. -/
theorem actual_marked_chart_absolute_agreement_clopen
    (m : (p : Y) → integralLocalHomology 4 p)
    (localMarks : ∀ p, Nonempty (ActualIntegralMarkedChartNeighborhood m p))
    (u : integralSingularHomology 4 Y) :
    IsClopen {p : Y | integralAbsoluteToRelative 4 ({p}:Set Y)ᶜ u = m p} := by
  let A : Set Y := {p | integralAbsoluteToRelative 4 ({p}:Set Y)ᶜ u = m p}
  have op : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨N⟩ := localMarks p
    exact Filter.mem_of_superset (N.small_open.mem_nhds N.p_small)
      (fun _ h => (actual_marked_chart_perturb_preserves_agreement m u N h).mp hp)
  have oc : IsOpen Aᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨N⟩ := localMarks p
    exact Filter.mem_of_superset (N.small_open.mem_nhds N.p_small)
      (fun _ h e => hp ((actual_marked_chart_perturb_preserves_agreement m u N h).mpr e))
  exact ⟨isOpen_compl_iff.mp oc,op⟩

/-- One positive anchor in the same actual connected component suffices;
global connectedness of the retained piece is not an input. -/
theorem actual_marked_chart_propagates_from_component_anchor
    (m : (p : Y) → integralLocalHomology 4 p)
    (localMarks : ∀ p, Nonempty (ActualIntegralMarkedChartNeighborhood m p))
    (u : integralSingularHomology 4 Y) (p q : Y) (hq : q ∈ connectedComponent p)
    (anchor : integralAbsoluteToRelative 4 ({q}:Set Y)ᶜ u = m q) :
    integralAbsoluteToRelative 4 ({p}:Set Y)ᶜ u = m p := by
  let A : Set Y := {p | integralAbsoluteToRelative 4 ({p}:Set Y)ᶜ u = m p}
  have hA : IsClopen A := actual_marked_chart_absolute_agreement_clopen m localMarks u
  change p ∈ A
  by_contra hp
  have inc : connectedComponent p ⊆ A ∪ Aᶜ := by
    rw [union_compl_self]
    exact subset_univ _
  obtain ⟨w,_,hw,hn⟩ := (isPreconnected_connectedComponent (x := p)) A Aᶜ
    hA.2 hA.1.isOpen_compl inc ⟨q,hq,anchor⟩ ⟨p,mem_connectedComponent,hp⟩
  exact hn hw
end PointMarks

/-- On the literal closed actual X, comparison with an independently
realized GP02 homological mark family requires only cap-to-retained
component paths and the actual restriction of those marks on retained W.
The positive retained point is selected from its component, so it is not
a new external choice of one fixed q. Nothing here asserts that the
remaining geometric certificates are already constructed. -/
theorem actual_CT04_original_X_lift_matches_component_anchored_marks
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
    (K : CT01Data x d G) (D : EndpointIndexContracts.TopologyData d.disk)
    (hz : AmbientFundamentalCycle d.disk D.ambientCycle) :
    let := actualAmbientTopology x d G
    let := actualTwoCapAttachment_t2Space x d G
    let X := ActualTwoCapAttachment x d G
    ∀ (m : (p : X) → integralLocalHomology 4 p),
      (∀ p, Nonempty (ActualIntegralMarkedChartNeighborhood m p)) →
      (∀ p : X, ∃ (q : GlobalBlowup d.disk), (𝓡∂ 4).IsInteriorPoint q ∧
        actualCT09WInX x d G q ∈ connectedComponent p) →
      (∀ (q : GlobalBlowup d.disk) (hq : (𝓡∂ 4).IsInteriorPoint q),
        m (actualCT09WInX x d G q) = actualRetainedPositivePointMark x d G q hq) →
      ∀ p : X,
        integralAbsoluteToRelative 4 ({p}:Set X)ᶜ (actual_CT04_original_ambient_absolute_lift x d G K)
          = m p := by
  let := actualAmbientTopology x d G
  let := actualTwoCapAttachment_t2Space x d G
  dsimp only
  intro m hrs seeds agree p
  obtain ⟨q,hq,hpart⟩ := seeds p
  have ep := actual_CT04_independent_lift_positive_at_every_retained_point x d G K D hz q hq
  exact actual_marked_chart_propagates_from_component_anchor m hrs _ p _ hpart
    (ep.trans (agree q hq).symm)

#print axioms actual_marked_chart_perturb_preserves_agreement
#print axioms actual_marked_chart_absolute_agreement_clopen
#print axioms actual_marked_chart_propagates_from_component_anchor
#print axioms actual_CT04_original_X_lift_matches_component_anchored_marks
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ExactActualXChartPropagation
