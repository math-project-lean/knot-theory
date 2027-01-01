import KnotHolonomy.ContractRevision20261125.P003.P033I10NativeDeckCoverSheets
import KnotHolonomy.FullContracts20261013.ASDSetup
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! An actual local branch in the literal original metric chart. The finite
original off-axis deck group is separated by ordinary open neighborhoods. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverLocalBranchActual
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open P033I10NativeDeckCoverSheets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

theorem originalMetricNormalCover_exists_localBranch
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (x : Model 4)
    (hxChart : ASDGeometry.normalUniformizingCoordinates nu x ∈ (S.metricData.normalCharts p).chart.source)
    (hx : ASDGeometry.normalProjection x ≠ 0) :
    ∃ l : OpenPartialHomeomorph (Model 4) (Model 4),
      x ∈ l.source ∧ Set.EqOn l (ASDGeometry.normalUniformizingCoordinates nu) l.source ∧
      (∀ z ∈ l.source, ASDGeometry.normalProjection z ≠ 0) ∧
      l.target ⊆ (S.metricData.normalCharts p).chart.source := by
  let U := ASDGeometry.normalUniformizingCoordinates nu
  let C := (S.metricData.normalCharts p).chart.source
  let D := originalNativeDeckLinear nu
  have hnu : 0 < nu := hS.metric.1
  letI : NeZero nu := ⟨Nat.ne_of_gt hnu⟩
  let G := {g : ZMod nu // g ≠ 0}
  let V (g : G) : Set (Model 4) :=
    {z | dist z x < dist z (D g.1 x)} ∩
      (D g.1) ⁻¹' {z | dist z (D g.1 x) < dist z x}
  have hV (g : G) : IsOpen (V g) := by
    exact (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).inter
      ((isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).preimage
        (D g.1).continuous)
  have hxne (g : G) : x ≠ D g.1 x := by
    intro h
    apply g.2
    apply originalNativeDeckLinear_apply_injective_of_offAxis nu hnu x hx
    exact h.symm.trans (originalNativeDeckLinear_zero nu x).symm
  have hxV (g : G) : x ∈ V g := by
    constructor
    · change dist x x < dist x (D g.1 x)
      rw [dist_self]
      exact dist_pos.mpr (hxne g)
    · change dist (D g.1 x) (D g.1 x) < dist (D g.1 x) x
      rw [dist_self]
      exact dist_pos.mpr (hxne g).symm
  let W : Set (Model 4) :=
    ({z | ASDGeometry.normalProjection z ≠ 0} ∩ U ⁻¹' C) ∩ ⋂ g : G, V g
  have hW : IsOpen W := by
    have ha : IsOpen ({z : Model 4 | ASDGeometry.normalProjection z ≠ 0} : Set (Model 4)) :=
      (isOpen_ne : IsOpen {w : Model 2 | w ≠ 0}).preimage ASDGeometry.normalProjection.continuous
    have hc : IsOpen C := (S.metricData.normalCharts p).chart.open_source
    have hC := hc.preimage (ASDGeometry.normalUniformizingCoordinates_continuous nu)
    exact (ha.inter hC).inter (isOpen_iInter_of_finite hV)
  have hxW : x ∈ W := ⟨⟨hx,hxChart⟩, Set.mem_iInter.mpr hxV⟩
  have hInj : Set.InjOn U W := by
    intro z hz w hw he
    obtain ⟨g,hg⟩ := (originalUniformizingCoordinates_fibres hnu z w).mp he
    by_cases h0 : g = 0
    · rwa [h0, originalNativeDeckLinear_zero] at hg
    · let j : G := ⟨g,h0⟩
      have hzj : z ∈ V j := Set.mem_iInter.mp hz.2 j
      have hwj : w ∈ V j := Set.mem_iInter.mp hw.2 j
      have h1 : dist w x < dist w (D g x) := hwj.1
      have h2 : dist (D g z) (D g x) < dist (D g z) x := hzj.2
      rw [show D g z = w from hg] at h2
      exact (lt_asymm h1 h2).elim
  have hOpen : IsOpenMap (W.domRestrict U) :=
    (originalUniformizingCoordinates_open hnu).comp hW.isOpenEmbedding_subtypeVal.isOpenMap
  let l : OpenPartialHomeomorph (Model 4) (Model 4) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hInj.toPartialEquiv U W)
      (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn hOpen hW
  refine ⟨l,hxW,fun _ _ => rfl,?_,?_⟩
  · intro z hz
    exact hz.1.1
  · rintro _ ⟨z,hz,rfl⟩
    exact hz.1.2

end KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverLocalBranchActual
