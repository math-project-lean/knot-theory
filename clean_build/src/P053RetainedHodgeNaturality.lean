import P053RetainedHodgeOriented
import NativePacketAlternating
import P053OriginalNativeDeckArrow

/-! The actual full retained Hodge producer. Singular charts keep the
historical full-cover matrix, including the axis. Regular charts use the
literal original metric and the sign of the original ambient top form.
No chart-orientation agreement or new Hodge premise is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped ContDiff Topology BigOperators Matrix Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P026Hodge
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry

namespace P053.RetainedHodge
universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)

local instance naturalColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance naturalColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance naturalColourSpace : NormedSpace ℝ AdjointModel :=
  (inferInstance : InnerProductSpace ℝ AdjointModel).toNormedSpace

local instance naturalFormNorm : NormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedAddCommGroup
local instance naturalFormSeminorm : SeminormedAddCommGroup (P053CalibratedHodge.FourForm AdjointModel) :=
  naturalFormNorm.toSeminormedAddCommGroup
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel) :=
  ContinuousAlternatingMap.instNormedSpace
local instance : NormedSpace ℝ (P053CalibratedHodge.FourForm AdjointModel →L[ℝ]
    P053CalibratedHodge.FourForm AdjointModel) := ContinuousLinearMap.toNormedSpace


open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

open GG29Construction

/-- Naturality on the original physical complement, with both original
orientation signs. No determinant positivity premise is introduced. -/
theorem overlap_offAxis (F : OriginalNativeArrow S)
    (z : OriginalNativeOffAxis S F.sourceChart) (hz : z.val ∈ F.change.source)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    (hodgeTwo S hS).star F.targetChart (F.change z.val)
      ((alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).overlap F z.val T) =
      (alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).overlap F z.val
        ((hodgeTwo S hS).star F.sourceChart z.val T) := by
  let w := originalNativeArrowPoint S F z hz
  let D : NativeE 4 ≃L[ℝ] NativeE 4 := ((originalNativeAtlas S).derivative F z.val).symm
  let J := ((originalNativeAdjoint S).transition F z.val).toContinuousLinearMap
  have hm : ∀ u v,
      (((originalNativeMetric S hS).tensor F.targetChart w.val).toBilinForm) u v =
      (((originalNativeMetric S hS).tensor F.sourceChart z.val).toBilinForm) (D u) (D v) := by
    intro u v
    have hh := (originalNativeMetric S hS).arrow_covariant F z.val hz (D u) (D v)
    change (((originalNativeMetric S hS).tensor F.targetChart w.val).toBilinForm)
      (D.symm (D u)) (D.symm (D v)) =
      (((originalNativeMetric S hS).tensor F.sourceChart z.val).toBilinForm) (D u) (D v) at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  have ho : 0 < originalNativeOrientationForm S F.targetChart w P053CalibratedHodge.e4 ↔
      0 < originalNativeOrientationForm S F.sourceChart z
        (P053CalibratedHodge.e4.map D.toLinearEquiv) := by
    have he : originalNativeOrientationForm S F.sourceChart z
        (P053CalibratedHodge.e4.map D.toLinearEquiv) =
        originalNativeOrientationForm S F.targetChart w P053CalibratedHodge.e4 := by
      rw [originalNativeOrientationForm_arrow S F z hz]
      have hd := arrowDerivative_eq_fderiv (originalNativeAtlas S) F z.val hz
      change (originalNativeOrientationForm S F.targetChart w)
        (fun k => fderiv ℝ F.change z.val (D (P053CalibratedHodge.e4 k))) = _
      apply congrArg (originalNativeOrientationForm S F.targetChart w)
      funext k
      exact (congrArg (fun L : NativeE 4 →L[ℝ] NativeE 4 =>
        L (D (P053CalibratedHodge.e4 k))) hd).symm.trans
          (((originalNativeAtlas S).derivative F z.val).apply_symm_apply _)
    rw [he]
  have h := orientedHodge_pullback P053CalibratedHodge.e4 D J
    (((originalNativeMetric S hS).tensor F.targetChart w.val).toBilinForm)
    (((originalNativeMetric S hS).tensor F.sourceChart z.val).toBilinForm)
    (originalNativeOrientationForm S F.targetChart w)
    (originalNativeOrientationForm S F.sourceChart z) hm ho T
  erw [← native_oriented S hS F.targetChart w P053CalibratedHodge.e4,
    ← native_oriented S hS F.sourceChart z (P053CalibratedHodge.e4.map D.toLinearEquiv)] at h
  exact h

/-- The actual full-chart covariance, including retained singular axes. -/
theorem overlap (F : OriginalNativeArrow S) (z : NativeE 4) (hz : z ∈ F.change.source)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    (hodgeTwo S hS).star F.targetChart (F.change z)
      ((alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).overlap F z T) =
      (alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).overlap F z
        ((hodgeTwo S hS).star F.sourceChart z T) := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  have hr := P038NativePacket.alternating_two_overlap_smooth (originalNativeAtlas S)
    (OriginalNativeColour S) (originalNativeAdjoint S) F
  have htarget := ((hodgeTwo S hS).smooth F.targetChart).comp F.smooth
    (fun _ h => F.target_subset (F.change.map_source h))
  have hsource := ((hodgeTwo S hS).smooth F.sourceChart).mono F.source_subset
  exact originalNativeOpenSource_eqOn_of_offAxis S F.sourceChart F.change.open_source
    F.source_subset
    (htarget.clm_apply (hr.clm_apply contDiffOn_const)).continuousOn
    (hr.clm_apply (hsource.clm_apply contDiffOn_const)).continuousOn
    (fun y hy => overlap_offAxis S hS F ⟨y,hy.2⟩ hy.1 T) hz

theorem deck (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (z : NativeE 4) (hz : z ∈ originalNativeDomain S i)
    (T : P053CalibratedHodge.FourForm AdjointModel) :
    (hodgeTwo S hS).star i (originalNativeDeck S i g z)
      ((alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).deck i g z T) =
      (alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).deck i g z
        ((hodgeTwo S hS).star i z T) := by
  have hr (U : P053CalibratedHodge.FourForm AdjointModel) :
      (alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).overlap
          (originalNativeDeckArrow S i g) z U =
        (alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).deck i g z U := by
    change alternatingTransport 2 ((originalNativeAtlas S).derivative (originalNativeDeckArrow S i g) z)
      ((originalNativeAdjoint S).transition (originalNativeDeckArrow S i g) z) U = _
    rw [originalNativeDeckArrow_derivative S i g z hz,originalNativeDeckArrow_transition S i g z]
    rfl
  have h := overlap S hS (originalNativeDeckArrow S i g) z hz T
  change (hodgeTwo S hS).star i (originalNativeDeck S i g z)
    ((alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).overlap
      (originalNativeDeckArrow S i g) z T) =
    (alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2).overlap
      (originalNativeDeckArrow S i g) z ((hodgeTwo S hS).star i z T) at h
  rwa [hr,hr] at h

def hodgeLaws : NativeHodgeTwoLaws (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S)
    (alternatingData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (hodgeTwo S hS) where
  deck := deck S hS
  overlap := overlap S hS

#print axioms overlap_offAxis
#print axioms overlap
#print axioms deck
#print axioms hodgeLaws
end P053.RetainedHodge
