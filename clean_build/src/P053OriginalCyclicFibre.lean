import Lean.Elab.Command
import P053OriginalMeasureGeometry
import P053PartialChartFibreExhaustion
import P053IncomingDeckFibres
import P053OutgoingDeckFibres


/- Read-only signatures for the remaining ordinary regular-chart gluing.
The actual production declarations below do not assume these conclusions. -/
open Lean Elab Command in
run_cmd do
  for n in #[
    `KnotHolonomy.ContractRevision20261110.FiniteCoverLocalMeasure.normalizedCoverMeasure_restrict_eq,
    `KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootBallParameter001.incomingNormalCoordinate_position] do
    if (← getEnv).contains n then
      elabCommand (← `(command| #check $(mkIdent n)))
    else
      logInfo m!"ORIGINAL_FIBRE_REFERENCE_NOT_IN_NAMESPACE {n}"

/-! Actual cyclic fibres of the unchanged original native chart and end.
The cyclic-angle and finite-exhaustion proofs are imported qualified
objects; all geometric maps below are the original P002/P003 maps. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace P053.OriginalCyclicFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart
open CompatibleCover

theorem originalZModDeckCircle_val (n : ℕ) (hn : 0 < n) (g : ZMod n) :
    originalZModDeckCircle n g = Circle.exp (2 * Real.pi * (g.val : ℝ) / (n : ℝ)) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  calc
    originalZModDeckCircle n g = originalZModDeckCircle n ((g.val : ℤ) : ZMod n) := by
      rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    _ = ASDAdjoint.deckCircle n (g.val : ℤ) := originalZModDeckCircle_intCast n _
    _ = Circle.exp (2 * Real.pi * (g.val : ℝ) / (n : ℝ)) := by
      simp only [ASDAdjoint.deckCircle,Int.cast_natCast]

theorem originalZModDeckCircle_injective (n : ℕ) (hn : 0 < n) :
    Injective (originalZModDeckCircle n) := by
  intro g h he
  apply P053.FiniteFibreExhaustion.cyclic_angles_injective n hn
  exact (originalZModDeckCircle_val n hn g).symm.trans
    (he.trans (originalZModDeckCircle_val n hn h))

theorem normal_rotation_injective (z : E2) (hz : z ≠ 0) :
    Injective (fun c : Circle => normalRotation c z) := by
  intro c e he
  have hp := congrArg CompatibleCover.normalPhase he
  rw [normalPhase_rotation c hz,normalPhase_rotation e hz] at hp
  exact mul_right_cancel hp

/-- The actual native n deck points are distinct on the original regular
locus. This conclusion is supplied to finite exhaustion by the callers. -/
theorem original_deck_orbit_injective (n : ℕ) (hn : 0 < n) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    Injective (fun g : ZMod n => originalNativeDeckLinear n g z) := by
  intro g h he
  apply originalZModDeckCircle_injective n hn
  apply normal_rotation_injective (ASDGeometry.normalProjection z) hz
  have hp := congrArg (fun w : Model 4 => (originalNormalSplit w).2) he
  simpa only [originalNativeDeckLinear,originalNormalSplit_fullRotation] using hp

variable {K : Representative} {d : ImmersedDisk K}

/-- Exact inverse end coordinates, with the original real clock read out. -/
def endCoordinates (G : Completion.Geometry d) (side : Bool)
    (p : Completion.Ambient d) : UnitS3 × ℝ :=
  let q := (openEndHomeomorph G side).symm p
  (q.1,q.2.val)

theorem endCoordinates_openEnd (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    endCoordinates G side (ASDGeometry.openEndMap (d := d) side p) = (p.1,p.2.val) := by
  have he : (openEndHomeomorph G side).symm (ASDGeometry.openEndMap (d := d) side p) = p :=
    (openEndHomeomorph G side).left_inv (by rw [openEndHomeomorph_source]; exact mem_univ p)
  exact congrArg (fun q : UnitS3 × Completion.PositiveTime => (q.1,q.2.val)) he

theorem endCoordinates_rawEnd (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × ℝ) (ht : 0 < p.2) :
    endCoordinates G side (P053.OriginalDeepEndClock.rawEndMap d side p) = p := by
  change endCoordinates G side (ASDGeometry.openEndMap (d := d) side
    (p.1,P053.OriginalDeepEndClock.positiveClock p.2)) = p
  rw [endCoordinates_openEnd,P053.OriginalDeepEndClock.positiveClock_read p.2 ht]

theorem rawEndMap_continuousOn (G : Completion.Geometry d) (side : Bool) :
    ContinuousOn (P053.OriginalDeepEndClock.rawEndMap d side)
      ((univ : Set UnitS3) ×ˢ Ioi (0 : ℝ)) := by
  have hc : ContinuousOn P053.OriginalDeepEndClock.positiveClock (Ioi (0 : ℝ)) := by
    change ContinuousOn P053.OriginalDeepEndClock.positiveClockInclusion.symm (Ioi (0 : ℝ))
    apply P053.OriginalDeepEndClock.positiveClockInclusion.symm.toOpenPartialHomeomorph.continuousOn.mono
    intro t ht
    change t ∈ P053.OriginalDeepEndClock.positiveClockInclusion.target
    rw [P053.OriginalDeepEndClock.positiveClockInclusion,P053.OpenSubtypeDiffeomorph.inclusion_target]
    exact ht
  exact (openEndMap_isOpenEmbedding G side).continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk
      (hc.comp continuous_snd.continuousOn (fun p hp => hp.2)))

universe u
variable {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d n omega)

def nativeEndCoordinates (side : Bool) (c : Completion.Surface d) (z : Model 4) : UnitS3 × ℝ :=
  endCoordinates S.completion side (originalNativeProjection S (Sum.inl c) z)

theorem nativeEndCoordinates_deck (side : Bool) (c : Completion.Surface d)
    (g : ZMod n) (z : Model 4) :
    nativeEndCoordinates S side c (originalNativeDeckLinear n g z) =
      nativeEndCoordinates S side c z := by
  apply congrArg (endCoordinates S.completion side)
  exact originalNativeDeckLinear_projection n (S.atlas.charts c).chart g z

#print axioms originalZModDeckCircle_injective
#print axioms original_deck_orbit_injective
#print axioms endCoordinates_rawEnd
#print axioms rawEndMap_continuousOn
#print axioms nativeEndCoordinates_deck
end P053.OriginalCyclicFibre
end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace P053.OriginalCyclicFibre
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingRootBallParameter001
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

/-- The actual incoming normal cover has a singleton fibre above its axis.
This uses the original cover's axis iff and fixes-axis equations. -/
theorem incoming_axis_fibre_unique (n : ℕ) (p q : UnitS3)
    (hp : incomingNormalCoordinate (incomingNativeSphereMap n p).val = 0)
    (he : incomingNativeSphereMap n p = incomingNativeSphereMap n q) : p = q := by
  have hp0 : incomingNormalCoordinate p.val = 0 :=
    (incomingNativeCover_axis_iff n p.val).mp hp
  have hq0 : incomingNormalCoordinate q.val = 0 := by
    apply (incomingNativeCover_axis_iff n q.val).mp
    exact (congrArg (fun y : UnitS3 => incomingNormalCoordinate y.val) he).symm.trans hp
  apply Subtype.ext
  calc
    p.val = incomingNativeCover n p.val := (incomingNativeCover_fixes_axis n p.val hp0).symm
    _ = incomingNativeCover n q.val := congrArg Subtype.val he
    _ = q.val := incomingNativeCover_fixes_axis n q.val hq0

theorem incoming_axis_fibre_unique_of_base (n : ℕ) (p q : UnitS3)
    (hp : incomingNativeSphereMap n p ∈ range unknotRepresentative)
    (he : incomingNativeSphereMap n p = incomingNativeSphereMap n q) : p = q := by
  apply incoming_axis_fibre_unique n p q _ he
  obtain ⟨c,hc⟩ := hp
  rw [← hc]
  exact incomingNormalCoordinate_position c

#print axioms incoming_axis_fibre_unique
#print axioms incoming_axis_fibre_unique_of_base
end P053.OriginalCyclicFibre
end
