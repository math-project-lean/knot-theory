import P040SigmaTE12Call
import PairSign036
import SplittingColumns036
import P040NE02SignedCount
import SectionCoordinates036
import NormalCover036
import CenterDerivative036
import PostedDerivative
import OutgoingWindow
import TestRegion036
import SubtypeRoots036
import OutsideRule
import RetainedLift
import CapGapOutside
import SourceMatch
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false

open Bundle Manifold
open scoped Topology ContDiff Manifold unitInterval

namespace Knot036.Two

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC02 GC03 GC04 GC05 GC06 GC07 DG02

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, E2)

noncomputable def tangent_zero (X : Type) [TopologicalSpace X] [ChartedSpace E2 X]
    [IsManifold I2 ∞ X] (f : C(X,TangentBundle I2 X)) : C(X,TangentBundle I2 X) :=
  ⟨fun p => fiberScale (0, f p),continuous_fiberScale.comp (continuous_const.prodMk f.continuous)⟩

theorem tangent_zero_at {X : Type} [TopologicalSpace X] [ChartedSpace E2 X]
    [IsManifold I2 ∞ X] (f : C(X,TangentBundle I2 X)) (hf : ∀ p, (f p).proj = p) (p : X) :
    tangent_zero X f p = ⟨p,0⟩ := by
  apply TotalSpace.ext (hf p)
  change HEq ((0 : ℝ) • (f p).snd) (0 : TangentSpace I2 p)
  rw [zero_smul]

theorem section_path {X : Type} [TopologicalSpace X] [ChartedSpace E2 X]
    [IsManifold I2 ∞ X] (f : C(X, TangentBundle I2 X))
    (_hf : ∀ p, (f p).proj = p) : f.Homotopic (tangent_zero X f) := by
  have hc : Continuous (fun q : unitInterval × X => 1 - (q.1 : ℝ)) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  refine ⟨{
    toFun := fun q => fiberScale (1 - (q.1 : ℝ), f q.2)
    continuous_toFun := continuous_fiberScale.comp
      (hc.prodMk (f.continuous.comp continuous_snd))
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro p
    change (⟨(f p).proj, (1 - (0 : ℝ)) • (f p).snd⟩ : TangentBundle I2 X) = f p
    simp only [sub_zero, one_smul]
  · intro p
    change fiberScale (1 - ((1:unitInterval):ℝ),f p) = fiberScale ((0:ℝ),f p)
    simp
#print axioms tangent_zero_at
#print axioms tangent_zero
#print axioms section_path

end Knot036.Two

end
