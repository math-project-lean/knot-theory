import PostLaw036
import ActualRegular036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13300
set_option synthInstance.maxHeartbeats 420000

namespace Knot036.Tail

open Set Filter Function MeasureTheory Topology
open scoped ContDiff Topology BigOperators Matrix
open Knot036.Chart Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.P007I13.GaugeTrace KnotHolonomy.P007I13.OperatorNormalization
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open NativeFiniteJets NativeInvariantSmoothing P038Geometry
open P036OriginalTargetDensity P043ChannelMeasureTransport P043NativeChannelCores
open Geometry.GG37 P039OriginalChannelDensity
open P038NativePacket GG29Construction P053.DeckConnection

universe u v

variable (D : OriginalNativeAnalyticChannel.{u,v})

local notation "E" => D.atlas.Model
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))

local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) :=
  D.adjoint.finiteDimensional i

abbrev fullTarget (i : D.atlas.Chart) :=
  NativeOrdered D.atlas.dimension 0 (D.colour i) ×
    NativeAlternating D.atlas.dimension 2 (D.colour i)

def fullValue (i : D.atlas.Chart) (t : D.TargetCore) (z : E) : fullTarget D i :=
  (t.1.val i z, t.2.val.val i z)

def fullOutput (i : D.atlas.Chart) (f : E → S₁ i) (z : E) : fullTarget D i :=
  ((continuousMultilinearCurryFin0 ℝ E (D.colour i)).symm (outputAt D i f z).1,
    (outputAt D i f z).2)

abbrev fullTransport : NativeLinearTransport D.atlas (fullTarget D) :=
  _root_.P038.NativeProductTransport.transport D.atlas
    (fun j => NativeOrdered D.atlas.dimension 0 (D.colour j))
    (fun j => NativeAlternating D.atlas.dimension 2 (D.colour j))
    (orderedData D.atlas D.colour D.adjoint 0).toNativeLinearTransport
    (alternatingData D.atlas D.colour D.adjoint 2).toNativeLinearTransport

variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)

theorem full_average (h : capLaws D) (i : D.atlas.Chart) (f : E → S₁ i)
    (hf : ContDiff ℝ ∞ f) (s : D.SourceCore)
    (hs : s.val i = P038NativePacket.average D.atlas
      (fun j => NativeOrdered D.atlas.dimension 1 (D.colour j))
      (D.ordered 1).toNativeLinearTransport i f)
    (z : E) (hz : z ∈ U i) :
    fullValue D i (Knot036.NativeGraph.plain D B s) z =
      P038NativePacket.average D.atlas (fullTarget D) (fullTransport D) i (fullOutput D i f) z := by
  let lift (p : T₂ i) : fullTarget D i :=
    ((continuousMultilinearCurryFin0 ℝ E (D.colour i)).symm p.1, p.2)
  let t := Knot036.NativeGraph.plain D B s
  have hRead : fullValue D i t z = fullOutput D i (s.val i) z := by
    calc
      _ = lift (t.1.val i z Fin.elim0, t.2.val.val i z) := by
        apply Prod.ext
        · change t.1.val i z = (continuousMultilinearCurryFin0 ℝ E (D.colour i)).symm
            (t.1.val i z Fin.elim0)
          apply ContinuousMultilinearMap.ext
          intro p
          simpa only [continuousMultilinearCurryFin0_symm_apply_apply] using
            congrArg (fun q : Fin 0 → E => t.1.val i z q) (Subsingleton.elim p Fin.elim0)
        · rfl
      _ = _ := congrArg lift (Knot036.NativeGraph.plain_read D B s i z hz)
  have hHodge : NativeHodgeTwoLaws D.atlas D.colour D.adjoint
      (alternatingData D.atlas D.colour D.adjoint 2) D.hodge := by
    rw [← h.2.2.2.2.2.1]
    exact D.hodgeLaws
  have hOutput (g : E → S₁ i) :
      fullOutput D i g = primal_field D.atlas D.colour D.metric (fun _ _ => 0) D.hodge i g := by
    funext y
    simp only [fullOutput, outputAt, primal_field, h.2.2.2.2.2.2]
  have hAverage := primal_average D.atlas D.atlasLaws D.colour D.adjoint B D.metric
    (fun _ _ => 0) D.hodge hHodge (ordered_overlap_smooth D.atlas D.colour D.adjoint 1)
    i z hz f hf.contDiffOn (fun _ _ _ => by simp)
  change fullValue D i t z = _
  rw [hRead, hs, h.2.2.2.2.1 1, hOutput, hOutput]
  exact hAverage

theorem full_equivariant (h : capLaws D) (i : D.atlas.Chart) (t : D.TargetCore)
    (k : ZMod (D.atlas.order i)) (z : E) (hz : z ∈ U i) :
    fullValue D i t (D.atlas.deck i k z) =
      (fullTransport D).deck i k z (fullValue D i t z) := by
  apply Prod.ext
  · change t.1.val i (D.atlas.deck i k z) =
      (orderedData D.atlas D.colour D.adjoint 0).toNativeLinearTransport.deck i k z (t.1.val i z)
    simpa only [h.2.2.2.2.1 0] using (NativeCompactCore.core_compatible t.1).1 i k z hz
  · change t.2.val.val i (D.atlas.deck i k z) =
      (alternatingData D.atlas D.colour D.adjoint 2).toNativeLinearTransport.deck i k z
        (t.2.val.val i z)
    simpa only [h.2.2.2.2.2.1] using (NativeCompactCore.core_compatible t.2.val).1 i k z hz

end Knot036.Tail

end

#print axioms Knot036.Tail.fullTarget
#print axioms Knot036.Tail.fullValue
#print axioms Knot036.Tail.fullOutput
#print axioms Knot036.Tail.fullTransport
#print axioms Knot036.Tail.full_average
#print axioms Knot036.Tail.full_equivariant
