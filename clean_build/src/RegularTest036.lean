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
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P053 P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open Knot036.NativeGraph NativePositiveWeights P053N12OriginalChannelDifferential
variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : BaseWeight D.atlas) (i : D.atlas.Chart)
local notation "wt" z:arg => w.val (D.atlas.projection i z)

open Knot036.Harmonic

theorem regular_test {d : ℕ} (hd : d = 4) (X : Set (NativeE d)) (hu : IsOpen X)
    (L : (NativeE d → Fibre) → NativeE d → Fibre)
    (hL : regularOp hd X L) (g : NativeE d → Fibre) (hg : ContDiff ℝ ∞ g)
    (hk : HasCompactSupport g) (hs : tsupport g ⊆ X) :
    ∃ b : Lp Fibre 2 volume, (b : NativeE d → Fibre) =ᵐ[volume.restrict X] L g := by
  subst d
  unfold regularOp at hL
  obtain ⟨R, B, hR, hB, hOp⟩ := hL
  let P := frameSymbol primary (frameMap R)
  have ht : TestIn X g := ⟨hg,hk,hs⟩
  have htest := ht.forward P B hu (fun j => frame_symbol_smooth hR primary j) hB
  have hp : MemLp (operate P B g) 2 volume := htest.1.continuous.memLp_of_hasCompactSupport
    htest.2.1
  have haa : (hp.toLp _ : NativeE 4 → Fibre) =ᵐ[volume.restrict X] operate P B g := ae_restrict_of_ae hp.coeFn_toLp
  refine ⟨hp.toLp _, haa.trans ?_⟩
  filter_upwards [ae_restrict_mem hu.measurableSet] with z hz
  exact (hOp g hg.contDiffOn z hz).symm

#print axioms regular_test
end Knot036.Tail
end
