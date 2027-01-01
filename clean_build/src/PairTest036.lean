import PhysicalGradient
import ScaledOutput036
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
local notation "E" => D.atlas.Model
local notation "U" i:arg => D.atlas.domain i
local notation "S₁" i:arg => NativeOrdered D.atlas.dimension 1 (D.colour i)
local notation "T₂" i:arg => (D.colour i × NativeAlternating D.atlas.dimension 2 (D.colour i))
local notation "C₀" i:arg => nativeColour D.atlas D.colour D.adjoint i
local instance (i : D.atlas.Chart) : FiniteDimensional ℝ (D.colour i) := D.adjoint.finiteDimensional i

open P053 P053.DeckPhysicalMeasure
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
  P043OriginalCompletionInstances.nativeTargetComplete
local notation "rho" => DeckPhysicalMeasure.density D.atlas D.metric
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open Knot036.NativeGraph NativePositiveWeights P053N12OriginalChannelDifferential
variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : BaseWeight D.atlas) (i : D.atlas.Chart)
local notation "wt" z:arg => w.val (D.atlas.projection i z)

open P038NativePacket
local notation "Ft" => fullTarget D
local notation "Tt" => fullTransport D
local notation "mm" => DeckPhysicalMeasure.chartMeasure D.atlas D.metric i
local notation "pair₀" => DeckPhysicalPairing.genuineTargetPairingCLM D.atlas D.colour D.metric i
local notation "Aver" => P038NativePacket.average D.atlas (Ft) (Tt) i

theorem paired_test (h : capLaws D) (g : E → Fibre)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ U i) (s : D.SourceCore)
    (he : s.val i = P038NativePacket.average D.atlas
      (fun j => NativeOrdered D.atlas.dimension 1 (D.colour j))
      (D.ordered 1).toNativeLinearTransport i (unpack D w i g)) (t : D.TargetCore)
    (hi : Integrable (fun z => inner ℝ (tRows D i t z) (mapped D w i g z)) (nu i)) :
    (∫ z in U i, inner ℝ (tRows D i t z) (tRows D i ((liftTarget D w).symm (plain D B s)) z))
      = ∫ z in U i, inner ℝ (tRows D i t z) (mapped D w i g z) := by
  let a := (liftTarget D w).symm (plain D B s)
  let u := fullValue D i t
  let b := scaledOut D w i g
  let L := fun z => (pair₀) z (u z) ((Aver) b z)
  let R := fun z => (pair₀) z (u z) (b z)
  have hm := (D.atlas.domain_open i).measurableSet
  have ha : AEMeasurable ((rho) i) (nu i) :=
    ((rho_smooth D i).continuousOn.aestronglyMeasurable hm).aemeasurable
  have hp : ∀ᵐ z ∂(nu i), 0 ≤ (rho) i z :=
    (ae_restrict_mem hm).mono fun z hz => (rho_positive D i z hz).le
  have hl : ∀ᵐ z ∂(nu i), (rho) i z * L z = inner ℝ (tRows D i t z) (tRows D i a z) := by
    filter_upwards [ae_restrict_mem hm] with z hz
    have he' : fullValue D i a z = (Aver) b z := scaled_average D B w i h g hg hs s he z hz
    dsimp only [L]
    rw [← he']
    exact fRows_pair D i h.1 t z hz (fullValue D i a z) (a.2.property i z hz)
  have hr : ∀ᵐ z ∂(nu i), (rho) i z * R z = inner ℝ (tRows D i t z) (mapped D w i g z) :=
    (ae_restrict_mem hm).mono (fun z hz => scaled_pair D w i h.1 t g z hz)
  have hL := density_transport (nu i) ((rho) i) L _ ha hp hl
  have hR := density_transport (nu i) ((rho) i) R _ ha hp hr
  have hc : (∫ z, L z ∂(mm)) = ∫ z, R z ∂(mm) :=
    collapse_target D.atlas D.atlasLaws D.colour D.adjoint B D.metric i
      u b (full_equivariant D h i t) (hR.1.mpr hi)
  exact hL.2.symm.trans (hc.trans hR.2)

#print axioms paired_test
end Knot036.Tail
end
