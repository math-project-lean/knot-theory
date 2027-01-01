import TargetFibre036
import ChannelAverage036
import MappedSelf036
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
local notation "pair₀" => DeckPhysicalPairing.genuineTargetPairingCLM D.atlas D.colour D.metric i
local notation "Aver" => P038NativePacket.average D.atlas (Ft) (Tt) i

def scaledOut (g : E → Fibre) (z : E) : (Ft) i :=
  (wt z)⁻¹ • fullOutput D i (unpack D w i g) z

theorem scaled_average (h : capLaws D) (g : E → Fibre)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ U i) (s : D.SourceCore)
    (he : s.val i = P038NativePacket.average D.atlas
      (fun j => NativeOrdered D.atlas.dimension 1 (D.colour j))
      (D.ordered 1).toNativeLinearTransport i (unpack D w i g))
    (z : E) (hz : z ∈ U i) :
    fullValue D i ((liftTarget D w).symm (plain D B s)) z =
      (Aver) (scaledOut D w i g) z := by
  change (wt z)⁻¹ • fullValue D i (plain D B s) z = _
  rw [full_average D B h i _ (unpack_global D w i g hg hs) s he z hz]
  classical
  letI : NeZero (D.atlas.order i) := ⟨(D.atlas.order_pos i).ne'⟩
  simp only [P038NativePacket.average,if_pos hz,averageRaw]
  rw [smul_comm,Finset.smul_sum]
  apply congrArg ((↑(D.atlas.order i) : ℝ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro k _
  rw [scaledOut, D.atlas.deck_projection i k z hz,map_smul]

theorem fRows_pair (h : positiveStar D) (t : D.TargetCore) (z : E) (hz : z ∈ U i)
    (b : (Ft) i) (hb : D.hodge.star i z b.2 = b.2) :
    (rho) i z * (pair₀) z (fullValue D i t z) b =
      inner ℝ (tRows D i t z) (rootDensity D i z • tFrame D i z (b.1 Fin.elim0,b.2)) := by
  rw [tRows, real_inner_smul_left, real_inner_smul_right,← mul_assoc,
    ← sq,root_sq D i z hz]
  exact congrArg ((rho) i z * ·)
    (target_frame_inner D h i z hz (fullValue D i t z) b (t.2.property i z hz) hb).symm

theorem scaled_pair (h : positiveStar D) (t : D.TargetCore) (g : E → Fibre)
    (z : E) (hz : z ∈ U i) :
    (rho) i z * (pair₀) z (fullValue D i t z) (scaledOut D w i g z) =
      inner ℝ (tRows D i t z) (mapped D w i g z) := by
  have hh : D.hodge.star i z (scaledOut D w i g z).2 = (scaledOut D w i g z).2 := by
    change D.hodge.star i z ((wt z)⁻¹ • (outputAt D i (unpack D w i g) z).2) = _
    rw [map_smul,output_self D i _ z hz]
    rfl
  rw [fRows_pair D i h t z hz _ hh,mapped_read]
  change inner ℝ _ (rootDensity D i z • tFrame D i z
    ((wt z)⁻¹ • outputAt D i (unpack D w i g) z)) = _
  rw [map_smul,smul_smul,mult,inv_div,div_eq_mul_inv]

#print axioms scaledOut
#print axioms scaled_average
#print axioms fRows_pair
#print axioms scaled_pair
end Knot036.Tail
end
