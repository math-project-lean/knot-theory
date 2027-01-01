import P026TensorTransport
import P053N12OriginalNativeChannel
import NeutralJet036

noncomputable section
open Set
open Function
open Filter
open Topology
open MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace Knot036.Trivial
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open GG29Construction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 11500
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
local notation "C" => Geometry.GG37.nativeColour A V B
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P036OriginalTargetDensity

variable (P : OriginalNativeAnalyticChannel.{u,v})
local notation "φ₀" => neutral P.adjoint
local notation "R₂" => alternatingData P.atlas P.colour (φ₀) 2

def plain_channel (hH : NativeHodgeTwoLaws P.atlas P.colour (φ₀) (R₂) P.hodge) :
    OriginalNativeAnalyticChannel.{u,v} :=
  { P with
    adjoint := φ₀
    connection := silent P.atlas P.colour P.metric
    reference_smooth := fun _ => contDiffOn_const
    lc_smooth := P026LC.nativeLC_smooth P.atlas P.metric
    actual_first_covariant := silent_first P.adjoint P.metric
    ordered := orderedData P.atlas P.colour (φ₀)
    alternating2 := R₂
    hodgeLaws := hH }

theorem plain_channel_laws (hH : NativeHodgeTwoLaws P.atlas P.colour (φ₀) (R₂) P.hodge) :
    NativeAdjointLaws (plain_channel P hH).atlas (plain_channel P hH).atlasLaws
      (plain_channel P hH).colour (plain_channel P hH).adjoint :=
  by k036_done neutral_laws P.adjoint P.atlasLaws
#print axioms plain_channel
#print axioms plain_channel_laws
end Knot036.Trivial
end
