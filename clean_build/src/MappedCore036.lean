import PostLaw036
import GaugeRegular036
import CapRows036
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
local notation "nu" i:arg => (volume.restrict (D.atlas.domain i))

open Knot036.NativeGraph NativePositiveWeights P053N12OriginalChannelDifferential
variable (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (w : BaseWeight D.atlas) (i : D.atlas.Chart)
local notation "Dw" => replaceWeight D w
local notation "Ps" => piece Dw B
local notation "wt" z:arg => w.val (D.atlas.projection i z)

def mult (z : E) := wt z / rootDensity D i z
def unpack (f : E → Fibre) (z : E) : (S₁ i) :=
  (sFrame D i z).symm (mult D w i z • f z)
def mapped (f : E → Fibre) (z : E) :=
  (mult D w i z)⁻¹ • fourOp D i (fun y => mult D w i y • f y) z

theorem mult_pos (z : E) (hz : z ∈ U i) : 0 < mult D w i z :=
  div_pos (w.pos _) (root_pos D i z hz)

theorem mult_smooth : ContDiffOn ℝ ∞ (mult D w i) (U i) :=
  (w.smooth i).div (root_smooth D i) fun z hz => (root_pos D i z hz).ne'

theorem mapped_regular (h : positiveStar D) :
    regularOp D.dimension_four (U i) (mapped D w i) :=
  gauge_regular D.dimension_four (U i) (D.atlas.domain_open i) (fourOp D i)
    (fourOp_regular D h i) (mult D w i) (mult_smooth D w i) (fun z hz => (mult_pos D w i z hz).ne')

theorem mapped_read (f : E → Fibre) (z : E) :
    mapped D w i f z =
      (mult D w i z)⁻¹ • tFrame D i z (outputAt D i (unpack D w i f) z) := rfl

theorem unpack_smooth (f : E → Fibre) (hf : ContDiffOn ℝ ∞ f (U i)) :
    ContDiffOn ℝ ∞ (unpack D w i f) (U i) :=
  (smooth_frames D i).2.1.clm_apply ((mult_smooth D w i).smul hf)

theorem unpack_rows (s : D.SourceCore) (z : E) (hz : z ∈ U i) :
    unpack D w i (sRows D i s) z = (liftSource D w s).val i z := by
  change _ = wt z • s.val i z
  rw [unpack, sRows, mult, smul_smul, div_mul_cancel₀ _ (root_pos D i z hz).ne',
    map_smul, ContinuousLinearEquiv.symm_apply_apply]

theorem rows_inverse (t : D.TargetCore) (z : E) :
    tRows D i ((liftTarget D w).symm t) z =
      (mult D w i z)⁻¹ • tFrame D i z (Knot036.Cutoff.observe D i z t) := by
  have h : Knot036.Cutoff.observe D i z ((liftTarget D w).symm t) =
      (wt z)⁻¹ • Knot036.Cutoff.observe D i z t := rfl
  rw [tRows,h,map_smul,smul_smul,mult,inv_div,div_eq_mul_inv]

theorem output_congr (f g : E → (S₁ i)) (z : E) (h : f =ᶠ[𝓝 z] g) :
    outputAt D i f z = outputAt D i g z := by
  rw [outputAt, outputAt, orderedCovariantTensor_congr_germ D.connection i f g z h.eq_of_nhds h]

theorem mapped_core (s : D.SourceCore) :
    EqOn (mapped D w i (sRows D i s)) (tRows D i ((Ps).d s)) (U i) := by
  intro z hz
  have he : (Ps).d s = (liftTarget D w).symm (plain D B (liftSource D w s)) :=
    (liftTarget D w).eq_symm_apply.mpr (weight_read Dw B s).symm
  have h : unpack D w i (sRows D i s) =ᶠ[𝓝 z] (liftSource D w s).val i :=
    (D.atlas.domain_open i).eventually_mem hz |>.mono (fun y hy => unpack_rows D w i s y hy)
  have ht : Knot036.Cutoff.observe D i z (plain D B (liftSource D w s)) =
      outputAt D i ((liftSource D w s).val i) z := plain_read D B _ i z hz
  rw [he, rows_inverse, mapped_read, output_congr D i _ _ z h, ht]

#print axioms mult
#print axioms unpack
#print axioms mapped
#print axioms mult_pos
#print axioms mult_smooth
#print axioms mapped_regular
#print axioms mapped_read
#print axioms unpack_smooth
#print axioms unpack_rows
#print axioms rows_inverse
#print axioms output_congr
#print axioms mapped_core
end Knot036.Tail
end
