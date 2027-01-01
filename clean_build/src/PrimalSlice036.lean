import RegularPrimal036
import MappedCore036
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

variable (h : capLaws D)

def sliceS (h : capLaws D) (i : D.atlas.Chart) : D.SourceSpace 0 →L[ℝ] Lp Fibre 2 (nu i) :=
  (sRows_slice D h.2.1 i).choose

def sliceT (h : capLaws D) (i : D.atlas.Chart) : D.TargetSpace 0 →L[ℝ] Lp Fibre 2 (nu i) :=
  (tRows_slice D h.2.1 h.1 i).choose

theorem sliceS_law (h : capLaws D) (i : D.atlas.Chart) :
    restrictionLaw D (sourceInsertionLinear D 0) (sRows D) i (sliceS D h i) :=
  (sRows_slice D h.2.1 i).choose_spec

theorem sliceT_law (h : capLaws D) (i : D.atlas.Chart) :
    restrictionLaw D (targetInsertionLinear D 0) (tRows D) i (sliceT D h i) :=
  (tRows_slice D h.2.1 h.1 i).choose_spec

theorem read_primal (h : capLaws D) (x : (Ps).X) (t : D.TargetCore)
    (hx : (Ps).D x = (Ps).tgt ((liftTarget D w).symm t)) :
    ∃ g : E → Fibre, ContDiffOn ℝ ∞ g (U i) ∧
      (sliceS Dw h i ((Ps).J x) : E → Fibre) =ᵐ[nu i] g ∧
      EqOn (mapped D w i g) (tRows D i ((liftTarget D w).symm t)) (U i) := by
  let S : (Ps).X →L[ℝ] Lp Fibre 2 (nu i) := (sliceS Dw h i).comp (Ps).J
  let T : (Ps).X →L[ℝ] Lp Fibre 2 (nu i) := (sliceT Dw h i).comp (Ps).D
  let b := fun s => tRows D i ((Ps).d s)
  have hs (s : D.SourceCore) : (S ((Ps).src s) : E → Fibre) =ᵐ[nu i] sRows D i s :=
    (sliceS_law Dw h i).2.1 s
  have ht (s : D.SourceCore) : (T ((Ps).src s) : E → Fibre) =ᵐ[nu i] b s := by
    rw [show T ((Ps).src s) = sliceT Dw h i ((Ps).tgt ((Ps).d s)) from
      congrArg (sliceT Dw h i) ((Ps).read s)]
    exact (sliceT_law Dw h i).2.1 _
  have ht' : (T x : E → Fibre) =ᵐ[nu i] tRows D i ((liftTarget D w).symm t) := by
    rw [show T x = sliceT Dw h i ((Ps).tgt ((liftTarget D w).symm t)) from
      congrArg (sliceT Dw h i) hx]
    exact (sliceT_law Dw h i).2.1 _
  exact regular_primal D.dimension_four (U i) (D.atlas.domain_open i)
    (mapped D w i) (mapped_regular D w i h.1) (Ps).src (Ps).source_dense
    S T (sRows D i) b (sRows_smooth D i) hs ht (mapped_core D B w i)
    x _ (tRows_smooth D i _) ht'

#print axioms sliceS
#print axioms sliceT
#print axioms sliceS_law
#print axioms sliceT_law
#print axioms read_primal
end Knot036.Tail
end
