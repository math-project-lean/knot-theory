import RegularDual036
import RegularTest036
import PrimalSlice036
import PairTest036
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

theorem dual_test (h : capLaws D) (g : E → Fibre)
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ U i)
    (b : Lp Fibre 2 volume) (hb : (b : E → Fibre) =ᵐ[nu i] mapped D w i g) :
    ∃ s : D.SourceCore, (Ps).tgt ((liftTarget D w).symm (plain D B s)) =
      synthesis volume (U i) (sliceT Dw h i) b := by
  obtain ⟨K,hkK,hK,hU,hD,_⟩ := saturated_enlarge D.atlas D.atlasLaws i (tsupport g) hk hs
  obtain ⟨s,he,h0⟩ := cap_post D B h i K hK hU hD (unpack D w i g)
    (unpack_global D w i g hg hs) (fun z hz => unpack_zero D w i g z (mt (@hkK z) hz))
  let a := (liftTarget D w).symm (plain D B s)
  have hoff (j : D.atlas.Chart) (z : E) (hz : z ∈ U j)
      (hu : D.atlas.projection j z ∉ D.atlas.projection i '' (U i)) :
      tRows Dw j a z = 0 := by
    have hx : Knot036.Cutoff.observe D j z (plain D B s) = 0 :=
      Knot036.Coh.plain_off D B i K hK hU s h0 j z hz (fun hx => hu (image_mono hU hx))
    change tRows D j ((liftTarget D w).symm (plain D B s)) z = _
    rw [rows_inverse,hx,map_zero,smul_zero]
  have ht := sliceT_law Dw h i
  refine ⟨s, ?_⟩
  k036_bind (synthesis_id volume (U i) (sliceT Dw h i)
    (targetInsertionLinear Dw 0) (tRows Dw i)) from_slots
    [P043NativeChannelCores.targetInsertion_denseRange Dw 0,ht.2.1,b,mapped D w i g,hb,a,
      fun t => ht.2.2 t a hoff, paired_test D B w i h g hg hs s he]

theorem dual_weak (h : capLaws D) (y : (Ps).Y)
    (hy : ∀ s, inner ℝ y ((Ps).tgt ((liftTarget D w).symm (plain D B s))) = 0)
    (g : E → Fibre) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hs : tsupport g ⊆ U i) :
    (∫ z in U i, inner ℝ (sliceT Dw h i y z) (mapped D w i g z)) = 0 := by
  obtain ⟨b,hb⟩ := regular_test D.dimension_four (U i) (D.atlas.domain_open i)
    (mapped D w i) (mapped_regular D w i h.1) g hg hk hs
  obtain ⟨s,he⟩ := dual_test D B w i h g hg hk hs b hb
  have hm := (synthesis_test volume (U i) (sliceT Dw h i) y b (sliceT Dw h i y)
    (mapped D w i g) Filter.EventuallyEq.rfl hb).2
  exact hm.symm.trans ((congrArg (inner ℝ y) he.symm).trans (hy s))

theorem read_dual (h : capLaws D) (y : (Ps).Y)
    (hy : ∀ s, inner ℝ y ((Ps).tgt ((liftTarget D w).symm (plain D B s))) = 0) :
    ∃ f : E → Fibre, ContDiffOn ℝ ∞ f (U i) ∧
      (sliceT Dw h i y : E → Fibre) =ᵐ[nu i] f ∧
      ∀ g, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U i →
        (∫ z in U i, inner ℝ (f z) (mapped D w i g z)) = 0 := by
  exact regular_dual D.dimension_four (U i) (D.atlas.domain_open i)
    (mapped D w i) (mapped_regular D w i h.1) (sliceT Dw h i y) (dual_weak D B w i h y hy)

#print axioms dual_test
#print axioms dual_weak
#print axioms read_dual
end Knot036.Tail
end
