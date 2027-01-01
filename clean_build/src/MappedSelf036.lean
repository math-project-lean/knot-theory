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
local notation "wt" z:arg => w.val (D.atlas.projection i z)

open I13OriginalNormalizedConjugation
theorem output_self (s : E → (S₁ i)) (z : E) (hz : z ∈ U i) :
    D.hodge.star i z (outputAt D i s z).2 = (outputAt D i s z).2 := by
  let b := realAlternationLinear D.atlas.dimension 2 (D.colour i)
    (orderedCovariantTensor D.connection i s z)
  change D.hodge.star i z (Real.sqrt 2 • nativeSelfDualProjection D.atlas D.colour D.hodge i z b) =
    Real.sqrt 2 • nativeSelfDualProjection D.atlas D.colour D.hodge i z b
  simp only [nativeSelfDualProjection, map_smul,map_add,D.hodge.involution i z hz]
  rw [add_comm (D.hodge.star i z b)]

theorem mapped_eq (h : positiveStar D) (f : E → Fibre) (t : D.TargetCore)
    (z : E) (hz : z ∈ U i) (he : mapped D w i f z = tRows D i ((liftTarget D w).symm t) z) :
    outputAt D i (unpack D w i f) z = Knot036.Cutoff.observe D i z t := by
  rw [mapped_read,rows_inverse] at he
  have hh := smul_right_injective (Fibre) (inv_ne_zero (mult_pos D w i z hz).ne') he
  have hi := congrArg (iFrame D i z) hh
  rw [(tFrame_norm D h i z hz _ (output_self D i _ z hz)).2,
      (tFrame_norm D h i z hz _ (t.2.property i z hz)).2] at hi
  exact hi

theorem unpack_zero (f : E → Fibre) (z : E) (hz : z ∉ tsupport f) :
    unpack D w i f z = 0 := by
  rw [unpack, image_eq_zero_of_notMem_tsupport hz, smul_zero,map_zero]

theorem unpack_global (f : E → Fibre) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ U i) :
    ContDiff ℝ ∞ (unpack D w i f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U i
  · exact (unpack_smooth D w i f hf.contDiffOn).contDiffAt ((D.atlas.domain_open i).mem_nhds hz)
  have hh : unpack D w i f =ᶠ[𝓝 z] (fun _ => 0) :=
    ((isClosed_tsupport f).isOpen_compl.eventually_mem (show z ∈ (tsupport f)ᶜ from mt (@hs z) hz)).mono
      fun y hy => unpack_zero D w i f y hy
  exact contDiffAt_const.congr_of_eventuallyEq hh

#print axioms output_self
#print axioms mapped_eq
#print axioms unpack_zero
#print axioms unpack_global
end Knot036.Tail
end
