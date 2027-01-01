import WatchingTarget036
import DualSlice036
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

abbrev OneRaw := ∀ j : D.atlas.Chart, E → S₁ j
abbrev TwoRaw := ∀ j : D.atlas.Chart, E → T₂ j

def followsS (s : ℕ → D.SourceCore) (a : OneRaw D) : Prop :=
  ∀ j, watched (U j) (fun k => (s k).val j) (a j)

def followsT (s : ℕ → D.TargetCore) (b : TwoRaw D) : Prop :=
  ∀ j, watched (U j) (fun k z => Knot036.Cutoff.observe D j z (s k)) (b j)

theorem global_one (h : capLaws D) (x : (Ps).X) (t : D.TargetCore)
    (hx : (Ps).D x = (Ps).tgt ((liftTarget D w).symm t))
    (s : ℕ → D.SourceCore) (hs : Tendsto (fun n => (Ps).src (s n)) atTop (𝓝 x)) :
    ∃ a : OneRaw D, matchesOne D a ∧ followsS D (fun k => liftSource D w (s k)) a ∧
      ∀ j z, z ∈ U j → outputAt D j (a j) z = Knot036.Cutoff.observe D j z t := by
  choose g hg he hl using fun j => read_primal D B w j h x t hx
  let a : OneRaw D := fun j => unpack D w j (g j)
  have ha (j) : ContDiffOn ℝ ∞ (a j) (U j) := unpack_smooth D w j _ (hg j)
  have hw : followsS D (fun k => liftSource D w (s k)) a := by
    intro j
    have hp := watch_lp (U j) (sliceS Dw h j) (sourceInsertionLinear Dw 0)
      (sRows Dw j) (sliceS_law Dw h j).2.1 s ((Ps).J x) ((Ps).J.continuous.continuousAt.tendsto.comp hs)
      (g j) (he j)
    apply watch_change hp (D.atlas.domain_open j)
    intro z hz k hk
    have hval := ((sFrame D j z).symm.continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := mult D w j z) |>.smul hk))
    exact hval.congr (fun n => unpack_rows D w j _ z hz)
  refine ⟨a,⟨ha,coherent_ordered D B h 1 (fun k => liftSource D w (s k)) a ha hw⟩,hw,?_⟩
  intro j z hz
  exact mapped_eq D w j h.1 _ t z hz (hl j hz)

def dualDecode (f : E → Fibre) (z : E) : (T₂ i) :=
  (wt z)⁻¹ • (rootDensity D i z)⁻¹ • iFrame D i z (f z)

theorem dualDecode_smooth (f : E → Fibre) (hf : ContDiffOn ℝ ∞ f (U i)) :
    ContDiffOn ℝ ∞ (dualDecode D w i f) (U i) :=
  ((w.smooth i).inv (fun z _ => (w.pos _).ne')).smul
    (((root_smooth D i).inv (fun z hz => (root_pos D i z hz).ne')).smul
      ((smooth_frames D i).2.2.2.clm_apply hf))

theorem dualDecode_rows (h : positiveStar D) (t : D.TargetCore)
    (z : E) (hz : z ∈ U i) :
    dualDecode D w i (tRows D i t) z =
      Knot036.Cutoff.observe D i z ((liftTarget D w).symm t) := by
  rw [dualDecode,tRows,map_smul,inv_smul_smul₀ (root_pos D i z hz).ne',
    (tFrame_norm D h i z hz _ (t.2.property i z hz)).2]
  rfl

theorem global_two (h : capLaws D) (y : (Ps).Y)
    (hy : ∀ s, inner ℝ y ((Ps).tgt ((liftTarget D w).symm (plain D B s))) = 0)
    (t : ℕ → D.TargetCore) (ht : Tendsto (fun n => (Ps).tgt (t n)) atTop (𝓝 y)) :
    ∃ b : TwoRaw D, matchesTwo D b ∧ followsT D (fun k => (liftTarget D w).symm (t k)) b := by
  choose g hg he _ using fun j => read_dual D B w j h y hy
  let b : TwoRaw D := fun j => dualDecode D w j (g j)
  have hb (j) : ContDiffOn ℝ ∞ (b j) (U j) := dualDecode_smooth D w j _ (hg j)
  have hw : followsT D (fun k => (liftTarget D w).symm (t k)) b := by
    intro j
    have hp := watch_lp (U j) (sliceT Dw h j) (targetInsertionLinear Dw 0)
      (tRows Dw j) (sliceT_law Dw h j).2.1 t y ht (g j) (he j)
    apply watch_change hp (D.atlas.domain_open j)
    intro z hz k hk
    have hval := (tendsto_const_nhds (x := (w.val (D.atlas.projection j z))⁻¹)).smul
      ((tendsto_const_nhds (x := (rootDensity D j z)⁻¹)).smul
        ((iFrame D j z).continuous.continuousAt.tendsto.comp hk))
    exact hval.congr (fun n => dualDecode_rows D w j h.1 _ z hz)
  exact ⟨b,coherent_target D B h (fun k => (liftTarget D w).symm (t k)) b hb hw,hw⟩

#print axioms OneRaw
#print axioms TwoRaw
#print axioms followsS
#print axioms followsT
#print axioms global_one
#print axioms dualDecode
#print axioms dualDecode_smooth
#print axioms dualDecode_rows
#print axioms global_two
end Knot036.Tail
end
