import MetricSymbol
import ZeroEnergy

noncomputable section
namespace Knot036.Cutoff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativePositiveWeights P036OriginalTargetDensity
open P053N12OriginalChannelDifferential P043ChannelMeasureTransport
open Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1640000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (BL : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
  (i : D.atlas.Chart) (z : D.atlas.Model)
local notation "A" => D.atlas
local notation "Pt" => (A).projection i z
local notation "CoreW" => coreEquiv (D.ordered 1).toNativeLinearTransport D.weight
local notation "e" => Geometry.GG37.nativeMetricFrame (A) D.metric i z
local notation "Jet" => NativeOrdered (A).dimension 1 (D.colour i)
local notation "Pair" => (D.colour i × NativeAlternating (A).dimension 2 (D.colour i))

def observe : D.TargetCore →ₗ[ℝ] Pair where
  toFun t := (t.1.val i z Fin.elim0, t.2.val.val i z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def density (c : (A).Model →L[ℝ] ℝ) : ℝ :=
  ∑ j, (c ((e) j)) ^ 2

def valueSq (a : Jet) : ℝ := ∑ j, ‖a ![(e) j]‖ ^ 2

def pairSq (t : Pair) : ℝ :=
  ‖t.1‖ ^ 2 + (1/2 : ℝ) *
    (∑ p : Fin 2 → Fin (A).dimension, ‖t.2 ![(e) (p 0), (e) (p 1)]‖ ^ 2)

theorem pair_energy (t : D.TargetCore) (hz : z ∈ (A).domain i) :
    targetEnergy D 0 t (Pt) = pairSq D i z (observe D i z t) :=
  target_zero_energy D t i z hz

theorem native_gap (s : D.SourceCore) (t : D.TargetCore) (hz : z ∈ (A).domain i)
    (f : (A).Model → ℝ) (hf : DifferentiableAt ℝ f z)
    (T : (A).Model → Jet) (ht : DifferentiableAt ℝ T z)
    (a : Jet) (ha : T z = D.weight.val (Pt) • a)
    (hs : ((CoreW) s).val i =ᶠ[𝓝 z] fun y => f y • T y)
    (htarget : observe D i z t =
      f z • project D.metric D.hodge i z
        ((D.weight.val (Pt))⁻¹ • orderedCovariantTensor D.connection i T z)) :
    observe D i z (nativeCore D BL s - t) =
      sym D.metric D.hodge i z (fderiv ℝ f z) a := by
  change observe D i z (nativeCore D BL s) - observe D i z t = _
  rw [htarget]
  exact cut_projected D.connection D.metric D.hodge i z D.atlasLaws BL D.reference_smooth
    D.lc_smooth D.actual_first_covariant (D.ordered 0) (D.ordered 1) (D.ordered 2)
    D.alternating2 D.hodgeLaws D.weight s hz f hf T ht a ha hs

theorem native_energy (s : D.SourceCore) (t : D.TargetCore) (hz : z ∈ (A).domain i)
    (hlaw : EnergyLaw (A).dimension (D.metric.tensor i z) (D.hodge.star i z))
    (f : (A).Model → ℝ) (hf : DifferentiableAt ℝ f z)
    (T : (A).Model → Jet) (ht : DifferentiableAt ℝ T z)
    (a : Jet) (ha : T z = D.weight.val (Pt) • a)
    (hs : ((CoreW) s).val i =ᶠ[𝓝 z] fun y => f y • T y)
    (htarget : observe D i z t =
      f z • project D.metric D.hodge i z
        ((D.weight.val (Pt))⁻¹ • orderedCovariantTensor D.connection i T z)) :
    targetEnergy D 0 (nativeCore D BL s - t) (Pt) =
      density D i z (fderiv ℝ f z) * valueSq D i z a := by
  rw [pair_energy D i z _ hz,native_gap D BL i z s t hz f hf T ht a ha hs htarget]
  exact symbol_energy D.metric D.hodge i z hz hlaw (fderiv ℝ f z) a

theorem native_vanish (s : D.SourceCore) (t : D.TargetCore) (hz : z ∈ (A).domain i)
    (hs : s.val i =ᶠ[𝓝 z] fun _ => 0)
    (ht : observe D i z t = 0) :
    targetEnergy D 0 (nativeCore D BL s - t) (Pt) = 0 := by
  have hw : ((CoreW) s).val i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hs, ((A).domain_open i).mem_nhds hz] with y hy hy'
    change D.weight.val ((A).projection i y) • s.val i y = 0
    rw [hy, smul_zero]
  have hread := native_gap D BL i z s t hz (fun _ => 0) (differentiableAt_const _)
    (fun _ => 0) (differentiableAt_const _) 0 (by rw [smul_zero])
    (by simpa using hw) (by rw [ht,zero_smul])
  have hzero : sym D.metric D.hodge i z (fderiv ℝ (fun _ : (A).Model => (0:ℝ)) z) 0 = 0 := by
    unfold sym
    rw [show firstProduct (fderiv ℝ (fun _ : (A).Model => (0:ℝ)) z) (0 : Jet) = 0 from by
      ext y; rw [firstProduct_apply]; simp,map_zero]
  rw [pair_energy D i z _ hz,hread,hzero]
  simp [pairSq]

#print axioms observe
#print axioms density
#print axioms valueSq
#print axioms pairSq
#print axioms pair_energy
#print axioms native_gap
#print axioms native_energy
#print axioms native_vanish
end Knot036.Cutoff
end
