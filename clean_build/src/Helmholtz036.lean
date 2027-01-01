import PlainOff
import SupportTransfer036
noncomputable section
open Set
open Filter
open Topology
open Function
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open NativeTargetJets
open NativeInvariantSmoothing
open NativeExteriorJets
open I13OriginalNormalizedConjugation
open KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart
open GG29Construction

universe u v

open P036OriginalTargetDensity
variable (D : OriginalNativeAnalyticChannel.{u,v})
    (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)
local notation "A" => D.atlas
local notation "P" => Knot036.NativeGraph.plain D B
local notation "C" => D.colour
local notation "J" => D.connection
local notation "Alt" => realAlternationLinear (A).dimension 2
local notation "cov" i:arg s:arg z:arg => orderedCovariantTensor (J) i ((s).val i) z
local notation "Core0" => ActualNativeCores.Scalar (A) (C) D.adjoint (D.ordered 0)

def zeroTwo : Core0 →ₗ[ℝ] D.TargetCore where
  toFun s := (s,0)
  map_add' s t := by change (s+t,0) = (s+t,0+0); rw [add_zero]
  map_smul' r s := by change (r • s,0) = (r • s,r • 0); rw [smul_zero]

theorem plain_minus (s : D.SourceCore) (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i) :
    ((P) s).1.val i z Fin.elim0 = -metricTrace D.metric i z (cov i s z) :=
  congrArg Prod.fst (Knot036.NativeGraph.plain_read D B s i z hz)

theorem plain_plus (s : D.SourceCore) (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i) :
    ((P) s).2.val.val i z =
      Real.sqrt 2 • nativeSelfDualProjection (A) (C) D.hodge i z
        ((Alt) ((C) i) (cov i s z)) :=
  congrArg Prod.snd (Knot036.NativeGraph.plain_read D B s i z hz)

theorem plain_anti (s : D.SourceCore) (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i)
    (he : ((P) s).2.val.val i z = 0) :
    D.hodge.star i z ((Alt) ((C) i) (cov i s z)) = -((Alt) ((C) i) (cov i s z)) := by
  rw [plain_plus D B s i z hz,nativeSelfDualProjection] at he
  have ha := (smul_eq_zero.mp he).resolve_left (by norm_num)
  exact neg_eq_of_add_eq_zero_right ((smul_eq_zero.mp ha).resolve_left (by norm_num)) |>.symm

theorem plain_pure (s : D.SourceCore)
    (he : ∀ i z, z ∈ (A).domain i → (Alt) ((C) i) (cov i s z) = 0) :
    (P) s = zeroTwo D ((P) s).1 := by
  refine Prod.ext rfl (Subtype.ext ?_)
  apply NativeCompactCore.ext_on
  intro i z hz
  change ((P) s).2.val.val i z = 0
  rw [plain_plus D B s i z hz,he i z hz,nativeSelfDualProjection,map_zero,add_zero,
    smul_zero,smul_zero]

#print axioms zeroTwo
#print axioms plain_minus
#print axioms plain_plus
#print axioms plain_anti
#print axioms plain_pure
end Knot036.Coh
end
