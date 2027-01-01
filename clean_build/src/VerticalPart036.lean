import Perpendicular036
noncomputable section
open Set Filter Topology Function MeasureTheory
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
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart Knot036.Trivial Knot036.Forms OX07
open GG29Construction

universe u v

open P036OriginalTargetDensity P043NativeChannelCores
variable (D : OriginalNativeAnalyticChannel.{u,v})
local notation "A" => D.atlas
local notation "C" => D.colour
local notation "Core0" => ActualNativeCores.Scalar (A) (C) D.adjoint (D.ordered 0)
local notation "TS" => targetInsertionLinear D 0
local notation "SS" => sourceInsertionLinear D 0
local notation "Q₀" => zeroTwo D

def orthogonalTo (P : D.SourceCore →ₗ[ℝ] D.TargetCore) (t : D.TargetCore) : Prop :=
  ∀ s : D.SourceCore, inner ℝ ((TS) t) ((TS) (P s)) = 0

theorem subtract_scalar (P : D.SourceCore →ₗ[ℝ] D.TargetCore) (t : D.TargetCore)
    (h : orthogonalTo D P t) (hq : orthogonalTo D P ((Q₀) t.1)) :
    orthogonalTo D P (0,t.2) := by
  intro s
  have h1 := h s
  have he : t = (0,t.2) + (Q₀) t.1 := Prod.ext (zero_add _).symm (add_zero _).symm
  have h2 := hq s
  rw [he,map_add,inner_add_left,h2,add_zero] at h1
  exact h1

theorem gradient_perp (P : D.SourceCore →ₗ[ℝ] D.TargetCore) (t : D.TargetCore) (g : D.SourceCore)
    (h : orthogonalTo D P t) (hq : P g = (Q₀) (P g).1)
    (hg : inner ℝ ((SS) g) ((SS) g) = inner ℝ ((TS) ((Q₀) t.1)) ((TS) (P g))) :
    (SS) g = 0 := by
  have h1 := h g
  have h2 := target_perp D t (P g).1
  have h3 := congrArg (TS) hq
  have h4 := congrArg (inner ℝ ((TS) t)) h3
  have h5 := congrArg (inner ℝ ((TS) ((Q₀) t.1))) h3
  exact inner_self_eq_zero.mp (hg.trans (h5.trans (h2.symm.trans (h4.symm.trans h1))))

theorem zero_perp (P : D.SourceCore →ₗ[ℝ] D.TargetCore) (f : Core0) (g : D.SourceCore)
    (hz : g = 0) (hg : ∀ s, inner ℝ ((SS) g) ((SS) s) =
      inner ℝ ((TS) ((Q₀) f)) ((TS) (P s))) : orthogonalTo D P ((Q₀) f) := by
  intro s
  rw [← hg s,hz,map_zero,inner_zero_left]

#print axioms orthogonalTo
#print axioms subtract_scalar
#print axioms gradient_perp
#print axioms zero_perp
end Knot036.Coh
end
