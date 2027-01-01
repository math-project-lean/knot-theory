import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
import SmoothPrimitive036
import AxisTranslation036
import VerticalAxis036
import SliceFrame036
import ConeDegree036
import Stokes22036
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


open SC01 Manifold
open scoped Manifold
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M] {k : ℕ}
local notation "eu" => 𝓘(ℝ,Plane)

variable [IsManifold (eu) ∞ M]
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {N : Type v} [TopologicalSpace N] [ChartedSpace Plane N] [IsManifold (eu) ∞ N]
theorem pb_pair22 (a b : NForm N 2) {f : M → N} (hf : ContMDiff (eu) (eu) ∞ f) :
    pb hf 4 (pair22 a b) = pair22 (pb hf 2 a) (pb hf 2 b) := by
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change SC03.complexWedge₂₂ ((conjugate a).val (f p)) (b.val (f p))
    ((mfderiv (eu) (eu) f p) ∘ v) =
    SC03.complexWedge₂₂ ((conjugate (pb hf 2 a)).val p) ((pb hf 2 b).val p) v
  rw [SC03.complexWedge₂₂_apply, SC03.complexWedge₂₂_apply]
  have h (w : NForm N 2) (u t : TangentSpace (eu) p) :
      (pb hf 2 w).val p ![u,t] =
        w.val (f p) ![mfderiv (eu) (eu) f p u,mfderiv (eu) (eu) f p t] := by
    change w.val (f p) ((mfderiv (eu) (eu) f p) ∘ ![u,t]) = _
    apply congrArg
    funext i
    fin_cases i <;> rfl
  simp only [conj_at,h,comp_apply]

#print axioms pb_pair22
end Knot036.Tail
end
