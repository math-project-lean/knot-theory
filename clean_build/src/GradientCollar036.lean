import BasicShell036
import RecoverMass036
import FrameAxis036
import K036IncomingMassChart
import CylinderTargetInverse
import StripBound036
import RightBackEnergy
import CapClosedSquare
import CompactDivergence036
import LocalGreen036
import InteriorClip036
import Coeval036
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036
import ColourPrimitive036
import NormalAxis036
import PoleSign036
import TwoDisks036
import EntryPull036
import ExitPull036
import ColumnPair036
import ColourSquares036
import PrimalPolar036
import CarryForm036
import ExitPost036
import DualGradient036
import FieldTests036
import BlocksMultiply036
import StokesDefect036
import EntryFlatPatch036
import ExitFlatPatch036
import WeakClosedCap036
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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ,V)
local notation "tr" => 𝓘(ℝ,ℝ)
local notation "yvP" => (yv).prod (tr)

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)

theorem gradient_collar (h : collared e γ r) (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p)
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) (hp : 0 < r ((C i).symm z)) (j : Fin 4) :
    gradient C R H i z j =
      (vel (eu) (yvP) e.symm ((C i).symm z)
        (vel (eu) (eu) (C i).symm z (frameVector (R i z) j))).2 := by
  have hi := (C i).symm.mdifferentiableAt (by simp) hz
  have hh := e.symm.mdifferentiableAt (by simp) (collar_target e r h _ hp).1
  let f := (e.symm : M → Y × ℝ) ∘ ((C i).symm : Plane → M)
  have ha : (fun x => H ((C i).symm x)) =ᶠ[𝓝 z] Prod.snd ∘ f := by
    have hh' : ContinuousAt (r ∘ (C i).symm) z := h.2.2.1.continuousAt.comp hi.continuousAt
    filter_upwards [hh'.eventually (lt_mem_nhds hp)] with y hy
    exact (he _ hy).trans (collar_target e r h _ hy).2.symm
  have hf : MDifferentiableAt (eu) (yvP) f z := hh.comp z hi
  have Hs : MDifferentiableAt (yvP) (tr) Prod.snd (f z) := mdifferentiableAt_snd
  have hc := vel_comp (eu) (yvP) (tr) (f:=f) (x:=z) Hs hf
  have h2 : vel (yvP) (tr) Prod.snd (f z) = ContinuousLinearMap.snd ℝ V ℝ := mfderiv_snd
  have ht : vel (eu) (yvP) f z = (vel (eu) (yvP) e.symm ((C i).symm z)).comp
      (vel (eu) (eu) (C i).symm z) :=
    vel_comp (eu) (eu) (yvP) (f:=((C i).symm : Plane → M)) (x:=z) hh hi
  rw [h2,ht,vel_space] at hc
  exact DFunLike.congr_fun (ha.fderiv_eq.trans hc) (frameVector (R i z) j)

#print axioms gradient_collar
end Knot036.Tail
end
