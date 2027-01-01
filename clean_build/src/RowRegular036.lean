import PulseBase036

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
local notation "eu" => 𝓘(ℝ, Plane)

variable [IsManifold (eu) ∞ M]
local notation "PS" => (Plane × ℝ)
local notation "euS" => 𝓘(ℝ, Plane × ℝ)
local notation "piH" => (eu).prod 𝓘(ℝ, ℝ)
local notation "PSC" n:arg => ((Plane × ℝ) [⋀^Fin n]→L[ℝ] ℂ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace V Y] {γ : ℝ}
local notation "yv" => 𝓘(ℝ, V)
local notation "tr" => 𝓘(ℝ, ℝ)
local notation "yvP" => (yv).prod (tr)
local notation "Dr" => PartialDiffeomorph (yvP) (eu) (Y × ℝ) M ∞

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ, V).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Plane) (Y × ℝ) M ∞)
    (r : M → ℝ)
local notation "metricV" => (V →L[ℝ] V →L[ℝ] ℝ)
variable [CompactSpace Y] [T2Space M]

/-- A frame component of the transported one-form is jointly smooth in
the chart coordinate and the transport time. -/
theorem row_regular (h : collared e γ r) (hb : energy_book C ρ R)
    (a : NForm M 1) (i : ι) (z : Plane) (hz : z ∈ (C i).target) (s : ℝ) (j : Fin 4) :
    ContDiffAt ℝ ∞
      (fun q : Plane × ℝ =>
        coord (C i) (moved e r h q.2 a).val q.1 ![frameVector (R i q.1) j]) (z, s) := by
  let b : PS → PSC 1 := side (sweep (travel e γ) (C i).symm) a.val
  let u (q : PS) : PS := (frameVector (R i q.1) j, 0)
  have hSide : ContDiffAt ℝ ∞ b (z, s) := side_patch e r h (C i) a (z, s) hz
  have hFrame : ContDiffAt ℝ ∞ (fun q : PS => frameMap (R i) q.1) (z, s) :=
    ((hb.2.1 i).contDiffAt ((C i).open_target.mem_nhds hz)).comp (f:=Prod.fst) (g:=frameMap (R i)) (z, s) contDiffAt_fst
  have hSlot : ContDiffAt ℝ ∞ u (z, s) :=
    (hFrame.clm_apply (contDiffAt_const (c := unit j))).prodMk contDiffAt_const
  let E := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := PS) (F := ℂ) (0 : Fin 1)
  let J : PSC 1 →L[ℝ] PS →L[ℝ] ℂ := E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hLine : ContDiffAt ℝ ∞ (fun q => J (b q)) (z, s) :=
    J.contDiff.contDiffAt.comp (z, s) hSide
  have hEval : ContDiffAt ℝ ∞ (fun q => J (b q) (u q)) (z, s) :=
    hLine.clm_apply hSlot
  have hRead (c : PSC 1) (v : PS) : J c v = c ![v] :=
    congrArg (fun d : PSC 1 => d ![v]) (E.apply_symm_apply c)
  apply hEval.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually ((C i).open_target.mem_nhds hz)] with q hq
  rw [hRead]
  exact (moving_slot e r h (C i) a q.1 hq q.2 (frameVector (R i q.1) j))

#print axioms row_regular

end Knot036.Tail
