import CylinderData036
import CarryForm036
import WalkCross036
import QuietForms036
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

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

variable [CompactSpace Y]
theorem exterior_anti (h : collared e γ r) (hs : straight_end C R e)
    (hb : energy_book C ρ R) (K : Set M) (a : NForm M 1)
    (ha : exterior_solution C R μ K a) (s : ℝ) (i : ι) (z : Plane) (hz : z ∈ (C i).target)
    (hp : 0 < r ((C i).symm z)) (ht : 0 < r ((C i).symm z)+s)
    (hx : walk e γ s ((C i).symm z) ∉ K) :
    ∀ k, blocks C R (dForm (moved e r h s a)) i z (complementaryPair k) =
      (-1:ℝ) • blocks C R (dForm (moved e r h s a)) i z k := by
  obtain ⟨_,b,hb',hp'⟩ := ha
  have h1 := moved_anti C ρ R e r h hs hb s _ hp' i z hz hp ht
  have hv : b.val (walk e γ s ((C i).symm z)) = 0 := zero_outside b (fun hy => hx (hb' hy))
  have hd : dForm (moved e r h s a) = moved e r h s (dForm a) := pb_d a _
  have he : blocks C R (moved e r h s (b - dForm a)) i z =
      -(blocks C R (dForm (moved e r h s a)) i z) := by
    rw [hd]
    have hh := blocks_zero C R (moved e r h s b) i z (pb_zero_at b (walk_smooth e r h s) hv)
    funext l
    change blocks C R (moved e r h s b) i z l - blocks C R (moved e r h s (dForm a)) i z l =
      -(blocks C R (moved e r h s (dForm a)) i z l)
    rw [hh,Pi.zero_apply,zero_sub]
  rw [he] at h1
  intro l
  simpa only [Pi.neg_apply,smul_neg,neg_inj] using h1 l
#print axioms exterior_anti
end Knot036.Tail
end
