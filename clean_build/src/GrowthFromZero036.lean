import FourSwing036
import DiagonalZero036
import TemporalZero036
import MovingBound036
import ColourMass036
import SpendEnergy036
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
variable [PreconnectedSpace Y]
theorem growth_from_zero (h : collared e γ r) (hs : straight_end C R e)
    (hb : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (hk : ∀ t, IsCompact {p | r p ≤ t}) (H : M → ℝ) (he : ∀ p, 0 < r p → H p = r p)
    (b : NForm M 1) (h0 : temporal_zero e γ r b)
    (ha : polar C R (dForm b) 1) (hi : Integrable (cross C ρ (dForm b) (dForm b)) μ) :
    quadratic_mass C R μ r b := by
  have hf : Continuous (cross C ρ (dForm b) (dForm b)) := top_read_cont C ρ hb.1 _
  apply spend_energy C ρ R e r μ h hs hb hv hk _ hf (cross_nonneg C ρ R hb _ ha) hi b
  intro t ht p hp hpt
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ hb.1 p
  let p := (C i).symm z
  let u := r p - 1
  let w := frameVector (R i z)
  let A := fun s => cross C ρ (dForm b) (dForm b) (walk e γ (-s) p)
  let B := fun j s => coord (C i) (moved e r h (-s) b).val z ![w j]
  let V' := fun j s => -(side (sweep (travel e γ) (C i).symm) (dForm b).val (z,-s) ![(0,1),(w j,0)])
  have h1 : 1 ≤ r p := hp
  have h2 : r p ≤ t := hpt
  have h3 : 0 < r p := by linarith
  have hA : Continuous A := hf.comp ((travel_smooth e r h).continuous.comp
    (continuous_const.prodMk continuous_id.neg))
  have hh := four_swing u t (by unfold u; linarith) (by unfold u; linarith) B V' A
    (fun j => (moving_cont e r h (C i) _ z hz _).continuousOn) hA.continuousOn
    (fun j s hst => moving_zero_deriv e r h b h0 (C i) z hz h3 s (by
      have hu : s ≤ r p - 1 := hst.2
      change 0 < r p + -s
      linarith) _) (fun j s hst => by
        have hu : s ≤ r p - 1 := hst.2
        unfold V'
        rw [norm_neg]
        exact moving_bound C ρ R e r h hs hb H he _ ha i z hz h3 (-s)
          (by change 0 < r p + -s; linarith) j)
  have hB (s : ℝ) (ht : 0 < r p + -s) : (∑ j, ‖B j s‖^2) =
        field_pair C R b b (walk e γ (-s) p) :=
    moving_four C ρ R e r h hs hb b i z hz h3 _ ht
  rw [hB 0 (by linarith),neg_zero,walk_zero e r h p h3,hB u (by unfold u; linarith)] at hh
  exact hh
#print axioms growth_from_zero
end Knot036.Tail
end
