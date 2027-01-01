import WalkIntegral036
import MovedPair036
import InfiniteTail036
import TailVolume036
import MidEnergy036
import WindowZone036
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

theorem slab_same (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (hv : volume_charts C ρ μ) (s : ℝ) (hs' : 0 ≤ s) :
    μ (slab r (1+s)) = μ (slab r 1) := by
  have hk := (window_zone e r h).2.2
  have him : walk e γ s '' slab r 1 = slab r (1+s) := by
    unfold slab
    rw [walk_band e r h _ _ _ (by norm_num) (by linarith),show (1:ℝ)+1+s=1+s+1 by ring]
  have he := walk_integral C ρ R e r μ h hs hb hv s _ hk
    (by rintro p ⟨h1,h2⟩; exact ⟨by linarith,by linarith⟩) (fun _ => 1) continuous_const
  have hk' := hk.image (walk_smooth e r h s).continuous
  rw [him] at hk' he
  simp only [setIntegral_const, smul_eq_mul, mul_one,Measure.real] at he
  exact ENNReal.toReal_eq_toReal_iff' hk'.measure_lt_top.ne hk.measure_lt_top.ne |>.mp he.symm

theorem shifted_core (h : collared e γ r) (hs : straight_end C R e) (hb : energy_book C ρ R)
    (hv : volume_charts C ρ μ) (a : NForm M 0) :
    core_oscillation C R μ r a := by
  obtain ⟨hk,hp,hl⟩ := window_zone e r h
  obtain ⟨L,hL,hi⟩ := mid_energy C ρ R μ hb hv r h.2.2.1 hk hp hl
  refine ⟨L,hL,?_⟩
  intro t ht
  obtain ⟨c,hc⟩ := hi (moved e r h (t-1) a)
  refine ⟨c,?_⟩
  have h1 : walk e γ (t-1) '' window_core r 1 = window_core r t := by
    unfold window_core
    rw [walk_band e r h _ _ _ (by norm_num) (by linarith),show (1:ℝ)+1/4+(t-1)=t+1/4 by ring,
      show (1:ℝ)+1/4+1/2+(t-1)=t+1/4+1/2 by ring]
  have h2 : walk e γ (t-1) '' slab r 1 = slab r t := by
    unfold slab
    rw [walk_band e r h _ _ _ (by norm_num) (by linarith),show (1:ℝ)+(t-1)=t by ring,
      show (1:ℝ)+1+(t-1)=t+1 by ring]
  have hh1 := walk_integral C ρ R e r μ h hs hb hv (t-1) _ hk
    (by rintro p ⟨hu,hv'⟩; exact ⟨by linarith,by linarith⟩)
    (fun p => ‖signal a p - c‖^2) (((signal_cont C ρ hb.1 a).sub continuous_const).norm.pow 2)
  have hh2 := walk_integral C ρ R e r μ h hs hb hv (t-1) _ hl
    (by rintro p ⟨hu,hv'⟩; exact ⟨by linarith,by linarith⟩)
    _ (field_cont C ρ R hb (dForm a) (dForm a))
  rw [h1] at hh1
  rw [h2] at hh2
  rw [← hh1,← hh2]
  have hd : dForm (moved e r h (t-1) a) = moved e r h (t-1) (dForm a) := pb_d a _
  rw [hd] at hc
  have he : (∫ p in slab r 1, field_pair C R (moved e r h (t-1) (dForm a))
      (moved e r h (t-1) (dForm a)) p ∂μ) =
      ∫ p in slab r 1, field_pair C R (dForm a) (dForm a) (walk e γ (t-1) p) ∂μ := by
    apply setIntegral_congr_fun hl.isClosed.measurableSet
    rintro p ⟨hu,hv'⟩
    exact moved_pair C ρ R e r h hs hb _ _ _ _ (by linarith) (by linarith)
  rw [he] at hc
  have he' (p : M) : signal (moved e r h (t-1) a) p = signal a (walk e γ (t-1) p) := by
    apply congrArg (a.val (walk e γ (t-1) p))
    funext j
    exact Fin.elim0 j
  simp only [he'] at hc
  exact hc
#print axioms slab_same
#print axioms shifted_core
end Knot036.Tail
end
