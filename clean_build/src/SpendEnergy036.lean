import TruncatedSwing036
import TubeQuadratic036
import TubeFubini036
import CylinderData036
import SlabSame036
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
theorem spend_energy (h : collared e γ r) (hs : straight_end C R e)
    (hb : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (hk : ∀ t, IsCompact {p | r p ≤ t}) (f : M → ℝ) (hf : Continuous f)
    (hn : ∀ p, 0 ≤ f p) (hi : Integrable f μ) (b : NForm M 1)
    (hp : ∀ t : ℝ, 1 ≤ t → ∀ p, 1 ≤ r p → r p ≤ t →
      field_pair C R b b p ≤ 2 * field_pair C R b b (walk e γ (-(r p-1)) p) +
        16*t*(∫ s in Icc (0:ℝ) (r p - 1), f (walk e γ (-s) p))) :
    quadratic_mass C R μ r b := by
  obtain ⟨L,hL,hvol⟩ := tail_volume μ r h.2.2.1 hk (slab_same C ρ R e r μ h hs hb hv)
  have hm := field_cont C ρ R hb b b
  obtain ⟨B,hB⟩ := ((hk 1).image hm).bddAbove
  have hB' (p : M) (hp : r p ≤ 1) : field_pair C R b b p ≤ |B| :=
    (hB (mem_image_of_mem _ hp)).trans (le_abs_self B)
  let F := fun s p => f (walk e γ (-s) p)
  have hc : Continuous (fun p : ℝ × M => F p.1 p.2) :=
    hf.comp ((travel_smooth e r h).continuous.comp (continuous_snd.prodMk continuous_fst.neg))
  have ha : 0 ≤ ∫ p, f p ∂μ := integral_nonneg hn
  refine tube_quadratic μ r h.2.2.1 hk _ hm F hc L _ (2*|B|) 16 hL ha
    (by positivity) (by norm_num) hvol ?_ ?_
  · intro t ht
    refine (tube_fubini μ r h.2.2.1 hk F hc t _ ht ?_).2
    intro s hst
    have hks : IsCompact {x | 1+s ≤ r x ∧ r x ≤ t} :=
      (hk t).of_isClosed_subset ((isClosed_le continuous_const h.2.2.1).inter
        (isClosed_le h.2.2.1 continuous_const)) (fun _ hx => hx.2)
    have he := walk_integral C ρ R e r μ h hs hb hv (-s) _ hks (by
      rintro x ⟨hx,_⟩
      have hs0 := hst.1
      exact ⟨by linarith,by linarith⟩) f hf
    exact he.trans_le (setIntegral_le_integral hi (ae_of_all _ hn))
  · intro t ht p hpt
    by_cases h1 : 1 ≤ r p
    · have he : r (walk e γ (-(r p-1)) p) = 1 := by
        rw [walk_height e r h _ p (by linarith) (by linarith)]
        ring
      have hh := hB' _ he.le
      rw [truncated_swing (r p) t h1 hpt]
      exact (hp t ht p h1 hpt).trans (add_le_add_left (by linarith) _)
    · have hh := hB' p (le_of_not_ge h1)
      have h2 := truncated_nonneg (r p) t (fun s => F s p) (fun s => hn _)
      have h3 := mul_nonneg (show 0 ≤ 16*t by linarith) h2
      linarith [abs_nonneg B]
#print axioms spend_energy
end Knot036.Tail
end
