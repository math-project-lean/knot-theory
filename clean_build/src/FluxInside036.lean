import MixedJoint036
import FluxAway036
import MarchDiff036
import ExteriorAnti036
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
local notation "tr" => 𝓘(ℝ,ℝ)

open P037MetricGluing
variable {ι : Type w} (C : ι → Patch M) (ρ : ι → Plane → ℝ) (R : ι → Plane → Frame4)
variable (e : PartialDiffeomorph (𝓘(ℝ,V).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Plane) (Y × ℝ) M ∞) (r : M → ℝ)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

variable [CompactSpace Y]
theorem flux_inside (h : collared e γ r) (hs : straight_end C R e)
    (hb : energy_book C ρ R) (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H)
    (he : ∀ p, 0 < r p → H p = r p) (K : Set M) (q : ℝ) (hq : guard r H K q)
    (a : NForm M 1) (ha : exterior_solution C R μ K a)
    (w η : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hη : ∀ t, HasDerivAt η (w t) t)
    (hw' : ContMDiff (eu) (tr) ∞ (w ∘ H)) (hη' : ContMDiff (eu) (tr) ∞ (η ∘ H))
    (s t : ℝ) (hs' : 0 ≤ s) (ht' : 0 ≤ t) (p : M) (hp : p ∈ stripBand r q) :
    let F := mixed C R e r h a (w ∘ H)
    let A := moved e r h s a
    let B := moved e r h t a
    let X := pulseForm e r h a s
    let Y' := pulseForm e r h a t
    HasDerivAt (fun u => F (s+u) (t-u) p)
      (flux C ρ R hw' hη' A B X p - flux C ρ R hw' hη' B A Y' p) 0 := by
  obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ hb.1 p
  intro F A B X Y'
  let p := (C i).symm z
  have hp' : 0 < r p := hq.1.trans_le hp.1
  have h1 (b : ℝ) (hb : 0 ≤ b) : walk e γ b p ∉ K := by
    apply hq.2.2
    rw [walk_height e r h b p hp' (by linarith)]
    exact le_add_of_le_of_nonneg hp.1 hb
  have hx := pulse_axis C R e r h hs H he a i z hz hp' s (by change 0 < r p + s; linarith)
  have hy := pulse_axis C R e r h hs H he a i z hz hp' t (by change 0 < r p + t; linarith)
  have hA := exterior_anti C ρ R e r μ h hs hb K a ha s i z hz hp'
    (by change 0 < r p+s; linarith) (h1 s hs')
  have hB := exterior_anti C ρ R e r μ h hs hb K a ha t i z hz hp'
    (by change 0 < r p+t; linarith) (h1 t ht')
  have hd := march_diff C ρ R hb H hH w η hw hη hw' hη' A B X Y' i z hz hx hy hA hB
  let b := fun j u => row C R (moved e r h u a) i z j
  have hs1 (j : Fin 4) : HasDerivAt (b j) (march C R H A X i z j) (s+0) := by
    rw [add_zero]
    exact row_flux C R e r h hs H he a i z hz hp' s (by change 0 < r p+s; linarith) j
  have ht1 (j : Fin 4) : HasDerivAt (b j) (march C R H B Y' i z j) (t-0) := by
    rw [sub_zero]
    exact row_flux C R e r h hs H he a i z hz hp' t (by change 0 < r p+t; linarith) j
  have hr := tilt_rows_deriv b b _ _ s t 0 (w (H p)) hs1 ht1
  rw [← hd]
  have hF (u : ℝ) : F (s+u) (t-u) p =
      w (H p) * ∑ j, inner ℝ (b j (s+u)) (b j (t-u)) :=
    congrArg (fun v => w (H p) * v) (field_pair_chart C ρ R hb _ _ i z hz)
  simp only [add_zero,sub_zero] at hr
  rw [funext hF]
  exact hr
#print axioms flux_inside
end Knot036.Tail
end
