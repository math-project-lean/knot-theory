import FluxIntegral036
import FluxOutside036
import FluxInside036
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
theorem mixed_slide (h : collared e γ r) (hs : straight_end C R e)
    (hb : energy_book C ρ R) (hv : volume_charts C ρ μ) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H) (he : ∀ p, 0 < r p → H p = r p)
    (K : Set M) (q : ℝ) (hq : guard r H K q)
    (a : NForm M 1) (ha : exterior_solution C R μ K a)
    (w η : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (hη : ∀ t, HasDerivAt η (w t) t)
    (hw' : ContMDiff (eu) (tr) ∞ (w ∘ H)) (hη' : ContMDiff (eu) (tr) ∞ (η ∘ H))
    (hw0 : ∀ p, p ∉ stripBand r q → w (H p) = 0)
    (hwK : ∀ X : NForm M 0, supportF (scale_form hw' X) ⊆ stripBand r q)
    (hη0 : ∀ p, q+2 ≤ r p → η (H p) = 0) :
    let F := mixed C R e r h a (w ∘ H)
    (∀ s t b : ℝ, 0 < s + b → 0 < t - b → ∀ p,
      HasDerivAt (fun u => F (s+u) (t-u) p) (slide F (s+b) (t-b) p) b) ∧
    (∀ s t, 0 < s → 0 < t → (∫ p, slide F s t p ∂μ) = 0) := by
  intro F
  let U := fun s t => flux C ρ R hw' hη' (moved e r h s a) (moved e r h t a) (pulseForm e r h a s)
  refine slide_zero μ (F:=F) U ?_ ?_
  · intro s t _ ht
    exact flux_integral C ρ R e r μ h hs hb hv hk q t hq.1 ht.le a ha.1 hw' hη' hη0
      (moved e r h s a) (pulseForm e r h a s) (hwK _)
  · intro s t hs' ht' p
    by_cases hp : p ∈ stripBand r q
    · exact flux_inside C ρ R e r μ h hs hb H hH he K q hq a ha w η hw hη hw' hη'
        s t hs'.le ht'.le p hp
    · have hd : U s t p - U t s p = 0 :=
        flux_outside C ρ R hb H hH w η hη hw' hη' _ _ _ _ p (hw0 p hp)
          (fun hg => hp (hwK _ hg)) (fun hg => hp (hwK _ hg))
      have H0 : (fun u => F (s+u) (t-u) p) = fun _ => 0 :=
        funext fun u => mixed_zero C R e r h a _ _ _ p (hw0 p hp)
      rw [hd,H0]
      exact hasDerivAt_const 0 0
#print axioms mixed_slide
end Knot036.Tail
end
