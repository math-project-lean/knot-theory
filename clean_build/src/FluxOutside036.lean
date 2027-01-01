import MixedJoint036
import FluxAway036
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
theorem flux_outside (hb : energy_book C ρ R) (H : M → ℝ) (hH : ContMDiff (eu) (tr) ∞ H)
    (w η : ℝ → ℝ) (hη : ∀ t, HasDerivAt η (w t) t)
    (hw' : ContMDiff (eu) (tr) ∞ (w ∘ H)) (hη' : ContMDiff (eu) (tr) ∞ (η ∘ H))
    (A B : NForm M 1) (X Y' : NForm M 0) (p : M) (hp : w (H p) = 0)
    (hx : p ∉ supportF (scale_form hw' X)) (hy : p ∉ supportF (scale_form hw' Y')) :
    flux C ρ R hw' hη' A B X p - flux C ρ R hw' hη' B A Y' p = 0 := by
  rw [flux_away C ρ R hb H hH w η hη hw' hη' A B X p hp hx,
    flux_away C ρ R hb H hH w η hη hw' hη' B A Y' p hp hy,
    cross_swap C ρ R hb (dForm B) (dForm A),sub_self]

theorem slide_zero {F : ℝ → ℝ → M → ℝ}
    (U : ℝ → ℝ → M → ℝ)
    (hu : ∀ s t, 0 < s → 0 < t → Integrable (U s t) μ ∧ (∫ p, U s t p ∂μ) = 0)
    (hd : ∀ s t, 0 < s → 0 < t → ∀ p,
      HasDerivAt (fun u => F (s+u) (t-u) p) (U s t p - U t s p) 0) :
    (∀ s t b : ℝ, 0 < s + b → 0 < t - b → ∀ p,
      HasDerivAt (fun u => F (s+u) (t-u) p) (slide F (s+b) (t-b) p) b) ∧
    (∀ s t, 0 < s → 0 < t → (∫ p, slide F s t p ∂μ) = 0) := by
  have he (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      slide F s t = fun p => U s t p - U t s p :=
    funext fun p => (hd s t hs ht p).deriv
  constructor
  · intro s t b hs ht p
    rw [he _ _ hs ht]
    exact slide_derivative (fun u v => F u v p) s t b _ (hd _ _ hs ht p)
  · intro s t hs ht
    rw [he s t hs ht,integral_sub (hu s t hs ht).1 (hu t s ht hs).1,(hu s t hs ht).2,
      (hu t s ht hs).2,sub_zero]
#print axioms flux_outside
#print axioms slide_zero
end Knot036.Tail
end
