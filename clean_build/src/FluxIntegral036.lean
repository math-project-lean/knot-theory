import MovedWeak036
import MarchFlux036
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
theorem flux_integral (h : collared e γ r) (hs : straight_end C R e)
    (hb : energy_book C ρ R) (hv : volume_charts C ρ μ) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (q s : ℝ) (hq : 0 < q-2) (hs' : 0 ≤ s) (a : NForm M 1) (ha : weak_div C R μ a)
    {w η : M → ℝ} (hw : ContMDiff (eu) (tr) ∞ w) (hη : ContMDiff (eu) (tr) ∞ η)
    (hη' : ∀ p, q+2 ≤ r p → η p = 0)
    (A : NForm M 1) (X : NForm M 0) (hx : supportF (scale_form hw X) ⊆ stripBand r q) :
    Integrable (flux C ρ R hw hη A (moved e r h s a) X) μ ∧
    (∫ p, flux C ρ R hw hη A (moved e r h s a) X p ∂μ) = 0 := by
  let b := moved e r h s a
  let V := scale_form hη b
  let U := scale_form hw X
  have hu : IsCompact (supportF (dForm U)) :=
    (strip_compact r h.2.2.1 hk q).of_isClosed_subset isClosed_closure ((d_support U).trans hx)
  have hv' : IsCompact (supportF V) := by
    apply (hk (q+2)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (isClosed_le h.2.2.1 continuous_const)
    intro p hp
    exact le_of_not_gt fun hgt => hp (by unfold V; rw [scale_form_val,hη' p hgt.le]; exact ContinuousAlternatingMap.ext (fun _ => zero_smul ℝ _))
  have hvd := hv'.of_isClosed_subset isClosed_closure (d_support V)
  have hf := field_int C ρ R μ hb (dForm U) b hu
  have hg := cross_int C ρ hb.1 μ (dForm V) (dForm A) hvd
  have h1 : (∫ p, field_pair C R (dForm U) b p ∂μ) = 0 :=
    moved_weak C ρ R e r μ h hs hb hv hk q s hq hs' a ha _ hx
  have h2 : (∫ p, cross C ρ (dForm V) (dForm A) p ∂μ) = 0 :=
    stokes22 C ρ hb.1 μ hv V _ hv' (dForm_twice A)
  refine ⟨hf.sub hg,?_⟩
  exact (integral_sub hf hg).trans (by rw [h1,h2,sub_zero])
#print axioms flux_integral
end Knot036.Tail
end
