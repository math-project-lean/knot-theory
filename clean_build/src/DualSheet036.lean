import WeakClosedCap036
import LocalSheet036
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

variable [IsManifold (eu) ∞ M] {ι : Type v}
variable (C : ι → Patch M) (ρ : ι → Plane → ℝ)

variable (R : ι → Plane → Frame4)

variable [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [Measure.IsOpenPosMeasure μ]

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
local notation "TT" => W × NativeAlternating 4 2 W

theorem two_forms (h : energy_book C ρ R) (b : ι → Plane → TT)
    (hs : dual_data C ρ R b) (L : W →L[ℝ] ℂ) (a : NForm M 2)
    (ha : chart_field C a (fun i z => view2 L (b i z).2)) :
    polar C R a 1 ∧ ((∀ i z, z ∈ (C i).target → (b i z).1 = 0) → dForm a = 0) := by
  constructor
  · intro i z hz k
    obtain ⟨hsm,Γ,H,P,T,d,hb,he⟩ := hs i
    unfold blocks
    rw [ha i z hz,one_smul]
    exact dual_polar d L z hz (b i z).2 (hb z hz) k
  intro h0
  refine Subtype.ext (coord_ext C h.1.1 (fun i z hz => ?_))
  obtain ⟨hsm,Γ,H,P,T,d,hb,he⟩ := hs i
  rw [field_read_d C a _ ha i z hz]
  exact (dual_closed d (b i) hsm hb (h0 i) he L z hz).trans
    (ContinuousAlternatingMap.ext fun _ => rfl)

theorem chart_field_zero (s : ι → Plane → PE k) (a : NForm M k) (ha : chart_field C a s)
    (h : a = 0) (i : ι) (z : Plane) (hz : z ∈ (C i).target) : s i z = 0 := by
  rw [← ha i z hz,h]
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem chart_signal (b : ι → Plane → TT) (L : W →L[ℝ] ℂ) (a : NForm M 0)
    (ha : chart_field C a (fun i z => view0 L (b i z).1))
    (i : ι) (z : Plane) (hz : z ∈ (C i).target) :
    signal a ((C i).symm z) = L (b i z).1 := by
  have he := ha i z hz
  rw [signal_at] at he
  exact congrArg (fun u : PE 0 => u 0) he

#print axioms two_forms
#print axioms chart_field_zero
#print axioms chart_signal
end Knot036.Tail
end
