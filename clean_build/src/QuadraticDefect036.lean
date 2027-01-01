import TwoCutBounds036
import DiluteFar036
import OutgoingRetainedCross
import ComplexCapping036
import MapEvaluation036
import NativeComparison036
import FullGreen036
import BoxInteger036
import BoxEvaluation036
import BoxCenter036
import PositiveBox036
import ScalarCohomology036
import PairMaps036
import PositiveSheet036
import PositiveBand036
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

def quadratic_mass (r : M → ℝ) (a : NForm M 1) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ t → (∫ p in {x | r x ≤ t}, field_pair C R a a p ∂μ) ≤ A*t^2

theorem quadratic_defect (h : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (r : M → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (hc : has_bands C R r) (a : NForm M 1)
    (hm : quadratic_mass C R μ r a) (ha : polar C R (dForm a) 1)
    (hi : Integrable (cross C ρ (dForm a) (dForm a)) μ) :
    dForm a = 0 := by
  obtain ⟨A,hA,hM⟩ := hm
  obtain ⟨B,hB,hf⟩ := hc
  let m := cross C ρ (dForm a) (dForm a)
  have hmc : Continuous m := top_read_cont C ρ h.1 (pair22 (dForm a) (dForm a))
  have hm0 := cross_nonneg C ρ R h _ ha
  apply polar_zero C ρ R h _ (Or.inl ha)
  apply dilute_pair μ r m hr hk hmc hm0 hi (4*B*A)
  intro t ht ε hε
  obtain ⟨f,hfs,hfk,hfb⟩ := hf t t ht (by linarith)
  have hdk := cut_compact hfs hfk a
  have hdd := hdk.of_isClosed_subset isClosed_closure (d_support (scale_form hfs a))
  have hq := cross_int C ρ h.1 μ _ (dForm a) hdd
  have he := stokes22 C ρ h.1 μ hv _ (dForm a) hdk (dForm_twice a)
  exact quadratic_cut_bound μ r hr hk (field_pair C R a a) m _
    (field_cont C ρ R h a a) hmc (field_nonneg C ρ R h a) hm0 hq hi he A B t hA hB
    ht (hM _ (by linarith)) ε hε (positive_band C ρ R h r t B ht hB f hfs hfb a ha ε hε)

#print axioms quadratic_mass
#print axioms quadratic_defect
end Knot036.Tail
end
