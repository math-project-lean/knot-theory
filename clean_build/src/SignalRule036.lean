import ScalarBound036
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
import SignalConstant036
import CutScalar036
import SignalBand036
import WeakGlobal036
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

def slab (r : M → ℝ) (t : ℝ) : Set M := {p | t ≤ r p ∧ r p ≤ t+1}

def slab_bound (r : M → ℝ) (a : NForm M 1) : Prop :=
  ∃ A : ℝ, ∀ t : ℝ, 1 ≤ t → (∫ p in slab r t, field_pair C R a a p ∂μ) ≤ A

def bounded_oscillation (r : M → ℝ) (a : NForm M 0) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 1 ≤ t → ∃ c : ℂ,
    (∫ p in slab r t, ‖signal a p - c‖ ^ 2 ∂μ) ≤
      L * ∫ p in slab r t, field_pair C R (dForm a) (dForm a) p ∂μ

theorem signal_rule (h : energy_book C ρ R)
    (r : M → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (hc : has_bands C R r) (a : NForm M 0) (hw : weak_div C R μ (dForm a)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t l : ℝ, 1 ≤ t → 0 < l → ∀ c : ℂ,
      (∫ p in {x | r x ≤ t}, field_pair C R (dForm a) (dForm a) p ∂μ) ≤
        (B/l^2) * (∫ p in {x | t ≤ r x ∧ r x ≤ t+l}, ‖signal a p-c‖^2 ∂μ) := by
  obtain ⟨B,hB,hf⟩ := hc
  refine ⟨B,hB,?_⟩
  intro t l ht hl c
  obtain ⟨f,hfs,hfk,hfb⟩ := hf t l ht hl
  have hfk' : HasCompactSupport (fun p => f p * f p) := by
    apply IsCompact.of_isClosed_subset hfk (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    exact fun p hp => subset_closure (show f p ≠ 0 from fun he =>
      hp (show f p * f p = 0 from by rw [he,zero_mul]))
  have htest : IsCompact (supportF (test_signal hfs a c)) :=
    cut_compact (hfs.mul hfs) hfk' _
  have hi := field_int C ρ R μ h _ (dForm a) (htest.of_isClosed_subset isClosed_closure
    (d_support (test_signal hfs a c)))
  exact scalar_bound μ r hr hk (fun p => ‖signal a p - c‖^2) _ _
    (((signal_cont C ρ h.1 a).sub continuous_const).norm.pow 2) (field_cont C ρ R h _ _)
    (fun _ => sq_nonneg _) (field_nonneg C ρ R h _) hi (hw _ htest)
    B t l hB ht hl (signal_band C ρ R h r t l B hl hB f hfs hfb a c)

theorem signal_mass_zero [PreconnectedSpace M] (h : energy_book C ρ R)
    (r : M → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (hc : has_bands C R r) (a : NForm M 0) (hw : weak_div C R μ (dForm a))
    (hi : Integrable (fun p => ‖signal a p‖^2) μ) (hu : μ univ = ⊤) : a = 0 := by
  obtain ⟨B,hB,he⟩ := signal_rule C ρ R μ h r hr hk hc a hw
  apply signal_l2_zero μ hu a _ hi
  apply field_zero C ρ R h
  apply scalar_l2 μ r _ hr hk (field_cont C ρ R h _ _) (field_nonneg C ρ R h _)
    _ ((signal_cont C ρ h.1 a).norm.pow 2) (fun _ => sq_nonneg _) hi B hB
  intro t ht
  have hh := he t t ht (by linarith) 0
  rw [show (fun p => ‖signal a p - 0‖^2) = (fun p => ‖signal a p‖^2)
    from funext (fun p => by rw [sub_zero])] at hh
  exact hh

theorem signal_slab_zero (h : energy_book C ρ R)
    (r : M → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (hc : has_bands C R r) (a : NForm M 0) (hw : weak_div C R μ (dForm a))
    (hb : slab_bound C R μ r (dForm a)) (ho : bounded_oscillation C R μ r a) :
    dForm a = 0 := by
  obtain ⟨B,hB,he⟩ := signal_rule C ρ R μ h r hr hk hc a hw
  obtain ⟨L,hL,hL'⟩ := ho
  apply field_zero C ρ R h
  apply slab_cut μ r _ hr hk (field_cont C ρ R h _ _)
    (field_nonneg C ρ R h _) (B*L) (by positivity) hb
  intro t ht
  obtain ⟨c,hc⟩ := hL' t ht
  have hsl := he t 1 ht zero_lt_one c
  rw [one_pow,div_one] at hsl
  exact hsl.trans ((mul_le_mul_of_nonneg_left hc hB).trans_eq (mul_assoc _ _ _).symm)

#print axioms slab
#print axioms slab_bound
#print axioms bounded_oscillation
#print axioms signal_rule
#print axioms signal_mass_zero
#print axioms signal_slab_zero
end Knot036.Tail
end
