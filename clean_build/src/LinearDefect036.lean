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
import NegativeBand036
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

def linear_mass (r : M → ℝ) (a : NForm M 1) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ t → (∫ p in {x | r x ≤ t}, field_pair C R a a p ∂μ) ≤ A*t

theorem linear_defect (h : energy_book C ρ R) (hv : volume_charts C ρ μ)
    (r : M → ℝ) (hr : Continuous r) (hk : ∀ t, IsCompact {p | r p ≤ t})
    (hc : has_bands C R r) (a : NForm M 1) (b : NForm M 2)
    (hm : linear_mass C R μ r a) (hb : IsCompact (supportF b)) (hd : dForm b = 0)
    (ha : polar C R (b - dForm a) (-1))
    (hp : 0 ≤ ∫ p, cross C ρ b b p ∂μ) :
    (∫ p, cross C ρ b b p ∂μ) = 0 ∧ dForm a = b := by
  obtain ⟨A,hA,hM⟩ := hm
  obtain ⟨B,hB,hf⟩ := hc
  obtain ⟨T,hT⟩ := compact_radius r hr _ hb
  let m := fun p => -cross C ρ (b-dForm a) (b-dForm a) p
  have hmc : Continuous m := (top_read_cont C ρ h.1 (pair22 (b-dForm a) (b-dForm a))).neg
  have hm0 (p : M) : 0 ≤ m p := by
    obtain ⟨i,z,hz,rfl⟩ := chart_cases C ρ h.1 p
    unfold m
    rw [cross_anti C ρ R h _ ha _ _ hz,neg_neg]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∫ p, cross C ρ b b p ∂μ) = 0 ∧ ∀ p, m p = 0 := by
    apply dilute_far μ r m hr hk hmc hm0 _ hp (2*(4*B)*A) (by positivity) T
    intro t ht hTt
    obtain ⟨f,hfs,hfk,hfb⟩ := hf t t ht (by linarith)
    have hdk := cut_compact hfs hfk a
    obtain ⟨hi,he⟩ := stokes_defect C ρ R h μ hv (scale_form hfs a) b hdk hb hd
    rw [← he]
    exact linear_cut_bound μ r hr hk (field_pair C R a a) m _
      (field_cont C ρ R h a a) hmc (field_nonneg C ρ R h a) hm0 hi A (4*B) t hA
      (by positivity) ht (hM _ (by linarith))
      (negative_band C ρ R h r t B ht hB f hfs hfb a b ha (fun p hb => (hT p hb).trans hTt))
  exact ⟨he.1,(sub_eq_zero.mp (polar_zero C ρ R h _ (Or.inr ha)
    (fun p => neg_eq_zero.mp (he.2 p)))).symm⟩

#print axioms linear_mass
#print axioms linear_defect
end Knot036.Tail
end
