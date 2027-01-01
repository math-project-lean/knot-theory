import CoreCuts036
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

theorem core_flow (r : M → ℝ) (h : core_cuts C ρ R μ r)
    (a : NForm M 1) (b : NForm M 2)
    (hw : weak_div C R μ a) (ha : polar C R (b-dForm a) (-1))
    (hc : IsCompact (supportF b)) (hd : dForm b = 0)
    (hp : b ≠ 0 → 0 < ∫ p, cross C ρ b b p ∂μ)
    (he : dForm a = 0 → ∃ u : NForm M 0, dForm u = a)
    (hL : linear_mass C R μ r a ∧ slab_bound C R μ r a) : a = 0 ∧ b = 0 := by
  have hn : 0 ≤ ∫ p, cross C ρ b b p ∂μ := by
    by_cases h0 : b = 0
    · subst b
      apply integral_nonneg
      apply cross_nonneg C ρ R h.1
      intro i z hz j
      simp [blocks,coord,face,components]
    exact (hp h0).le
  obtain ⟨hi,hb⟩ := linear_defect C ρ R μ h.1 h.2.1 r h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 a b
    hL.1 hc hd ha hn
  have hb0 : b = 0 := by
    by_contra hN
    exact (hp hN).ne hi.symm
  exact ⟨quiet_core_one C ρ R μ r h a hw hL.2 (he (hb.trans hb0)),hb0⟩

theorem zero_support : supportF (0 : NForm M k) = ∅ := by
  change closure {p : M | (0 : NRaw M k) p ≠ 0} = ∅
  simp

#print axioms core_flow
#print axioms zero_support
end Knot036.Tail
end
