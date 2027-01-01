import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ClosedOuterWindow
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02ActualCollarSlabCutoff
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open GC01 SC01 SC07 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time) (hp : 0 < r)
include hp in
theorem actualBoundary_subset_closedCore : Bc ⊆ outerSlabF x d n hn A r := by
  intro b hb
  exact ⟨(b,0),⟨hb,le_rfl,(by linarith : (0 : ℝ) ≤ r/2)⟩,A.initial b hb⟩
include hr hp in
theorem originalGlobalCutoff :
    letI := capFilledChartedSpace x d n hn
    ∃ ζ : Fc → ℝ, ContMDiff (𝓡∂ 4) 𝓘(ℝ,ℝ) ∞ ζ ∧
      (∀ᶠ p in nhdsSet (outerSlabF x d n hn A r), ζ p = 1) ∧
      (∀ᶠ p in nhdsSet (physicalWindowSet x d n hn A r)ᶜ, ζ p = 0) ∧
      (∀ᶠ p in nhdsSet Bc, ζ p = 1) ∧ ∀ p, ζ p ∈ Icc 0 1 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  have hU := physicalWindowSet_open x d n hn A r
  have hC := (outerSlabF_compact x d n hn A hr hp).isClosed
  have hdis : Disjoint (physicalWindowSet x d n hn A r)ᶜ (outerSlabF x d n hn A r) :=
    disjoint_left.mpr (fun p hpc hpC => hpc (outerSlabF_inside_open x d n hn A hr hp hpC))
  obtain ⟨ζ,h₀,h₁,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n:=⊤)
    (𝓡∂ 4) hU.isClosed_compl hC hdis
  exact ⟨ζ,ζ.contMDiff,h₁,h₀,h₁.filter_mono (nhdsSet_mono (actualBoundary_subset_closedCore x d n hn A hp)),hb⟩
#print axioms originalGlobalCutoff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
