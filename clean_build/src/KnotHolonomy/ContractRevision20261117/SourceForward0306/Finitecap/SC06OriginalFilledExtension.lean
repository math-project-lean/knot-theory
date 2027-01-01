import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06TotalizedOpenMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06WeightedSectionReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06GlobalOriginalCutoff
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
open GC01 SC01 SC05 SC07 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "JF" => 𝓡∂ 4
local notation "OB" => OmegaB x d n hn
local notation "OF" => OmegaF x d n hn
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time) (hp : 0 < r)
local notation "Uwin" => filledWindowOpen x d n hn A r
local notation "projB" => filledProjection x d n hn A (r:=r)
include hr hp in
theorem originalFilledSection_exists :
    ∃ E : ∀ k, OB k →ₗ[ℂ] OF k, ∀ k,
      (tangentialTrace x d n hn k).comp (E k) = LinearMap.id := by
  classical
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  by_cases hB : Nonempty Bc
  · let b₀ : Bc := Classical.choice hB
    let f : Fc → Bc := totalizeOpen Uwin projB b₀
    have hf : ContMDiffOn JF IB ∞ f Uwin := totalizeOpen_local IB JF Uwin projB b₀
      (filledProjection_smooth x d n hn A)
    obtain ⟨w,hw,_,hzero,hone,_⟩ := originalGlobalCutoff x d n hn A hr hp
    have hZ : ∀ y ∉ Uwin, ∀ᶠ v in 𝓝 y, w v = 0 := by
      intro y hy
      exact hzero.filter_mono (nhds_le_nhdsSet (show y ∈ (physicalWindowSet x d n hn A r)ᶜ from hy))
    have hOne (b : Bc) : w b.val = 1 := (hone.filter_mono (nhds_le_nhdsSet b.property)).self_of_nhds
    have hi (b : Bc) : b.val ∈ Uwin := physicalWindowSet_containsBoundary x d n hn A hp b.property
    have hre (b : Bc) : f b.val = b :=
      (totalizeOpen_value Uwin projB b₀ ⟨b.val,hi b⟩).trans (filledProjection_at_section x d n hn A hp b)
    refine ⟨weightedNative IB JF Uwin f hf w hw hZ,fun k => ?_⟩
    exact weightedSection_identity IB JF Uwin f hf w hw hZ (Subtype.val : Bc → Fc)
      (actualBoundary_inclusion_smooth x d n hn) hi hre hOne k
  · refine ⟨fun _ => 0,?_⟩
    intro k; ext a : 1
    apply Subtype.ext; funext b; exact (hB ⟨b⟩).elim
#print axioms originalFilledSection_exists
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
