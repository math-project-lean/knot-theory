import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06TotalizedOpenMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06WeightedSectionReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06WeightOneReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08BoundaryLiftDerivativeSupport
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
theorem subwindow_into_core (y : filledWindowOpen x d n hn A (r/2)) :
    y.val ∈ outerSlabF x d n hn A r := by
  obtain ⟨p,⟨q,hq,rfl⟩,hv⟩ := y.property
  exact ⟨q.val,⟨q.property.1,q.property.2.1,le_of_lt hq⟩,(A.readback q).symm.trans hv⟩
include hr hp in
theorem filledSection_with_original_inner_readback :
    ∃ E : ∀ k, OB k →ₗ[ℂ] OF k,
      (∀ k, (tangentialTrace x d n hn k).comp (E k) = LinearMap.id) ∧
      ∀ k (β : OB k), SC08.fillRestrictOpen x d n hn (filledWindowOpen x d n hn A (r/2)) k (E k β) =
        SC08.BprojectPullback x d n hn A (r/2) k β := by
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
    obtain ⟨w,hw,hcore,hzero,hone,_⟩ := originalGlobalCutoff x d n hn A hr hp
    have hZ : ∀ y ∉ Uwin, ∀ᶠ v in 𝓝 y, w v = 0 := by
      intro y hy
      exact hzero.filter_mono (nhds_le_nhdsSet (show y ∈ (physicalWindowSet x d n hn A r)ᶜ from hy))
    have hOne (b : Bc) : w b.val = 1 := (hone.filter_mono (nhds_le_nhdsSet b.property)).self_of_nhds
    have hi (b : Bc) : b.val ∈ Uwin := physicalWindowSet_containsBoundary x d n hn A hp b.property
    have hre (b : Bc) : f b.val = b :=
      (totalizeOpen_value Uwin projB b₀ ⟨b.val,hi b⟩).trans (filledProjection_at_section x d n hn A hp b)
    refine ⟨weightedNative IB JF Uwin f hf w hw hZ,?_,?_⟩
    · intro k
      exact weightedSection_identity IB JF Uwin f hf w hw hZ (Subtype.val : Bc → Fc)
        (actualBoundary_inclusion_smooth x d n hn) hi hre hOne k
    · intro k β
      let V := filledWindowOpen x d n hn A (r/2)
      have hsub (v : V) : v.val ∈ Uwin :=
        outerSlabF_inside_open x d n hn A hr hp (subwindow_into_core x d n hn A v)
      have hOneV (v : V) : w v.val = 1 :=
        (hcore.filter_mono (nhds_le_nhdsSet (subwindow_into_core x d n hn A v))).self_of_nhds
      have hg (v : V) : f v.val = filledProjection x d n hn A v :=
        (totalizeOpen_value Uwin projB b₀ ⟨v.val,hsub v⟩).trans (Subtype.ext rfl)
      have e := weightedNative_agrees_on_one IB JF Uwin f hf w hw hZ JF (Subtype.val : V → Fc)
        (contMDiff_subtype_val (n:=∞) (U:=V)) hsub (filledProjection x d n hn A (r:=r/2))
        (filledProjection_smooth x d n hn A) hg hOneV k
      exact LinearMap.congr_fun e β
  · refine ⟨fun _ => 0,?_,?_⟩
    · intro k; ext a : 1
      apply Subtype.ext; funext b; exact (hB ⟨b⟩).elim
    · intro k β
      have hz : β = 0 := by apply Subtype.ext; funext b; exact (hB ⟨b⟩).elim
      rw [hz,map_zero,map_zero,map_zero]
#print axioms filledSection_with_original_inner_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
