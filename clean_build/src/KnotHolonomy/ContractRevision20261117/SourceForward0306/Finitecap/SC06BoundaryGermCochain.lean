import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06QuotientFromFilledGerms
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06FilledSectionReadback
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
open GC01 SC01 SC05 SC07 SC08 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IF" => 𝓡∂ 4
local notation "OB" => OmegaB x d n hn
local notation "OF" => OmegaF x d n hn
variable (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time) (hp : 0 < r)
local notation "Uwin" => filledWindowOpen x d n hn A (r/2)
local notation "Rest" => filledInteriorRestriction x d n hn
local notation "projR" => piR x d n hn
local notation "dB" => dBoundary x d n hn
local notation "dF" => dFilled x d n hn
def certifiedFilledExtension (k : ℕ) : OB k →ₗ[ℂ] OF k :=
  Classical.choose (filledSection_with_original_inner_readback x d n hn A hr hp) k
local notation "ExtB" => certifiedFilledExtension x d n hn A hr hp
theorem extension_section (k : ℕ) :
    (tangentialTrace x d n hn k).comp (ExtB k) = LinearMap.id :=
  (Classical.choose_spec (filledSection_with_original_inner_readback x d n hn A hr hp)).1 k
theorem extension_inner (k : ℕ) (β : OB k) :
    fillRestrictOpen x d n hn Uwin k (ExtB k β) = BprojectPullback x d n hn A (r/2) k β :=
  (Classical.choose_spec (filledSection_with_original_inner_readback x d n hn A hr hp)).2 k β
def boundaryGermCochain (k : ℕ) : OB k →ₗ[ℂ] R x d n hn k :=
  (filledToGerm x d n hn k).comp (ExtB k)
theorem filledToGerm_chain (k : ℕ) :
    (dR x d n hn k).comp (filledToGerm x d n hn k) =
      (filledToGerm x d n hn (k+1)).comp (dF k) := by
  unfold filledToGerm
  rw [← LinearMap.comp_assoc,projection_chain,LinearMap.comp_assoc,filledInteriorRestriction_chain]
  rfl
theorem extension_inner_D (k : ℕ) (β : OB k) :
    fillRestrictOpen x d n hn Uwin (k+1) (dF k (ExtB k β)) =
      BprojectPullback x d n hn A (r/2) (k+1) (dB k β) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let q := filledProjection x d n hn A (r:=r/2)
  let i : Uwin → Fc := Subtype.val
  have hi : ContMDiff IF IF ∞ i := contMDiff_subtype_val
  have hq : ContMDiff IF IB ∞ q := filledProjection_smooth x d n hn A
  have H1 := LinearMap.congr_fun (nativeD_pullback IF IF hi k).symm (ExtB k β)
  have H2 := LinearMap.congr_fun (nativeD_pullback IB IF hq k) β
  change _ = nativeD (M:=Uwin) IF k (fillRestrictOpen x d n hn Uwin k (ExtB k β)) at H1
  change nativeD (M:=Uwin) IF k (BprojectPullback x d n hn A (r/2) k β) =
    BprojectPullback x d n hn A (r/2) (k+1) (dB k β) at H2
  exact H1.trans ((congrArg (nativeD (M:=Uwin) IF k) (extension_inner x d n hn A hr hp k β)).trans H2)
theorem boundaryGermCochain_chain (k : ℕ) :
    (dR x d n hn k).comp (boundaryGermCochain x d n hn A hr hp k) =
      (boundaryGermCochain x d n hn A hr hp (k+1)).comp (dB k) := by
  ext β : 1
  have hF := LinearMap.congr_fun (filledToGerm_chain x d n hn k) (ExtB k β)
  refine hF.trans (filledToGerm_eq_of_local x d n hn Uwin
    (physicalWindowSet_containsBoundary x d n hn A (by linarith : 0 < r/2)) (k+1) _ _ ?_)
  exact (extension_inner_D x d n hn A hr hp k β).trans (extension_inner x d n hn A hr hp (k+1) (dB k β)).symm
#print axioms certifiedFilledExtension
#print axioms boundaryGermCochain_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
