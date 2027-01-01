import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SupportedFilled
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08OpenInclusionTangent
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC07 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Oc" => capInteriorOpen x d n hn
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)

theorem filledInterior_derivative_onto (p : Oc) :
    letI := capFilledChartedSpace x d n hn
    letI := capInteriorEuclideanChartedSpace x d n hn
    Surjective (mfderiv IM IF (Subtype.val : Oc → Fc) p) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let e := capInteriorModelDiffeomorph x d n hn
  let l : Oc → Fc := Subtype.val
  have h : (Subtype.val : Oc → Fc) ∘ e = l :=
    funext (fun q => congrArg Subtype.val (capInteriorModelDiffeomorph_value x d n hn q))
  have hd := mfderiv_comp p
    ((contMDiff_subtype_val (n := ∞) (e p)).mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiableAt (by simp))
  rw [h,sc08OpenInclusionDeriv IF Oc (e p)] at hd
  have he := (e.mfderivToContinuousLinearEquiv (by simp) p).surjective
  intro v
  obtain ⟨u,hu⟩ := he v
  have hh := DFunLike.congr_fun hd u
  change mfderiv IM IF l p u = mfderiv IM IF e p u at hh
  exact ⟨u,hh.trans hu⟩

theorem restrictSupported_injective (k : ℕ) :
    Injective (restrictSupported x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ (Oc : Set Fc)
  · let q : Oc := ⟨p,hp⟩
    let l : Oc → Fc := Subtype.val
    let L : E4 →L[ℝ] E4 := mfderiv IM IF l q
    have he := congrArg (fun z : OmegaC x d n hn k => z.val.val q) h
    change (a.val.val p).compContinuousLinearMap L = (b.val.val p).compContinuousLinearMap L at he
    apply ContinuousAlternatingMap.ext
    intro v
    choose w hw using (fun i => filledInterior_derivative_onto x d n hn q (v i))
    have hV : L ∘ w = v := funext hw
    have hW := DFunLike.congr_fun he w
    change (a.val.val p) (L ∘ w) = (b.val.val p) (L ∘ w) at hW
    exact (congrArg (a.val.val p) hV).symm.trans (hW.trans (congrArg (b.val.val p) hV))
  · obtain ⟨A,_,hAM,ha⟩ := a.property
    obtain ⟨B,_,hBM,hb⟩ := b.property
    exact (ha p (fun h => hp (hAM h))).trans (hb p (fun h => hp (hBM h))).symm

#print axioms filledInterior_derivative_onto
#print axioms restrictSupported_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
