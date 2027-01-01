import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08BoundaryLiftDerivativeSupport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06VariableWindowRestriction
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC06 SC07 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Bc" => actualBoundary x d n hn
local notation "Mc" => ↥(capInteriorOpen x d n hn)
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IW" => (IB).prod 𝓘(ℝ,ℝ)

def originalWindowBoundaryPull (r : ℝ) (k : ℕ) :
    OmegaB x d n hn k →ₗ[ℂ] windowForms x d n hn r k := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  exact nativeSmoothPullback IB IW (f := (Prod.fst : Bc × positiveWindow r → Bc)) contMDiff_fst k

theorem filledLift_matches_actual_positive_window
    (A : ActualNativeCollarData x d n hn) {r : ℝ} (hr : r ≤ A.time)
    (k : ℕ) (a : OmegaF x d n hn k) (β : OmegaB x d n hn k)
    (ha : fillRestrictOpen x d n hn (filledWindowOpen x d n hn A r) k a =
      BprojectPullback x d n hn A r k β) :
    windowRestrict x d n hn A hr k (filledInteriorRestriction x d n hn k a) =
      originalWindowBoundaryPull x d n hn r k β := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let U := filledWindowOpen x d n hn A r
  let W := Bc × positiveWindow r
  let α : W → Fc := windowF x d n hn A
  let γ : W → Mc := windowM x d n hn A hr
  let l : Mc → Fc := Subtype.val
  let i : U → Fc := Subtype.val
  let q : U → Bc := filledProjection x d n hn A
  have hmem (z : W) : α z ∈ (U : Set Fc) := by
    let w : CollarDomain Bc A.time := ⟨(z.1.val,z.2.val),z.1.property,z.2.property.1.le,
      z.2.property.2.trans_le hr⟩
    exact ⟨A.homeomorph w,⟨w,z.2.property.2,rfl⟩,A.readback w⟩
  let v : W → U := fun z => ⟨α z,hmem z⟩
  have hv : ContMDiff IW IF ∞ v :=
    (ContMDiff.subtypeVal_comp_iff U v).mp (windowF_smooth x d n hn A hr)
  have hi : ContMDiff IF IF ∞ i := contMDiff_subtype_val
  have hl : ContMDiff IM IF ∞ l := capInterior_inclusion_smooth x d n hn
  have hγ : ContMDiff IW IM ∞ γ := windowM_smooth x d n hn A hr
  have hq : ContMDiff IF IB ∞ q := filledProjection_smooth x d n hn A
  have hqv : q ∘ v = (Prod.fst : W → Bc) := by
    funext z
    apply Subtype.ext
    let wz : Fc × ℝ := (z.1.val,z.2.val)
    have hz : wz ∈ Bc ×ˢ Ico 0 A.time :=
      ⟨z.1.property,z.2.property.1.le,z.2.property.2.trans_le hr⟩
    exact congrArg Prod.fst (collarInverseMap_apply_image Bc A.time A.flow A.homeomorph A.readback wz hz)
  have h1 := LinearMap.congr_fun (nativePullback_comp IF IM IW hl hγ k) a
  have h2 := LinearMap.congr_fun (nativePullback_comp IF IF IW hi hv k) a
  have h3 := LinearMap.congr_fun (nativePullback_comp IB IF IW hq hv k) β
  have hCongr {f g : W → Bc} (hf : ContMDiff IW IB ∞ f) (hg : ContMDiff IW IB ∞ g)
      (he : f = g) : nativeSmoothPullback IB IW hf k = nativeSmoothPullback IB IW hg k := by
    subst g
    rfl
  have h4 : nativeSmoothPullback IB IW (hq.comp hv) k =
      originalWindowBoundaryPull x d n hn r k :=
    hCongr (hq.comp hv) (contMDiff_fst : ContMDiff IW IB ∞ (Prod.fst : W → Bc)) hqv
  have hOrd : nativeSmoothPullback IM IW hγ k
      (fromRetainedOrdinary x d n hn k (filledInteriorRestriction x d n hn k a)) =
      nativeSmoothPullback IM IW hγ k (nativeSmoothPullback IF IM hl k a) := by rfl
  change _ = originalWindowBoundaryPull x d n hn r k β
  exact hOrd.trans (h1.trans (h2.symm.trans
    ((congrArg (nativeSmoothPullback IF IW hv k) ha).trans (h3.trans (LinearMap.congr_fun h4 β)))))

#print axioms filledLift_matches_actual_positive_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
