import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08OpenInclusionTangent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualCollapsePrism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC06ActualBoundaryRecognition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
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
local notation "IF" => 𝓡∂ 4
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IB" => 𝓘(ℝ,Fin 3 → ℝ)

theorem collapseEndpoint_zero_near_boundary (k : ℕ) (a : Erel x d n hn k) :
    ∃ U : Set Fc, IsOpen U ∧ Bc ⊆ U ∧
      ∀ p ∈ U, (collapseEndpoint x d n hn k a.val).val p = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  let P := actualCollapseGeometry x d n hn
  obtain ⟨U,hU,hB,hmap⟩ := P.inner
  let W : TopologicalSpace.Opens Fc := ⟨U,hU⟩
  let l : W → Fc := Subtype.val
  let e : Fc → Fc := fun p => P.collapse (p,1)
  let q : W → Bc := fun p => ⟨e p.val,hmap p.property⟩
  let j : Bc → Fc := Subtype.val
  have hl : ContMDiff IF IF ∞ l := contMDiff_subtype_val
  have hs : ContMDiff ((IF).prod IR) IF ∞ P.collapse := P.smooth
  have he : ContMDiff IF IF ∞ e := hs.comp (smoothTimeSlice IF 1)
  have hq : ContMDiff IF IB ∞ q := smooth_into_originalBoundary x d n hn IF q (he.comp hl)
  have hj : ContMDiff IB IF ∞ j := actualBoundary_inclusion_smooth x d n hn
  have h1 := nativePullback_comp IF IF IF he hl k
  have h2 := nativePullback_comp IF IB IF hj hq k
  have hm : e ∘ l = j ∘ q := rfl
  have h3 : nativeSmoothPullback IF IF (he.comp hl) k =
      nativeSmoothPullback IF IF (hj.comp hq) k :=
    rfl
  have hc : (nativeSmoothPullback IF IF hl k).comp (nativeSmoothPullback IF IF he k) =
      (nativeSmoothPullback IB IF hq k).comp (nativeSmoothPullback IF IB hj k) :=
    h1.trans (h3.trans h2.symm)
  have hz := LinearMap.congr_fun hc a.val
  change nativeSmoothPullback IF IF hl k (collapseEndpoint x d n hn k a.val) =
    nativeSmoothPullback IB IF hq k (tangentialTrace x d n hn k a.val) at hz
  rw [a.property,map_zero] at hz
  refine ⟨U,hU,hB,?_⟩
  intro p hp
  let v : W := ⟨p,hp⟩
  have hv := congrArg (fun z : NativeSmooth (M:=W) IF k => z.val v) hz
  let A := (collapseEndpoint x d n hn k a.val).val p
  have hd : mfderiv IF IF l v = ContinuousLinearMap.id ℝ E4 := sc08OpenInclusionDeriv IF W v
  change A.compContinuousLinearMap (mfderiv IF IF l v) = 0 at hv
  have heq := congrArg (fun g : E4 →L[ℝ] E4 => A.compContinuousLinearMap g) hd
  exact (show A = A.compContinuousLinearMap (ContinuousLinearMap.id ℝ E4) from by rfl).trans (heq.symm.trans hv)

#print axioms collapseEndpoint_zero_near_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
