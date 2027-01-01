import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08ActualSupportAvoidingPush
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SupportedRestrictionInjective
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
open SC01 SC03 SC07 GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Fc" => CapFilledCarrier x d n
local notation "Oc" => capInteriorOpen x d n hn
local notation "Mc" => ↥Oc
local notation "IF" => 𝓡∂ 4
local notation "IM" => 𝓘(ℝ,E4)

#check Filter.EventuallyEq.mfderiv_eq

theorem restrictSupported_surjective (k : ℕ) :
    Surjective (restrictSupported x d n hn k) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  intro a
  let l : Mc → Fc := Subtype.val
  let A : Set Fc := l '' retainedSupport x d n hn k a.val
  have hA : IsCompact A := a.property.image continuous_subtype_val
  have hAO : A ⊆ (Oc : Set Fc) := by
    rintro _ ⟨q,_,rfl⟩
    exact q.property
  have hzero (p : Mc) (hp : p.val ∉ A) : a.val.val p = 0 := by
    by_contra h
    exact hp ⟨p,subset_closure h,rfl⟩
  obtain ⟨G,S,hSc,hSB,hAS,hfix,hmaps⟩ := supportAvoidingPush x d n hn hA hAO
  let R := endpointR x d n hn G
  let b := extensionB x d n hn G k a.val
  have hb : supportedInside x d n hn k b := by
    refine ⟨A,hA,hAO,?_⟩
    intro p hp
    have hnot : (R p).val ∉ A := by
      by_cases hS : p ∈ S
      · exact hmaps hS
      · show G.push (1,p) ∉ A
        rw [hfix p hS]
        exact hp
    let L : E4 →L[ℝ] E4 := mfderiv IF IM R p
    have hz := congrArg (fun W : E4 [⋀^Fin k]→L[ℝ] ℂ => W.compContinuousLinearMap L)
      (hzero (R p) hnot)
    exact hz.trans (by apply ContinuousAlternatingMap.ext; intro v; rfl)
  refine ⟨⟨b,hb⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext q
  by_cases hq : q.val ∈ S
  · have h1 : q.val ∉ A := fun ha => Set.disjoint_left.mp hAS ha hq
    have hz : b.val q.val = 0 := by
      let L : E4 →L[ℝ] E4 := mfderiv IF IM R q.val
      have he := congrArg (fun W : E4 [⋀^Fin k]→L[ℝ] ℂ => W.compContinuousLinearMap L)
        (hzero (R q.val) (hmaps hq))
      exact he.trans (by apply ContinuousAlternatingMap.ext; intro v; rfl)
    let L : E4 →L[ℝ] E4 := mfderiv IM IF l q
    have he := congrArg (fun W : E4 [⋀^Fin k]→L[ℝ] ℂ => W.compContinuousLinearMap L) hz
    exact he.trans ((by apply ContinuousAlternatingMap.ext; intro v; rfl :
      (0 : E4 [⋀^Fin k]→L[ℝ] ℂ).compContinuousLinearMap L = 0).trans (hzero q h1).symm)
  · have hnear : R ∘ l =ᶠ[𝓝 q] (id : Mc → Mc) := by
      filter_upwards [(hSc.isOpen_compl.preimage continuous_subtype_val).mem_nhds hq] with p hp
      exact Subtype.ext (hfix p.val hp)
    have hqval : R (l q) = q := Subtype.ext (hfix q.val hq)
    have hd : mfderiv IM IM (R ∘ l) q = ContinuousLinearMap.id ℝ E4 :=
      (hnear.mfderiv_eq (I := IM) (I' := IM)).trans (mfderiv_id)
    have hcomp := LinearMap.congr_fun (rawPullback_comp IM IF IM
      ((endpointR_smooth x d n hn G).mdifferentiable (by simp))
      ((capInterior_inclusion_smooth x d n hn).mdifferentiable (by simp)) k) a.val.val
    have he := congrFun hcomp q
    change _ = (a.val.val (R (l q))).compContinuousLinearMap (mfderiv IM IM (R ∘ l) q) at he
    refine he.trans ?_
    exact (congrArg₂ (fun W : E4 [⋀^Fin k]→L[ℝ] ℂ => fun L : E4 →L[ℝ] E4 =>
      W.compContinuousLinearMap L) (congrArg a.val.val hqval) hd).trans (by rfl)

#print axioms restrictSupported_surjective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
