import IncomingPuncturedSubtypeSpeed
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u
open SourceActualIncomingMetricRestriction001 SourceActualTwoCapComplement
theorem actualIncomingSubtype_liftOne (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n:ℕ} {omega:ℝ}
    (S : ASDSetup.Raw.{u} d.disk n omega) (hn:0<n) (U:Set incomingComplementOpen)
    (center:incomingComplementOpen) (c:ℝ→incomingCapBall)
    (sm:ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) 1 c) (rangeIn : range c⊆Subtype.val '' U) :
    let I:=𝓘(ℝ,E4)
    let e:=(openInclusionPartialDiffeomorph I incomingComplementOpen center).toPartialEquiv
    ambientPathLength I (incomingUpstairsTensor x d S hn) U (e.symm (c 0)) (e.symm (c 1))
      (originalLegLen I (incomingGlobalTensor x d S hn) c) := by
  let I :=𝓘(ℝ,E4)
  let e:=openInclusionPartialDiffeomorph I incomingComplementOpen center
  let f:=e.toPartialEquiv.symm ∘ c
  have mem (t:ℝ) : c t∈e.toPartialEquiv.target := by
    rw [openInclusionPartialDiffeomorph_target]
    obtain ⟨q,_,hq⟩:=rangeIn ⟨t,rfl⟩
    exact hq ▸ q.property
  have reg : ContMDiff 𝓘(ℝ,ℝ) I 1 f := by
    intro t
    exact (((e.contMDiffOn_invFun (c t) (mem t)).contMDiffAt (e.open_target.mem_nhds (mem t))).of_le (by simp : (1:ℕ∞ω)≤∞)).comp t (sm t)
  have eq : Subtype.val ∘ f=c := funext fun t=>e.toPartialEquiv.right_inv (mem t)
  have ins : MapsTo f (Icc (0:ℝ) 1) U := by
    intro t _
    obtain ⟨q,hq,eqv⟩:=rangeIn ⟨t,rfl⟩
    have fx:f t=q:=Subtype.ext ((congrFun eq t).trans eqv.symm)
    exact fx.symm ▸ hq
  have cost : originalLegLen I (incomingUpstairsTensor x d S hn) f=originalLegLen I (incomingGlobalTensor x d S hn) c := by
    unfold originalLegLen
    apply intervalIntegral.integral_congr
    intro t _
    have sp:=actualIncomingSubtypeSpeed x d S hn f t (reg t)
    rw [eq] at sp
    exact sp.symm
  change ambientPathLength I _ U (f 0) (f 1) (originalLegLen I (incomingGlobalTensor x d S hn) c)
  rw [←cost]
  exact .leg f (fun t _=>reg t) ins
theorem actualIncomingSubtype_liftJoined (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n:ℕ} {omega:ℝ}
    (S : ASDSetup.Raw.{u} d.disk n omega) (hS:S.GeometryConditions) (hn:0<n)
    (U:Set incomingComplementOpen) (a b:incomingComplementOpen) (l:ℝ)
    (ph:ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val '' U) a.val b.val l) :
    ambientPathLength 𝓘(ℝ,E4) (incomingUpstairsTensor x d S hn) U a b l := by
  let I:=𝓘(ℝ,E4)
  let G:=incomingGlobalTensor x d S hn
  let H:=incomingUpstairsTensor x d S hn
  let e:=openInclusionPartialDiffeomorph I incomingComplementOpen a
  let F:=e.toPartialEquiv.symm
  have cg:=(incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous
  obtain ⟨L,hL,le,reg⟩:=trueCompetitor_normalizedFiniteLegs I G cg (Subtype.val '' U) ph
  have lift {p q:incomingCapBall} {A:List (ℝ→incomingCapBall)}
      (o:orderedOriginalLegs I (Subtype.val '' U) p q A)
      (ok:∀ c∈A,ambientPathLength I H U (F (c 0)) (F (c 1)) (originalLegLen I G c)) :
      ambientPathLength I H U (F p) (F q) (A.map (originalLegLen I G)).sum := by
    induction o with
    | single c _ _ => simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using ok c List.mem_cons_self
    | cons c _ _ _ ih => exact (ok c List.mem_cons_self).join (ih (fun v hv=>ok v (List.mem_cons_of_mem c hv)))
  have h:=lift hL (fun c hc=>by
    obtain ⟨sc,K,_,inc,ra⟩:=reg c hc
    exact actualIncomingSubtype_liftOne x d S hn U a c sc (ra.trans inc))
  have aa : F a.val=a := openInclusionPartialDiffeomorph_inverse I _ a a
  have bb : F b.val=b := openInclusionPartialDiffeomorph_inverse I _ a b
  rwa [aa,bb,le] at h
theorem actualIncomingSubtype_intrinsic (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n:ℕ} {omega:ℝ}
    (S : ASDSetup.Raw.{u} d.disk n omega) (hS:S.GeometryConditions) (hn:0<n)
    (U:Set incomingComplementOpen) (a b:incomingComplementOpen) :
    ambientIntrinsic 𝓘(ℝ,E4) (incomingUpstairsTensor x d S hn) U a b=
    ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val '' U) a.val b.val := by
  have eqp : (fun l=>ambientPathLength 𝓘(ℝ,E4) (incomingUpstairsTensor x d S hn) U a b l)=
      (fun l=>ambientPathLength 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) (Subtype.val '' U) a.val b.val l) :=
    funext fun l=>propext ⟨actualIncomingSubtype_projectJoined x d S hn U,actualIncomingSubtype_liftJoined x d S hS hn U a b l⟩
  unfold ambientIntrinsic
  rw [eqp]
#print axioms actualIncomingSubtype_intrinsic
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
