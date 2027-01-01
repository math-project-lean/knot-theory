import Native1023AtlasFactory
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1023
open Registry809 GG07Reentry998
universe u

def native1023LawsOfCharts {M:Type u} [TopologicalSpace M] {ι:Type u}
 (C:ι→Native949ChartData M)
 (covers:∀p:M,∃i x,x∈(C i).domain ∧ (C i).projection x=p)
 (positive:∀i g x,x∈(C i).domain→0<(fderiv ℝ ((C i).deck g) x).det)
 (positiveD:∀i g x,x∈(C i).domain→
  0<LinearMap.det ((C i).deckDerivative g x).toLinearEquiv.toLinearMap)
 (complete:∀i j x y,x∈(C i).domain→y∈(C j).domain→(C i).projection x=(C j).projection y→
  ∃a:Native950Arrow (fun i=>(C i).domain) (fun i=>(C i).projection),
    a.sourceChart=i ∧ a.targetChart=j ∧ x∈a.map.source ∧ a.map x=y):
 NativeAtlasLaws (native1023AtlasOfCharts C covers) where
 identity:=Native950Arrow.identity (fun i=>(C i).domain_open)
 identity_source:=fun _=>rfl
 identity_target:=fun _=>rfl
 identity_domain:=fun _=>rfl
 identity_apply:=fun _ _ _=>rfl
 inverse:=Native950Arrow.inverse
 inverse_source:=fun _=>rfl
 inverse_target:=fun _=>rfl
 inverse_involutive:=Native950Arrow.inverse_involutive
 inverse_mem:=Native950Arrow.inverse_mem
 inverse_apply:=Native950Arrow.inverse_apply
 compose:=Native950Arrow.compose
 compose_source:=fun _ _ _=>rfl
 compose_target:=fun _ _ _=>rfl
 compose_mem:=Native950Arrow.compose_mem
 compose_apply:=fun _ _ _ _ _ _=>rfl
 deckArrow:=fun i g=>Native950Arrow.deck i (C i).domain_open (C i).deck
  (C i).deck_mem (C i).deck_zero (C i).deck_add (C i).deck_smooth
  (C i).deck_projection (positive i) g
 deckArrow_source:=fun _ _=>rfl
 deckArrow_target:=fun _ _=>rfl
 deckArrow_domain:=fun _ _=>rfl
 deckArrow_apply:=fun _ _ _ _=>rfl
 lift_complete:=complete
 arrow_orientation:=Native950Arrow.derivative_orientation
 deck_orientation:=positiveD
#print axioms native1023LawsOfCharts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG07Reentry1023
