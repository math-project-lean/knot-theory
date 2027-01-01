import Registry809Core
noncomputable section
set_option autoImplicit false
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u
variable {M:Type u} [TopologicalSpace M]
namespace Native949ChartData
/-- Actual coordinate conjugation. The canonical caller must supply the chosen
original frame; this operation makes no new frame or physical map choice. -/
def reframe (C:Native949ChartData M) (e:(KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)≃L[ℝ](KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) : Native949ChartData M where
 domain:=e ⁻¹' C.domain
 domain_open:=C.domain_open.preimage e.continuous
 projection:=C.projection ∘ e
 projection_continuous:=C.projection_continuous.comp e.continuous.continuousOn (fun _ h=>h)
 projection_open:=by
  intro U oU hU
  have he:IsOpen (e '' U):=e.toHomeomorph.isOpenMap _ oU
  have hs:e '' U⊆C.domain:=by rintro _ ⟨v,hv,rfl⟩;exact hU hv
  simpa only [Set.image_image,Function.comp_def] using C.projection_open _ he hs
 order:=C.order
 order_pos:=C.order_pos
 deck:=fun g v=>e.symm (C.deck g (e v))
 deck_mem:=by
  intro g v hv
  change e (e.symm (C.deck g (e v)))∈C.domain
  rw [e.apply_symm_apply]
  exact C.deck_mem g _ hv
 deck_zero:=by
  intro v hv
  rw [C.deck_zero _ hv,e.symm_apply_apply]
 deck_add:=by
  intro g h v hv
  rw [e.apply_symm_apply,C.deck_add g h _ hv]
 deck_projection:=by
  intro g v hv
  change C.projection (e (e.symm (C.deck g (e v))))=C.projection (e v)
  rw [e.apply_symm_apply,C.deck_projection g _ hv]
 projection_fibres:=by
  intro v w hv hw
  change C.projection (e v)=C.projection (e w) ↔ _
  rw [C.projection_fibres _ _ hv hw]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,(congrArg e.symm hg).trans (e.symm_apply_apply w)⟩
  · rintro ⟨g,hg⟩
    exact ⟨g,(e.apply_symm_apply _).symm.trans (congrArg e hg)⟩
 deck_smooth:=by
  intro g
  exact e.symm.contDiff.comp_contDiffOn ((C.deck_smooth g).comp e.contDiff.contDiffOn (fun _ h=>h))
 deckDerivative:=fun g v=>(e.trans (C.deckDerivative g (e v))).trans e.symm
 deckDerivative_eq:=by
  intro g v hv
  have hd:HasFDerivAt (C.deck g) (C.deckDerivative g (e v)).toContinuousLinearMap (e v):=by
   rw [C.deckDerivative_eq g _ hv,fderivWithin_of_isOpen C.domain_open hv]
   exact (((C.deck_smooth g).contDiffAt (C.domain_open.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hc:=e.symm.hasFDerivAt.comp v (hd.comp v e.hasFDerivAt)
  exact (hc.hasFDerivWithinAt.fderivWithin
   ((C.domain_open.preimage e.continuous).uniqueDiffOn v hv)).symm

theorem reframe_image (C:Native949ChartData M) (e:(KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)≃L[ℝ](KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)) :
 (C.reframe e).projection '' (C.reframe e).domain=C.projection '' C.domain := by
 ext y
 constructor
 · rintro ⟨v,hv,rfl⟩
   exact ⟨e v,hv,rfl⟩
 · rintro ⟨v,hv,rfl⟩
   refine ⟨e.symm v,?_,?_⟩
   · change e (e.symm v)∈C.domain
     rwa [e.apply_symm_apply]
   · change C.projection (e (e.symm v))=C.projection v
     rw [e.apply_symm_apply]
end Native949ChartData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
