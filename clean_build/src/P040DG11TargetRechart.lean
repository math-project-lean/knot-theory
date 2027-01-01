import P040MP07SourceRechart
import P040DG11ActualTransverseChart

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 5000
open Set Function Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open KnotHolonomy.Dots.SharedGeometry

section ChartComposition
variable {M E F G : Type*} [TopologicalSpace M]
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Compose derivatives of genuine chart transitions at their common point.
The equality of germs uses the actual intermediate chart's inverse law. -/
theorem chartTransition_differentiable_trans
    (e : OpenPartialHomeomorph M E) (f : OpenPartialHomeomorph M F)
    (g : OpenPartialHomeomorph M G) (p : M)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hef : DifferentiableAt ℝ (fun u => f (e.symm u)) (e p))
    (hfg : DifferentiableAt ℝ (fun u => g (f.symm u)) (f p)) :
    DifferentiableAt ℝ (fun u => g (e.symm u)) (e p) := by
  have hread : e.symm (e p) = p := e.left_inv he
  have hfg' : DifferentiableAt ℝ (fun u => g (f.symm u)) (f (e.symm (e p))) := by
    rw [hread]
    exact hfg
  have hc := e.continuousAt_symm (e.map_source he)
  have hw : ∀ᶠ u in 𝓝 (e p), e.symm u ∈ f.source := by
    apply hc.eventually
    rw [hread]
    exact f.open_source.mem_nhds hf
  apply (hfg'.comp (e p) hef).congr_of_eventuallyEq
  filter_upwards [hw] with u hu
  exact congrArg g (f.left_inv hu).symm

end ChartComposition

/-- A change of target coordinates preserves regularity of a difference at
a coincidence. The old regular derivative factors through the new one;
no determinant or local-degree premise is introduced. -/
theorem difference_regular_from_target_factor
    (F G T Hold : E4 → E4) (v : E4)
    (hF : DifferentiableAt ℝ F v) (hG : DifferentiableAt ℝ G v)
    (same : F v = G v) (hT : DifferentiableAt ℝ T (F v))
    (germ : Hold =ᶠ[𝓝 v] (fun u => T (F u) - T (G u)))
    (regular : Bijective (fderiv ℝ Hold v)) :
    Bijective (fderiv ℝ (fun u => F u - G u) v) := by
  have hT' : DifferentiableAt ℝ T (G v) := same ▸ hT
  have hd : fderiv ℝ Hold v =
      (fderiv ℝ T (F v)).comp (fderiv ℝ (fun u => F u - G u) v) := by
    rw [germ.fderiv_eq]
    change fderiv ℝ ((T ∘ F) - (T ∘ G)) v =
      (fderiv ℝ T (F v)).comp (fderiv ℝ (F - G) v)
    rw [fderiv_sub (hT.comp v hF) (hT'.comp v hG),
      fderiv_comp v hT hF, fderiv_comp v hT' hG, fderiv_sub hF hG, ←same]
    ext w
    simp
  have hi : Injective (fderiv ℝ (fun u => F u - G u) v) := by
    intro a b hab
    apply regular.1
    rw [hd]
    exact congrArg (fderiv ℝ T (F v)) hab
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- Rechart the two actual maps at a common value. Only their genuine raw
derivatives and differentiable chart overlaps are used. -/
theorem target_chart_regular
    {M : Type*} [TopologicalSpace M]
    (e f : OpenPartialHomeomorph M E4) (a b : E4 → M) (v : E4)
    (ha : ContinuousAt a v) (hb : ContinuousAt b v)
    (same : a v = b v) (he : a v ∈ e.source) (hf : a v ∈ f.source)
    (da : DifferentiableAt ℝ (fun u => e (a u)) v)
    (db : DifferentiableAt ℝ (fun u => e (b u)) v)
    (ef : DifferentiableAt ℝ (fun u => f (e.symm u)) (e (a v)))
    (fe : DifferentiableAt ℝ (fun u => e (f.symm u)) (f (a v)))
    (regular : Bijective (fderiv ℝ (fun u => e (a u) - e (b u)) v)) :
    DifferentiableAt ℝ (fun u => f (b u) - f (a u)) v ∧
      Bijective (fderiv ℝ (fun u => f (b u) - f (a u)) v) := by
  have heb : b v ∈ e.source := same ▸ he
  have hfb : b v ∈ f.source := same ▸ hf
  have aold : ∀ᶠ u in 𝓝 v, a u ∈ e.source := ha.eventually (e.open_source.mem_nhds he)
  have bold : ∀ᶠ u in 𝓝 v, b u ∈ e.source := hb.eventually (e.open_source.mem_nhds heb)
  have anew : ∀ᶠ u in 𝓝 v, a u ∈ f.source := ha.eventually (f.open_source.mem_nhds hf)
  have bnew : ∀ᶠ u in 𝓝 v, b u ∈ f.source := hb.eventually (f.open_source.mem_nhds hfb)
  have fa : DifferentiableAt ℝ (fun u => f (a u)) v := by
    apply (ef.comp v da).congr_of_eventuallyEq
    filter_upwards [aold] with u hu
    exact congrArg f (e.left_inv hu).symm
  have fb : DifferentiableAt ℝ (fun u => f (b u)) v := by
    have ef' : DifferentiableAt ℝ (fun u => f (e.symm u)) (e (b v)) := same ▸ ef
    apply (ef'.comp v db).congr_of_eventuallyEq
    filter_upwards [bold] with u hu
    exact congrArg f (e.left_inv hu).symm
  have hab : Bijective (fderiv ℝ (fun u => f (a u) - f (b u)) v) := by
    apply difference_regular_from_target_factor
      (fun u => f (a u)) (fun u => f (b u)) (fun u => e (f.symm u))
      (fun u => e (a u) - e (b u)) v fa fb (congrArg f same) fe _ regular
    filter_upwards [anew,bnew] with u hua hub
    rw [f.left_inv hua,f.left_inv hub]
  refine ⟨fb.sub fa,?_⟩
  have hn : (fun u => f (b u) - f (a u)) = (fun u => -(f (a u) - f (b u))) := by
    funext u
    abel
  rw [hn]
  change Bijective (fderiv ℝ (-(fun u => f (a u) - f (b u))) v)
  rw [fderiv_neg]
  exact (ContinuousLinearEquiv.neg ℝ).bijective.comp hab

#print axioms chartTransition_differentiable_trans
#print axioms difference_regular_from_target_factor
#print axioms target_chart_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
