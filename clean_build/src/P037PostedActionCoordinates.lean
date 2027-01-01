import P037ProductActionCoordinates
import P037PostedDiffeomorphs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductAction
open P037NativeAtlas P037OriginalFlat P037Posted

variable {M X Y F EM EX HM HX : Type*}
  [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] [ChartedSpace HM M]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] [ChartedSpace HX X]
  (I : ModelWithCorners ℝ EM HM) (J : ModelWithCorners ℝ EX HX) {m : ℕ}
  (P : M → X) (hP : IsOpenEmbedding P)
  (C D : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (CX DX : PartialDiffeomorph J 𝓘(ℝ,NativeE m) X (NativeE m) ∞)
  (eqC : CX.toOpenPartialHomeomorph=C.toOpenPartialHomeomorph.lift_openEmbedding hP)
  (eqD : DX.toOpenPartialHomeomorph=D.toOpenPartialHomeomorph.lift_openEmbedding hP)
  (g : Diffeomorph J J X X ∞) (f : M → M) (commute : ∀ p, g (P p)=P (f p))

include eqC eqD commute in
theorem posted_action_source (z : NativeE m)
    (hz : z ∈ ((CX.symm.trans g.toPartialDiffeomorph).trans DX).source) :
    z ∈ C.target ∧ f (C.symm z) ∈ D.source := by
  have hc : CX.target=C.target := by change CX.toOpenPartialHomeomorph.target=_;rw [eqC];rfl
  have hi : CX.symm z=P (C.symm z) := by change CX.toOpenPartialHomeomorph.symm z=_;rw [eqC];rfl
  have hd : DX.source=P '' D.source := by change DX.toOpenPartialHomeomorph.source=_;rw [eqD];rfl
  refine ⟨hc ▸ hz.1.1,?_⟩
  have h := hz.2
  change g (CX.symm z) ∈ DX.source at h
  rw [hi,commute,hd] at h
  obtain ⟨p,hp,he⟩ := h
  exact (hP.injective he) ▸ hp

include eqC eqD commute in
theorem posted_action_value (z : NativeE m) :
    ((CX.symm.trans g.toPartialDiffeomorph).trans DX) z=D (f (C.symm z)) := by
  have hi : CX.symm z=P (C.symm z) := by change CX.toOpenPartialHomeomorph.symm z=_;rw [eqC];rfl
  change DX (g (CX.symm z))=_
  rw [hi,commute]
  change DX.toOpenPartialHomeomorph (P (f (C.symm z)))=_
  rw [eqD,OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

include eqC eqD commute in
theorem posted_action_at_mem (p : M) (hp : p ∈ C.source) (hfp : f p ∈ D.source) :
    C p ∈ ((CX.symm.trans g.toPartialDiffeomorph).trans DX).source := by
  have hc : CX.target=C.target := by change CX.toOpenPartialHomeomorph.target=_;rw [eqC];rfl
  have hi : CX.symm (C p)=P p := by
    change CX.toOpenPartialHomeomorph.symm (C p)=_
    rw [eqC]
    change P (C.symm (C p))=P p
    exact congrArg P (C.left_inv hp)
  have hd : DX.source=P '' D.source := by change DX.toOpenPartialHomeomorph.source=_;rw [eqD];rfl
  refine ⟨⟨hc.symm ▸ C.map_source hp,mem_univ _⟩,?_⟩
  change g (CX.symm (C p)) ∈ DX.source
  rw [hi,commute,hd]
  exact ⟨f p,hfp,rfl⟩

variable (L : (F × ℝ) ≃L[ℝ] NativeE m) (π : M → Y × ℝ)
  (e h : OpenPartialHomeomorph Y F) (a b : ℝ) (r : Y → Y)
  (source : ∀ p ∈ C.source, (π p).1 ∈ e.source)
  (valueC : ∀ p ∈ C.source, C p=L (e (π p).1,(π p).2+a))
  (valueD : ∀ p ∈ D.source, D p=L (h (π p).1,(π p).2+b))
  (action : ∀ p, π (f p)=(r (π p).1,(π p).2))

include eqC eqD commute source valueC valueD action in
theorem posted_product_value (z : NativeE m)
    (hz : z ∈ ((CX.symm.trans g.toPartialDiffeomorph).trans DX).source) :
    ((CX.symm.trans g.toPartialDiffeomorph).trans DX) z=expression L e h a b r z := by
  have hs := posted_action_source I J P hP C D CX DX eqC eqD g f commute z hz
  rw [posted_action_value I J P hP C D CX DX eqC eqD g f commute z,
    valueD _ hs.2,action,actual_inverse_coordinates L I C π e a source valueC z hs.1]
  rfl

include eqC eqD commute source valueC valueD action in
theorem posted_product_derivative (z : NativeE m)
    (hz : z ∈ ((CX.symm.trans g.toPartialDiffeomorph).trans DX).source) :
    fderiv ℝ ((CX.symm.trans g.toPartialDiffeomorph).trans DX) z =
      fderiv ℝ (expression L e h a b r) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [((CX.symm.trans g.toPartialDiffeomorph).trans DX).open_source.mem_nhds hz] with q hq
  exact posted_product_value I J P hP C D CX DX eqC eqD g f commute
    L π e h a b r source valueC valueD action q hq

#print axioms posted_product_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ProductAction
