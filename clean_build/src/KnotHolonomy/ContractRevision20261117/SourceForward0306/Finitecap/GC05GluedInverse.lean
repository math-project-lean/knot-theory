import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC05ActualFibreLog
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
theorem glued_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (U : Set E) (oU : IsOpen U) (inj : InjOn f U)
    (df : ∀ x ∈ U, ContDiffAt ℝ ∞ f x ∧ ∃ L : E ≃L[ℝ] E, HasFDerivAt f L.toContinuousLinearMap x) :
    ∃ e : OpenPartialHomeomorph E E, (e : E → E) = f ∧ e.source = U ∧ e.target = f '' U ∧
      ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ (e.symm : E → E) e.target := by
  classical
  let V := f '' U
  let log := Function.invFunOn f U
  have left : LeftInvOn log f U := inj.leftInvOn_invFunOn
  have loc (x : E) (hx : x ∈ U) : ∃ e : OpenPartialHomeomorph E E,
      (e : E → E) = f ∧ x ∈ e.source ∧ ContDiffAt ℝ ∞ (e.symm : E → E) (f x) := by
    obtain ⟨C,L,H⟩ := df x hx
    have strict : HasStrictFDerivAt f L.toContinuousLinearMap x := by
      rw [←H.fderiv]; exact C.hasStrictFDerivAt (by simp)
    let e := strict.toOpenPartialHomeomorph f
    have ef : (e : E → E) = f := strict.toOpenPartialHomeomorph_coe
    have es : x ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
    refine ⟨e,ef,es,?_⟩
    have et : f x ∈ e.target := ef ▸ e.map_source es
    have ex : e.symm (f x) = x := by rw [←ef]; exact e.left_inv es
    apply e.contDiffAt_symm (f₀' := L) et
    · simpa only [ex,ef] using H
    · simpa only [ex,ef] using C
  have localV (y : E) (hy : y ∈ V) : V ∈ 𝓝 y ∧ ContDiffAt ℝ ∞ log y := by
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨e,ef,he,hs⟩ := loc x hx
    let B := U ∩ e.source
    have bo : IsOpen (f '' B) := by
      rw [←ef]; exact e.isOpen_image_of_subset_source (oU.inter e.open_source) inter_subset_right
    have nb := bo.mem_nhds (show f x ∈ f '' B from ⟨x,⟨hx,he⟩,rfl⟩)
    refine ⟨mem_of_superset nb (image_mono inter_subset_left),hs.congr_of_eventuallyEq ?_⟩
    filter_upwards [nb] with y hy
    obtain ⟨w,hw,rfl⟩ := hy
    rw [left hw.1,←ef,e.left_inv hw.2]
  have hsm : ContDiffOn ℝ ∞ f U := fun x hx => (df x hx).1.contDiffWithinAt
  have hlog : ContDiffOn ℝ ∞ log V := fun y hy => (localV y hy).2.contDiffWithinAt
  let e : OpenPartialHomeomorph E E := {
    toFun := f, invFun := log, source := U, target := V
    map_source' := fun x hx => ⟨x,hx,rfl⟩
    map_target' := by rintro _ ⟨x,hx,rfl⟩; rwa [left hx]
    left_inv' := fun _ hx => left hx
    right_inv' := by rintro _ ⟨x,hx,rfl⟩; rw [left hx]
    continuousOn_toFun := hsm.continuousOn
    continuousOn_invFun := hlog.continuousOn
    open_source := oU
    open_target := isOpen_iff_mem_nhds.mpr fun y hy => (localV y hy).1 }
  exact ⟨e,rfl,rfl,rfl,hsm,hlog⟩
#print axioms glued_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC05
