import KnotHolonomy.P002I02.OriginalNativeArrows

/-! The literal original physical complement is dense in every full chart
and every actual open arrow domain, while regular domains are entirely in
that same complement. This extends actual readbacks across the retained axis. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u v
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalNativeOffAxisSet_singular (p : Completion.Surface d) :
    originalNativeOffAxisSet S (Sum.inl p) =
      ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart := rfl

theorem originalNativeOffAxisSet_regular (a : ASDGeometry.Complement S.completion) :
    originalNativeOffAxisSet S (Sum.inr a) = originalRegularDomain S a := by
  ext x
  exact ⟨And.left, fun hx => ⟨hx, (originalRegularPoint S a x).property⟩⟩

theorem originalNativeOffAxisSet_open (i : OriginalNativeChart S) :
    IsOpen (originalNativeOffAxisSet S i) := by
  cases i with
  | inl p => exact (S.atlas.charts p).offAxis_open
  | inr a =>
      rw [originalNativeOffAxisSet_regular]
      exact originalRegularDomain_open S a

theorem originalNativeOpenSource_subset_closure_offAxis (i : OriginalNativeChart S)
    {U : Set (Model 4)} (hU : IsOpen U) (hsub : U ⊆ originalNativeDomain S i) :
    U ⊆ closure (U ∩ originalNativeOffAxisSet S i) := by
  cases i with
  | inl p =>
      exact originalOpenSource_subset_closure_offAxis S.bundle (S.atlas.charts p) hU hsub
  | inr a =>
      change U ⊆ originalRegularDomain S a at hsub
      rw [originalNativeOffAxisSet_regular, inter_eq_left.mpr hsub]
      exact subset_closure

theorem originalNativeOpenSource_eqOn_of_offAxis (i : OriginalNativeChart S)
    {U : Set (Model 4)} (hU : IsOpen U) (hsub : U ⊆ originalNativeDomain S i)
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] {f g : Model 4 → Y}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : EqOn f g (U ∩ originalNativeOffAxisSet S i)) : EqOn f g U :=
  h.of_subset_closure hf hg inter_subset_left
    (originalNativeOpenSource_subset_closure_offAxis S i hU hsub)

theorem originalNativeFullSource_eqOn_of_offAxis (i : OriginalNativeChart S)
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] {f g : Model 4 → Y}
    (hf : ContinuousOn f (originalNativeDomain S i))
    (hg : ContinuousOn g (originalNativeDomain S i))
    (h : EqOn f g (originalNativeOffAxisSet S i)) :
    EqOn f g (originalNativeDomain S i) := by
  apply originalNativeOpenSource_eqOn_of_offAxis S i (originalNativeDomain_open S i)
    subset_rfl hf hg
  exact h.mono inter_subset_right

#print axioms originalNativeOpenSource_subset_closure_offAxis
#print axioms originalNativeFullSource_eqOn_of_offAxis

end KnotHolonomy.P002I02
