import KnotHolonomy.P002I02.OriginalNativeDeck
import KnotHolonomy.FullContracts20261013.ASDSetup

/-!
The literal original singular and regular charts on the fixed completion.
Regular charts use the original preferred manifold chart and the original
adjoint trivialization. Every original singular full uniformizer is retained.
These definitions are the chart layer of the native construction, not a new
geometric input or an asserted supplier of the later arrow laws.
-/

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

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The base of the actual supplied adjoint trivialization at the same point. -/
def originalRegularFrameBase (a : ASDGeometry.Complement S.completion) :
    Set (ASDGeometry.Complement S.completion) := by
  let := S.adjoint.fiberBundle
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).baseSet

theorem originalRegularFrameBase_open (a : ASDGeometry.Complement S.completion) :
    IsOpen (originalRegularFrameBase S a) := by
  let := S.adjoint.fiberBundle
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a).open_baseSet

theorem originalRegularFrameBase_self (a : ASDGeometry.Complement S.completion) :
    a ∈ originalRegularFrameBase S a := by
  let := S.adjoint.fiberBundle
  exact FiberBundle.mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
    (ASDAdjoint.Fiber S.bundle) a

/-- The original preferred regular chart restricted to its original frame. -/
def originalRegularDomain (a : ASDGeometry.Complement S.completion) : Set (Model 4) :=
  (chartAt (Model 4) a).target ∩
    (chartAt (Model 4) a).symm ⁻¹' originalRegularFrameBase S a

def originalRegularPoint (a : ASDGeometry.Complement S.completion) (x : Model 4) :
    ASDGeometry.Complement S.completion := (chartAt (Model 4) a).symm x

def originalRegularProjection (a : ASDGeometry.Complement S.completion) (x : Model 4) :
    Completion.Ambient d := (originalRegularPoint S a x).val

theorem originalRegularDomain_open (a : ASDGeometry.Complement S.completion) :
    IsOpen (originalRegularDomain S a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hc := (chartAt (Model 4) a).continuousOn_symm.continuousAt
    ((chartAt (Model 4) a).open_target.mem_nhds hx.1)
  exact Filter.inter_mem ((chartAt (Model 4) a).open_target.mem_nhds hx.1)
    (hc.preimage_mem_nhds ((originalRegularFrameBase_open S a).mem_nhds hx.2))

theorem originalRegularPoint_mem_frame (a : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ originalRegularDomain S a) :
    originalRegularPoint S a x ∈ originalRegularFrameBase S a := hx.2

theorem originalRegularPoint_mem_chart (a : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ originalRegularDomain S a) :
    originalRegularPoint S a x ∈ (chartAt (Model 4) a).source :=
  (chartAt (Model 4) a).map_target hx.1

theorem originalRegularDomain_self (a : ASDGeometry.Complement S.completion) :
    (chartAt (Model 4) a) a ∈ originalRegularDomain S a := by
  refine ⟨(chartAt (Model 4) a).map_source (mem_chart_source (Model 4) a), ?_⟩
  change (chartAt (Model 4) a).symm ((chartAt (Model 4) a) a) ∈ originalRegularFrameBase S a
  rw [(chartAt (Model 4) a).left_inv (mem_chart_source (Model 4) a)]
  exact originalRegularFrameBase_self S a

theorem originalRegularPoint_self (a : ASDGeometry.Complement S.completion) :
    originalRegularPoint S a ((chartAt (Model 4) a) a) = a :=
  (chartAt (Model 4) a).left_inv (mem_chart_source (Model 4) a)

theorem originalRegularProjection_self (a : ASDGeometry.Complement S.completion) :
    originalRegularProjection S a ((chartAt (Model 4) a) a) = a.val := by
  rw [originalRegularProjection, originalRegularPoint_self]

theorem originalRegularProjection_continuous (a : ASDGeometry.Complement S.completion) :
    ContinuousOn (originalRegularProjection S a) (originalRegularDomain S a) :=
  (continuous_subtype_val.comp_continuousOn
    (chartAt (Model 4) a).continuousOn_symm).mono inter_subset_left

theorem originalRegularProjection_open (a : ASDGeometry.Complement S.completion)
    (U : Set (Model 4)) (hU : IsOpen U) (hsub : U ⊆ originalRegularDomain S a) :
    IsOpen (originalRegularProjection S a '' U) := by
  have h := (chartAt (Model 4) a).symm.isOpen_image_of_subset_source hU
    (hsub.trans inter_subset_left)
  have h' := S.completion.complementOpen.isOpen.isOpenMap_subtype_val _ h
  simpa [originalRegularProjection, originalRegularPoint, Set.image_image,
    Function.comp_def] using h'

theorem originalRegularProjection_injective (a : ASDGeometry.Complement S.completion) :
    Set.InjOn (originalRegularProjection S a) (originalRegularDomain S a) := by
  intro x hx y hy h
  apply (chartAt (Model 4) a).symm.injOn hx.1 hy.1
  exact Subtype.ext h

/-- Every old singular index, and every old regular preferred chart/frame. -/
abbrev OriginalNativeChart := Completion.Surface d ⊕ ASDGeometry.Complement S.completion

def originalNativeDomain : OriginalNativeChart S → Set (Model 4)
  | Sum.inl p => ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart
  | Sum.inr a => originalRegularDomain S a

def originalNativeProjection : OriginalNativeChart S → Model 4 → Completion.Ambient d
  | Sum.inl p => ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts p).chart
  | Sum.inr a => originalRegularProjection S a

def originalNativeOrder : OriginalNativeChart S → ℕ
  | Sum.inl _ => nu
  | Sum.inr _ => 1

theorem originalNativeOrder_pos (i : OriginalNativeChart S) :
    0 < originalNativeOrder S i := by
  cases i with
  | inl p => exact (S.atlas.charts p).positive_order
  | inr a => exact Nat.zero_lt_one

theorem originalNativeDomain_open (i : OriginalNativeChart S) :
    IsOpen (originalNativeDomain S i) := by
  cases i with
  | inl p => exact ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts p).chart
  | inr a => exact originalRegularDomain_open S a

theorem originalNativeProjection_continuous (i : OriginalNativeChart S) :
    ContinuousOn (originalNativeProjection S i) (originalNativeDomain S i) := by
  cases i with
  | inl p =>
      exact (S.atlas.charts p).chart.chart.continuousOn.comp
        (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn
        (fun _ hx => hx)
  | inr a => exact originalRegularProjection_continuous S a

theorem originalNativeProjection_open (i : OriginalNativeChart S)
    (U : Set (Model 4)) (hU : IsOpen U) (hsub : U ⊆ originalNativeDomain S i) :
    IsOpen (originalNativeProjection S i '' U) := by
  cases i with
  | inl p =>
      exact originalUniformizingMap_open nu (S.atlas.charts p).positive_order
        (S.atlas.charts p).chart U hU hsub
  | inr a => exact originalRegularProjection_open S a U hU hsub

/-- Full coverage of the exact fixed ambient completion, including the axis
and every complement point. No coverage premise is supplied. -/
theorem originalNativeCharts_cover (q : Completion.Ambient d) :
    ∃ i : OriginalNativeChart S, ∃ x : Model 4,
      x ∈ originalNativeDomain S i ∧ originalNativeProjection S i x = q := by
  classical
  by_cases hq : q ∈ Set.range (Completion.surfaceMap d)
  · obtain ⟨p, rfl⟩ := hq
    obtain ⟨z, hz, hp⟩ := originalSurfacePoint_fullUniformizer_lift S.bundle S.atlas p
    exact ⟨Sum.inl p, z, hz, hp⟩
  · let a : ASDGeometry.Complement S.completion := ⟨q, hq⟩
    exact ⟨Sum.inr a, (chartAt (Model 4) a) a,
      originalRegularDomain_self S a, originalRegularProjection_self S a⟩

/-- The original cyclic normal rotation, and the order-one identity on
regular charts, with their literal linear derivative. -/
def originalNativeDeck : (i : OriginalNativeChart S) →
    ZMod (originalNativeOrder S i) → Model 4 ≃L[ℝ] Model 4
  | Sum.inl _, g => originalNativeDeckLinear nu g
  | Sum.inr _, _ => ContinuousLinearEquiv.refl ℝ (Model 4)

theorem originalNativeDeck_mem (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (x : Model 4)
    (hx : x ∈ originalNativeDomain S i) :
    originalNativeDeck S i g x ∈ originalNativeDomain S i := by
  cases i with
  | inl p => exact originalNativeDeckLinear_mem nu (S.atlas.charts p).chart g x hx
  | inr a => exact hx

theorem originalNativeDeck_zero (i : OriginalNativeChart S) (x : Model 4) :
    originalNativeDeck S i 0 x = x := by
  cases i with
  | inl p => exact originalNativeDeckLinear_zero nu x
  | inr a => rfl

theorem originalNativeDeck_add (i : OriginalNativeChart S)
    (g h : ZMod (originalNativeOrder S i)) (x : Model 4) :
    originalNativeDeck S i (g + h) x = originalNativeDeck S i g (originalNativeDeck S i h x) := by
  cases i with
  | inl p => exact originalNativeDeckLinear_add nu g h x
  | inr a => rfl

theorem originalNativeDeck_projection (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (x : Model 4) :
    originalNativeProjection S i (originalNativeDeck S i g x) = originalNativeProjection S i x := by
  cases i with
  | inl p => exact originalNativeDeckLinear_projection nu (S.atlas.charts p).chart g x
  | inr a => rfl

theorem originalNativeProjection_fibres (i : OriginalNativeChart S) (x y : Model 4)
    (hx : x ∈ originalNativeDomain S i) (hy : y ∈ originalNativeDomain S i) :
    originalNativeProjection S i x = originalNativeProjection S i y ↔
      ∃ g : ZMod (originalNativeOrder S i), originalNativeDeck S i g x = y := by
  cases i with
  | inl p =>
      exact originalUniformizingMap_fibres (S.atlas.charts p).positive_order
        (S.atlas.charts p).chart x y hx hy
  | inr a =>
      constructor
      · intro h
        exact ⟨0, originalRegularProjection_injective S a hx hy h⟩
      · rintro ⟨g, h⟩
        exact congrArg (originalNativeProjection S (Sum.inr a)) h

theorem originalNativeDeck_smooth (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) :
    ContDiffOn ℝ ∞ (originalNativeDeck S i g) (originalNativeDomain S i) :=
  (originalNativeDeck S i g).contDiff.contDiffOn

theorem originalNativeDeck_derivative (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (x : Model 4)
    (hx : x ∈ originalNativeDomain S i) :
    (originalNativeDeck S i g).toContinuousLinearMap =
      fderivWithin ℝ (originalNativeDeck S i g) (originalNativeDomain S i) x := by
  rw [fderivWithin_of_isOpen (originalNativeDomain_open S i) hx]
  exact ((originalNativeDeck S i g).hasFDerivAt).fderiv.symm

#print axioms originalRegularProjection_open
#print axioms originalNativeCharts_cover
#print axioms originalNativeProjection_fibres
#print axioms originalNativeDeck_derivative

end KnotHolonomy.P002I02
