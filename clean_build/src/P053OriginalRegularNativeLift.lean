import P053OriginalRegularNativeLocalCharts
import P053OriginalRegularNativeFrameChanges

/-! Full lift completeness of the literal original Native atlas.
Singular-singular lifts use S.atlas.overlap verbatim. All other pairs lie
in the physical complement and use the proved actual local inverses and
actual smooth colour transport. No lift-completeness, orientation, inverse,
regularity or isometry assumption is supplied to the final theorem. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- Compose two actual local physical coordinate charts; empty intersections
are harmless and no chosen value in a deck orbit replaces a chart. -/
def originalNativeLocalChangeBetween (i j : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (w : OriginalNativeOffAxis S j) :
    OriginalNativeLocalChange S i j := by
  let e := originalNativeLocalChart S i z
  let f := originalNativeLocalChart S j w
  refine {
    change := (e.trans f.symm).toOpenPartialHomeomorph
    source_subset := fun _ hy => originalNativeLocalChart_source S i z hy.1
    target_subset := fun _ hy => originalNativeLocalChart_source S j w hy.1
    smooth := (e.trans f.symm).contMDiffOn_toFun.contDiffOn
    smooth_inverse := (e.trans f.symm).contMDiffOn_invFun.contDiffOn
    base_agreement := ?_ }
  intro y hy
  have hf : f.symm (e y) ∈ f.source := f.map_target hy.2
  calc
    originalNativeProjection S j (f.symm (e y)) = (f (f.symm (e y))).val :=
      (originalNativeLocalChart_projection S j w _ hf).symm
    _ = (e y).val := congrArg Subtype.val (f.right_inv hy.2)
    _ = originalNativeProjection S i y := originalNativeLocalChart_projection S i z y hy.1

theorem originalNativeLocalChart_samePoint (i j : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (w : OriginalNativeOffAxis S j)
    (h : originalNativeProjection S i z.val = originalNativeProjection S j w.val) :
    originalNativeLocalChart S i z z.val = originalNativeLocalChart S j w w.val := by
  apply Subtype.ext
  rw [originalNativeLocalChart_projection S i z z.val (originalNativeLocalChart_mem S i z),
    originalNativeLocalChart_projection S j w w.val (originalNativeLocalChart_mem S j w)]
  exact h

theorem originalNativeLocalChangeBetween_mem (i j : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (w : OriginalNativeOffAxis S j)
    (h : originalNativeProjection S i z.val = originalNativeProjection S j w.val) :
    z.val ∈ (originalNativeLocalChangeBetween S i j z w).change.source := by
  change z.val ∈ (originalNativeLocalChart S i z).source ∧
    originalNativeLocalChart S i z z.val ∈ (originalNativeLocalChart S j w).target
  refine ⟨originalNativeLocalChart_mem S i z, ?_⟩
  rw [originalNativeLocalChart_samePoint S i j z w h]
  exact (originalNativeLocalChart S j w).map_source (originalNativeLocalChart_mem S j w)

theorem originalNativeLocalChangeBetween_apply (i j : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (w : OriginalNativeOffAxis S j)
    (h : originalNativeProjection S i z.val = originalNativeProjection S j w.val) :
    (originalNativeLocalChangeBetween S i j z w).change z.val = w.val := by
  change (originalNativeLocalChart S j w).symm (originalNativeLocalChart S i z z.val) = w.val
  rw [originalNativeLocalChart_samePoint S i j z w h]
  exact (originalNativeLocalChart S j w).left_inv (originalNativeLocalChart_mem S j w)

/-- Every pair of off-axis lifts of the same point is related by an actual
smooth isometric coloured original arrow. -/
theorem originalNativeLift_offAxis (i j : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (w : OriginalNativeOffAxis S j)
    (h : originalNativeProjection S i z.val = originalNativeProjection S j w.val) :
    ∃ F : OriginalNativeArrow S, F.sourceChart = i ∧ F.targetChart = j ∧
      z.val ∈ F.change.source ∧ F.change z.val = w.val := by
  refine ⟨originalNativeLocalChange_toArrow S (originalNativeLocalChangeBetween S i j z w),
    rfl, rfl, ?_, ?_⟩
  · exact originalNativeLocalChangeBetween_mem S i j z w h
  · exact originalNativeLocalChangeBetween_apply S i j z w h

/-- Full literal NativeAtlasLaws.lift_complete field, derived from S alone.
This theorem does not assert the other independent fields of NativeAtlasLaws. -/
theorem originalNativeAtlas_lift_complete
    (i j : (originalNativeAtlas S).Chart) (x y : (originalNativeAtlas S).Model)
    (hx : x ∈ (originalNativeAtlas S).domain i)
    (hy : y ∈ (originalNativeAtlas S).domain j)
    (h : (originalNativeAtlas S).projection i x = (originalNativeAtlas S).projection j y) :
    ∃ F : (originalNativeAtlas S).Arrow,
      (originalNativeAtlas S).sourceChart F = i ∧ (originalNativeAtlas S).targetChart F = j ∧
        x ∈ (originalNativeAtlas S).arrowDomain F ∧ (originalNativeAtlas S).arrow F x = y := by
  change OriginalNativeChart S at i j
  change Model 4 at x y
  change x ∈ originalNativeDomain S i at hx
  change y ∈ originalNativeDomain S j at hy
  change originalNativeProjection S i x = originalNativeProjection S j y at h
  change ∃ F : OriginalNativeArrow S, F.sourceChart = i ∧ F.targetChart = j ∧
    x ∈ F.change.source ∧ F.change x = y
  cases i with
  | inl p =>
      cases j with
      | inl q =>
          obtain ⟨F, hxF, hFy⟩ := S.atlas.overlap p q x y hx hy h
          exact ⟨originalNativeSingularArrow S p q F, rfl, rfl, hxF, hFy⟩
      | inr b =>
          have hxs : originalNativeProjection S (Sum.inl p) x ∉
              Set.range (Completion.surfaceMap d) := by
            rw [h]
            exact (originalRegularPoint S b y).property
          exact originalNativeLift_offAxis S (Sum.inl p) (Sum.inr b)
            ⟨x, hx, hxs⟩ ⟨y, hy, (originalRegularPoint S b y).property⟩ h
  | inr a =>
      cases j with
      | inl q =>
          have hys : originalNativeProjection S (Sum.inl q) y ∉
              Set.range (Completion.surfaceMap d) := by
            rw [← h]
            exact (originalRegularPoint S a x).property
          exact originalNativeLift_offAxis S (Sum.inr a) (Sum.inl q)
            ⟨x, hx, (originalRegularPoint S a x).property⟩ ⟨y, hy, hys⟩ h
      | inr b =>
          exact originalNativeLift_offAxis S (Sum.inr a) (Sum.inr b)
            ⟨x, hx, (originalRegularPoint S a x).property⟩
            ⟨y, hy, (originalRegularPoint S b y).property⟩ h

#print axioms originalNativeLocalChangeBetween
#print axioms originalNativeLift_offAxis
#print axioms originalNativeAtlas_lift_complete

end KnotHolonomy.P002I02
