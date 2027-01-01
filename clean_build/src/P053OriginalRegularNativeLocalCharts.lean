import P053OriginalRegularNativeCoordinates

/-! Every actual off-axis point has a smooth local coordinate inverse into
the original physical complement. All domains and maps are restrictions of
the same original full charts. No new atlas or inverse premise is supplied. -/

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

def originalNormalCoordinatePartialDiffeomorph (nu : ℕ) (hnu : nu ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    PartialDiffeomorph 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) (Model 4) (Model 4) ∞ where
  toPartialEquiv := (originalNormalCoordinateLocalMap nu hnu z hz).toPartialEquiv
  open_source := (originalNormalCoordinateLocalMap nu hnu z hz).open_source
  open_target := (originalNormalCoordinateLocalMap nu hnu z hz).open_target
  contMDiffOn_toFun := (originalNormalCoordinateLocalMap_smooth nu hnu z hz).contMDiffOn
  contMDiffOn_invFun := (originalNormalCoordinateLocalMap_smooth_inverse nu hnu z hz).contMDiffOn

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

def originalAdaptedPartialDiffeomorph (C : ASDGeometry.AdaptedNormalChart S.completion) :
    let := S.completion.ambientCharts
    PartialDiffeomorph 𝓘(ℝ, Model 4) (𝓡 4) (Model 4) (Completion.Ambient d) ∞ := by
  let := S.completion.ambientCharts
  exact {
    toPartialEquiv := C.chart.toPartialEquiv
    open_source := C.chart.open_source
    open_target := C.chart.open_target
    contMDiffOn_toFun := C.smooth
    contMDiffOn_invFun := C.smooth_inverse }

def originalInclusionPartialDiffeomorph (a : ASDGeometry.Complement S.completion) :
    let := S.completion.ambientCharts
    PartialDiffeomorph (𝓡 4) (𝓡 4) (ASDGeometry.Complement S.completion)
      (Completion.Ambient d) ∞ := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  exact {
    toPartialEquiv := (originalInclusionPartialHomeomorph S a).toPartialEquiv
    open_source := (originalInclusionPartialHomeomorph S a).open_source
    open_target := (originalInclusionPartialHomeomorph S a).open_target
    contMDiffOn_toFun := (contMDiff_subtype_val (I := 𝓡 4) (n := ∞)).contMDiffOn
    contMDiffOn_invFun := fun q hq =>
      (originalInclusionPartialHomeomorph_symm_contMDiffAt S a q hq).contMDiffWithinAt }

def originalSingularLocalChart (p : Completion.Surface d)
    (z : OriginalNativeOffAxis S (Sum.inl p)) :
    PartialDiffeomorph 𝓘(ℝ, Model 4) (𝓡 4) (Model 4)
      (ASDGeometry.Complement S.completion) ∞ := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let C := S.atlas.charts p
  let hnu : nu ≠ 0 := Nat.ne_of_gt C.positive_order
  let hz := originalOffAxis_normalProjection_ne_zero S.bundle C ⟨z.val, z.property⟩
  exact ((originalNormalCoordinatePartialDiffeomorph nu hnu z.val hz).trans
    (originalAdaptedPartialDiffeomorph S C.chart)).trans
      (originalInclusionPartialDiffeomorph S (originalNativePoint S (Sum.inl p) z)).symm

theorem originalSingularLocalChart_mem (p : Completion.Surface d)
    (z : OriginalNativeOffAxis S (Sum.inl p)) :
    z.val ∈ (originalSingularLocalChart S p z).source := by
  change (z.val ∈ (originalNormalCoordinateLocalMap nu
      (Nat.ne_of_gt (S.atlas.charts p).positive_order) z.val
        (originalOffAxis_normalProjection_ne_zero S.bundle (S.atlas.charts p)
          ⟨z.val, z.property⟩)).source ∧
    ASDGeometry.normalUniformizingCoordinates nu z.val ∈ (S.atlas.charts p).chart.chart.source) ∧
      originalNativeProjection S (Sum.inl p) z.val ∈
        (originalInclusionPartialHomeomorph S (originalNativePoint S (Sum.inl p) z)).target
  refine ⟨⟨originalNormalCoordinateLocalMap_mem _ _ _ _, z.property.1⟩, ?_⟩
  rw [originalInclusionPartialHomeomorph_target]
  exact z.property.2

theorem originalSingularLocalChart_source (p : Completion.Surface d)
    (z : OriginalNativeOffAxis S (Sum.inl p)) :
    (originalSingularLocalChart S p z).source ⊆ originalNativeOffAxisSet S (Sum.inl p) := by
  intro y hy
  change (_ ∧ ASDGeometry.normalUniformizingCoordinates nu y ∈
    (S.atlas.charts p).chart.chart.source) ∧
      originalNativeProjection S (Sum.inl p) y ∈
        (originalInclusionPartialHomeomorph S (originalNativePoint S (Sum.inl p) z)).target at hy
  refine ⟨hy.1.2, ?_⟩
  rw [originalInclusionPartialHomeomorph_target] at hy
  exact hy.2

theorem originalSingularLocalChart_projection (p : Completion.Surface d)
    (z : OriginalNativeOffAxis S (Sum.inl p)) (y : Model 4)
    (hy : y ∈ (originalSingularLocalChart S p z).source) :
    (originalSingularLocalChart S p z y).val = originalNativeProjection S (Sum.inl p) y := by
  exact (originalInclusionPartialHomeomorph S (originalNativePoint S (Sum.inl p) z)).right_inv hy.2

def originalRegularLocalChart (a : ASDGeometry.Complement S.completion) :
    PartialDiffeomorph 𝓘(ℝ, Model 4) (𝓡 4) (Model 4)
      (ASDGeometry.Complement S.completion) ∞ := by
  let e := (chartAt (Model 4) a).symm.restrOpen (originalRegularDomain S a)
    (originalRegularDomain_open S a)
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := by
      intro x hx
      exact (originalRegularPoint_contMDiffAt S a x hx.2).contMDiffWithinAt
    contMDiffOn_invFun := by
      intro q hq
      exact (contMDiffAt_extChartAt' (I := 𝓡 4) (n := ∞) (x := a) hq.1).contMDiffWithinAt }

theorem originalRegularLocalChart_mem (a : ASDGeometry.Complement S.completion)
    (x : Model 4) (hx : x ∈ originalRegularDomain S a) :
    x ∈ (originalRegularLocalChart S a).source := ⟨hx.1, hx⟩

theorem originalRegularLocalChart_source (a : ASDGeometry.Complement S.completion) :
    (originalRegularLocalChart S a).source ⊆ originalNativeOffAxisSet S (Sum.inr a) := by
  intro x hx
  exact ⟨hx.2, (originalRegularPoint S a x).property⟩

theorem originalRegularLocalChart_projection (a : ASDGeometry.Complement S.completion)
    (x : Model 4) :
    (originalRegularLocalChart S a x).val = originalNativeProjection S (Sum.inr a) x := rfl

/-- A local inverse of the same original projection at every off-axis lift. -/
def originalNativeLocalChart (i : OriginalNativeChart S) (z : OriginalNativeOffAxis S i) :
    PartialDiffeomorph 𝓘(ℝ, Model 4) (𝓡 4) (Model 4)
      (ASDGeometry.Complement S.completion) ∞ := by
  cases i with
  | inl p => exact originalSingularLocalChart S p z
  | inr a => exact originalRegularLocalChart S a

theorem originalNativeLocalChart_mem (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    z.val ∈ (originalNativeLocalChart S i z).source := by
  cases i with
  | inl p => exact originalSingularLocalChart_mem S p z
  | inr a => exact originalRegularLocalChart_mem S a z.val z.property.1

theorem originalNativeLocalChart_source (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) :
    (originalNativeLocalChart S i z).source ⊆ originalNativeOffAxisSet S i := by
  cases i with
  | inl p => exact originalSingularLocalChart_source S p z
  | inr a => exact originalRegularLocalChart_source S a

theorem originalNativeLocalChart_projection (i : OriginalNativeChart S)
    (z : OriginalNativeOffAxis S i) (y : Model 4)
    (hy : y ∈ (originalNativeLocalChart S i z).source) :
    (originalNativeLocalChart S i z y).val = originalNativeProjection S i y := by
  cases i with
  | inl p => exact originalSingularLocalChart_projection S p z y hy
  | inr a => exact originalRegularLocalChart_projection S a y

#print axioms originalNormalCoordinatePartialDiffeomorph
#print axioms originalNativeLocalChart
#print axioms originalNativeLocalChart_mem
#print axioms originalNativeLocalChart_projection

end KnotHolonomy.P002I02
