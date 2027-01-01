/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license, preserved with the pinned source.
The inclusion proof is the same selected OpenSubset argument preserved in
SourceOpenOrientationDescent, at regularity infinity. Upstream commit:
d2083f0f1dd2136d02467ba36efbbe1af612e89c.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Literal smooth open inclusions and their smooth local inverses. This
supplies the nested ordinary-piece maps used in the actual metric gluing.
It contains no metric or operator hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceOpenInclusionSmooth001

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def openInclusionPartialDiffeomorph (U : TopologicalSpace.Opens M) (a : U) :
    PartialDiffeomorph I I U M ∞ := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨a⟩
  exact
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := fun y hy => by
        refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 ?_
        exact contMDiffWithinAt_id.congr (fun z hz => e.right_inv hz) (e.right_inv hy) }

theorem openInclusionPartialDiffeomorph_apply (U : TopologicalSpace.Opens M) (a p : U) :
    openInclusionPartialDiffeomorph I U a p = p.val := rfl

theorem openInclusionPartialDiffeomorph_source (U : TopologicalSpace.Opens M) (a : U) :
    (openInclusionPartialDiffeomorph I U a).source = univ := rfl

theorem openInclusionPartialDiffeomorph_target (U : TopologicalSpace.Opens M) (a : U) :
    (openInclusionPartialDiffeomorph I U a).target = (U : Set M) := by
  change (U.openPartialHomeomorphSubtypeCoe ⟨a⟩).target = (U : Set M)
  simp only [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem openInclusionPartialDiffeomorph_inverse (U : TopologicalSpace.Opens M) (a p : U) :
    (openInclusionPartialDiffeomorph I U a).symm p.val = p :=
  (openInclusionPartialDiffeomorph I U a).left_inv (mem_univ p)

theorem openInclusion_isLocalDiffeomorph_smooth (U : TopologicalSpace.Opens M) :
    IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) := fun p =>
  (openInclusionPartialDiffeomorph I U p).isLocalDiffeomorphAt I I ∞ (mem_univ p)

#print axioms openInclusionPartialDiffeomorph
#print axioms openInclusion_isLocalDiffeomorph_smooth
end KnotHolonomy.ContractRevision20261110.SourceOpenInclusionSmooth001
