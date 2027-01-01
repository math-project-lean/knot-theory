import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Genuine partial diffeomorphisms for open inclusions and products.
These are the actual inclusion maps, including their smooth inverses on
the specified open range. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace P053.OpenSubtypeDiffeomorph

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈
variable {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type u₂} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type u₃} [TopologicalSpace H] {H' : Type u₄} [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  {M : Type u₅} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type u₆} [TopologicalSpace N] [ChartedSpace H' N]

def inclusion (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    PartialDiffeomorph I I U M ∞ := by
  let e := U.openPartialHomeomorphSubtypeCoe hU
  refine
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := ?_ }
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target x).mp
  have he : (Subtype.val ∘ e.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  exact (contMDiffAt_id.congr_of_eventuallyEq he).contMDiffWithinAt

@[simp] theorem inclusion_apply (U : TopologicalSpace.Opens M) (hU : Nonempty U) (x : U) :
    inclusion I U hU x = x.val := rfl

@[simp] theorem inclusion_source (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (inclusion I U hU).source = univ := rfl

@[simp] theorem inclusion_target (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    (inclusion I U hU).target = U :=
  U.openPartialHomeomorphSubtypeCoe_target hU

variable {M' : Type u₇} [TopologicalSpace M'] [ChartedSpace H M']
  {N' : Type u₈} [TopologicalSpace N'] [ChartedSpace H' N']

def product (e : PartialDiffeomorph I I M M' ∞)
    (f : PartialDiffeomorph J J N N' ∞) :
    PartialDiffeomorph (I.prod J) (I.prod J) (M × N) (M' × N') ∞ where
  toPartialEquiv := (e.toOpenPartialHomeomorph.prod f.toOpenPartialHomeomorph).toPartialEquiv
  open_source := e.open_source.prod f.open_source
  open_target := e.open_target.prod f.open_target
  contMDiffOn_toFun := e.contMDiffOn_toFun.prodMap f.contMDiffOn_toFun
  contMDiffOn_invFun := e.contMDiffOn_invFun.prodMap f.contMDiffOn_invFun

@[simp] theorem product_apply (e : PartialDiffeomorph I I M M' ∞)
    (f : PartialDiffeomorph J J N N' ∞) (p : M × N) :
    product I J e f p = (e p.1,f p.2) := rfl

@[simp] theorem product_source (e : PartialDiffeomorph I I M M' ∞)
    (f : PartialDiffeomorph J J N N' ∞) :
    (product I J e f).source = e.source ×ˢ f.source := rfl

@[simp] theorem product_target (e : PartialDiffeomorph I I M M' ∞)
    (f : PartialDiffeomorph J J N N' ∞) :
    (product I J e f).target = e.target ×ˢ f.target := rfl

#print axioms inclusion
#print axioms product
end P053.OpenSubtypeDiffeomorph
