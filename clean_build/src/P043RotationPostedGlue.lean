import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Literal gluing through two actual full-source smooth postings. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P043RotationPostedGlue
universe u v w a b c d e f
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type a} [TopologicalSpace H₁]
  {E₂ : Type b} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type c} [TopologicalSpace H₂]
  {M : Type d} [TopologicalSpace M] [ChartedSpace H M]
  {N₁ : Type e} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {N₂ : Type f} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  (I : ModelWithCorners ℝ E H)
  (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
  (L : PartialDiffeomorph I₁ I N₁ M ∞)
  (R : PartialDiffeomorph I₂ I N₂ M ∞)
  (hL : L.source=univ) (hR : R.source=univ)
  (hcover : L.target∪R.target=univ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (l : N₁→V) (r : N₂→V)
  (hmatch : ∀p q,L p=R q→l p=r q)

def value (p : M) : V := by
  classical
  exact if p∈L.target then l (L.symm p) else r (R.symm p)

include hL in
theorem value_left (p : N₁) : value I I₁ I₂ L R l r (L p)=l p := by
  have hp : p∈L.source := hL ▸ mem_univ p
  simp only [value,if_pos (L.map_source hp)]
  exact congrArg l (L.left_inv hp)

include hL hR hmatch in
theorem value_right (q : N₂) : value I I₁ I₂ L R l r (R q)=r q := by
  classical
  have hq : q∈R.source := hR ▸ mem_univ q
  by_cases h : R q∈L.target
  · simp only [value,if_pos h]
    exact hmatch (L.symm (R q)) q (L.right_inv h)
  · simp only [value,if_neg h]
    exact congrArg r (R.left_inv hq)

include hL hR hcover hmatch in
theorem smooth (hl : ContMDiff I₁ 𝓘(ℝ,V) ∞ l)
    (hr : ContMDiff I₂ 𝓘(ℝ,V) ∞ r) :
    ContMDiff I 𝓘(ℝ,V) ∞ (value I I₁ I₂ L R l r) := by
  intro p
  have hp : p∈L.target∪R.target := hcover ▸ mem_univ p
  rcases hp with hp | hp
  · have hs := (hl (L.symm p)).comp p
      (L.symm.contMDiffOn_toFun.contMDiffAt (L.open_target.mem_nhds hp))
    apply hs.congr_of_eventuallyEq
    filter_upwards [L.open_target.mem_nhds hp] with q hq
    simp only [value,if_pos hq,Function.comp_apply]
  · have hs := (hr (R.symm p)).comp p
      (R.symm.contMDiffOn_toFun.contMDiffAt (R.open_target.mem_nhds hp))
    apply hs.congr_of_eventuallyEq
    filter_upwards [R.open_target.mem_nhds hp] with q hq
    change value I I₁ I₂ L R l r q=r (R.symm q)
    exact (congrArg (value I I₁ I₂ L R l r) (R.right_inv hq)).symm.trans
      (value_right I I₁ I₂ L R hL hR l r hmatch (R.symm q))

end KnotHolonomy.P043RotationPostedGlue
