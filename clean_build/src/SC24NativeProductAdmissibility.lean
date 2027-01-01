import SC24ActualProductPrism

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set CategoryTheory Convexity
open scoped Simplicial ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal

abbrev nativeSSet {M : Type} [TopologicalSpace M] (A : NativeAtlasData M) : SSet.{0} :=
  (AD01Reentry1013.nativeSingular A).toSSet

/-- Local product-chart admissibility keeps both literal chart projections
of the original native atlas; it makes no ordinary-axis smoothness claim. -/
def NativeProductAdmissible {M : Type} [TopologicalSpace M] (A : NativeAtlasData M) (k : ℕ)
    (s t : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌) : Prop :=
  ∀ z : StdSimplex ℝ (Fin (k+1)), ∃ i j, ∃ U : Set (Fin (k+1) → ℝ),
    IsOpen U ∧ (fun a => z.weights a) ∈ U ∧
    ∃ F : (Fin (k+1) → ℝ) → A.Model × A.Model,
      ContDiffOn ℝ ∞ F U ∧ MapsTo F U (A.domain i ×ˢ A.domain j) ∧
      ∀ w : StdSimplex ℝ (Fin (k+1)), (fun a => w.weights a) ∈ U →
        (A.projection i (F (fun a => w.weights a)).1,
         A.projection j (F (fun a => w.weights a)).2) =
          ((TopCat.toSSetObjEquiv (TopCat.of M) _ s) w,
           (TopCat.toSSetObjEquiv (TopCat.of M) _ t) w)

theorem native_product_admissible {M : Type} [TopologicalSpace M]
    (A : NativeAtlasData M) (k : ℕ)
    (s t : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌)
    (hs : AD01Reentry1013.nativeSmooth A (Opposite.op ⦋k⦌) s)
    (ht : AD01Reentry1013.nativeSmooth A (Opposite.op ⦋k⦌) t) :
    NativeProductAdmissible A k s t := by
  intro z
  obtain ⟨i,U,hU,hzU,F,hF,hFm,hFv⟩ := hs z
  obtain ⟨j,V,hV,hzV,G,hG,hGm,hGv⟩ := ht z
  refine ⟨i,j,U ∩ V,hU.inter hV,⟨hzU,hzV⟩,fun y => (F y,G y),
    (hF.mono inter_subset_left).prodMk (hG.mono inter_subset_right),?_,?_⟩
  · intro y hy
    exact ⟨hFm hy.1,hGm hy.2⟩
  · intro w hw
    exact Prod.ext (hFv w hw.1) (hGv w hw.2)

theorem native_cell_product_admissible {M : Type} [TopologicalSpace M]
    (A : NativeAtlasData M) (m k : ℕ) (s : (nativeSSet A) _⦋m⦌)
    (c : Universal.Cell) (hc : Valid m k c) :
    NativeProductAdmissible A k
      (realizeCell (nativeSSet A) m k s c hc false).val
      (realizeCell (nativeSSet A) m k s c hc true).val :=
  native_product_admissible A k _ _
    (realizeCell (nativeSSet A) m k s c hc false).property
    (realizeCell (nativeSSet A) m k s c hc true).property

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
