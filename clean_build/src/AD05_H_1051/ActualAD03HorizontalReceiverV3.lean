import AD05_H_1051.ActualAugmentedRowReadbackV3
import AD05_H_1051.ActualOrderedSupportSquare
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits Manifold
open scoped Simplicial BigOperators Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD01Reentry1013 AD02Reentry1015 AD03Reentry1023

/-- The actual accepted AD03 iterate is read into the original augmented row;
both its augmented H identity and the positive-row identity of its actual
H-image are consumed. No new smallness or total-comparison hypothesis. -/
theorem actual_ad03_horizontal_receiver {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y)
 {m : ℕ} (U : Fin m → Set Y) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
 (q : ℕ) (c : (chains (nativeSingular A)).X q) :
 let K := nativeSingular A
 let hK : AffineClosed K := native_affine_closed SC20.actual AD01Data.actual A
 ∃ N, ∀ j ≥ N, ∃ d : actualOrderedRow K U 0 q,
  ((smallChainForget K U).f q).hom ((actualRowAugmentationReadback K U q).hom d) = sdIter K hK q j c ∧
  (actualHorizontalHomotopy K U 0 q ≫ actualHorizontalBoundary K U 0 q).hom d = d ∧
  (actualHorizontalHomotopy K U 1 q ≫ actualHorizontalBoundary K U 1 q +
   actualHorizontalBoundary K U 0 q ≫ actualHorizontalHomotopy K U 0 q).hom
    ((actualHorizontalHomotopy K U 0 q).hom d) = (actualHorizontalHomotopy K U 0 q).hom d := by
 let K := nativeSingular A
 obtain ⟨N,hN⟩ := (AD03Data.actual.native A).eventually_small U hU hcov q c
 refine ⟨N,fun j hj => ?_⟩
 obtain ⟨s,hs⟩ := hN j hj
 let d := (actualEmptyRowMap K U q).hom s
 refine ⟨d,?_,?_,?_⟩
 · have he : (actualRowAugmentationReadback K U q).hom ((actualEmptyRowMap K U q).hom s) = s :=
    ConcreteCategory.congr_hom (actual_empty_map_readback K U q) s
   change ((smallChainForget K U).f q).hom
    ((actualRowAugmentationReadback K U q).hom ((actualEmptyRowMap K U q).hom s)) = _
   rw [he]
   exact hs
 · exact ConcreteCategory.congr_hom (actual_augmented_row_contraction K U q) d
 · exact ConcreteCategory.congr_hom (actual_all_horizontal_contraction K U 0 q)
    ((actualHorizontalHomotopy K U 0 q).hom d)

/-- Actual native finite-index support-sum consumer, with no union-crossing chains. -/
theorem actual_native_horizontal_support_sum {Y : Type} [TopologicalSpace Y] (A : NativeAtlasData Y)
 {m : ℕ} (U : Fin m → Set Y) {J : Type} (t : Finset J) (B : J → Set Y) (n q : ℕ)
 (c : ∀ j, actualOrderedSupportRow (nativeSingular A) U (B j) n q) :
 (actualHorizontalHomotopy (nativeSingular A) U n q).hom
  (∑ j ∈ t, (actualOrderedSupportForget (nativeSingular A) U (B j) n q).hom (c j)) =
 ∑ j ∈ t, (actualOrderedSupportForget (nativeSingular A) U (B j) (n+1) q).hom
  ((actualOrderedSupportHomotopy (nativeSingular A) U (B j) n q).hom (c j)) :=
 actual_all_support_sum (nativeSingular A) U t B n q c
#print axioms actual_ad03_horizontal_receiver
#print axioms actual_native_horizontal_support_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
