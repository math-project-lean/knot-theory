import OX07PairIntegration

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open Set CategoryTheory Manifold
open scoped Simplicial BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 Universal SC22 SC22R1

variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M) (I : OX04Input N)

def topCellValue (m : ℕ) (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋m⦌) (c : Universal.Cell) : ℂ :=
  if hc : Valid m 4 c then
    topPairIntegral N I p a b
      (realizeCell (nativeSSet N) m 4 s c hc false)
      (realizeCell (nativeSSet N) m 4 s c hc true)
  else 0

def topCellEvaluation (m : ℕ) (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋m⦌) : Universal.Chain →+ ℂ :=
  FreeAbelianGroup.lift (topCellValue N I m p a b s)

@[simp] theorem topCellEvaluation_simplex (m : ℕ) (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋m⦌) (c : Universal.Cell) :
    topCellEvaluation N I m p a b s (simplex c) = topCellValue N I m p a b s c := by
  simp [topCellEvaluation,simplex]

theorem topCellEvaluation_valid (m : ℕ) (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋m⦌) (c : Universal.Cell) (hc : Valid m 4 c) :
    topCellEvaluation N I m p a b s (simplex c) =
      topPairIntegral N I p a b
        (realizeCell (nativeSSet N) m 4 s c hc false)
        (realizeCell (nativeSSet N) m 4 s c hc true) := by
  rw [topCellEvaluation_simplex]
  simp only [topCellValue,dif_pos hc]

theorem topCellEvaluation_boundary (m : ℕ) (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (ha : Closed N a)
    (hb : Closed N b)
    (s : (nativeSSet N) _⦋m⦌) (c : Universal.Cell) (hc : Valid m 5 c) :
    topCellEvaluation N I m p a b s (boundaryCell c) = 0 := by
  rw [boundaryCell_eq_delete, map_sum]
  simp only [map_zsmul]
  rw [hc.1,Finset.sum_range]
  convert topPairIntegral_stokes N I p a b ha hb
    (realizeCell (nativeSSet N) m 5 s c hc false)
    (realizeCell (nativeSSet N) m 5 s c hc true) using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [topCellEvaluation_valid N I m p a b s _ (valid_eraseIdx m 4 c hc i)]
  rw [realizeCell_eraseIdx,realizeCell_eraseIdx]
  rfl

theorem topCellEvaluation_mapFace (m : ℕ) (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋m+1⦌) (c : Universal.Chain)
    (hc : c ∈ Good m 4) (i : Fin (m+2)) :
    topCellEvaluation N I (m+1) p a b s (mapVertices (faceVertex i.val) c) =
      topCellEvaluation N I m p a b
        ((nativeSSet N).map (SimplexCategory.δ i).op s) c := by
  apply good_evaluation_congr m 4
    ((topCellEvaluation N I (m+1) p a b s).comp (mapVertices (faceVertex i.val)))
    (topCellEvaluation N I m p a b
      ((nativeSSet N).map (SimplexCategory.δ i).op s)) _ c hc
  intro t ht
  change topCellEvaluation N I (m+1) p a b s (mapVertices (faceVertex i.val) (simplex t)) = _
  rw [mapVertices_simplex,
    topCellEvaluation_valid N I (m+1) p a b s _ (valid_mapFace m 4 t ht i.val),
    topCellEvaluation_valid N I m p a b _ t ht,
    realizeCell_mapFace,realizeCell_mapFace]

/-- Literal integral over the fixed universal affine four-prism on a
three-simplex. Its input forms are invariant families on the original native atlas. -/
def topPrismValue (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (s : (nativeSSet N) _⦋3⦌) : ℂ :=
  topCellEvaluation N I 3 p a b s (prism 3)

/-- Original invariant closed forms evaluated on the universal prism give the
explicit ordered-face coboundary before the diagonal/shuffle readbacks. -/
theorem universal_top_prism_integral (p : Fin 5) (a : InvariantForm N p.val)
    (b : InvariantForm N (4-p.val))
    (ha : Closed N a)
    (hb : Closed N b)
    (s : (nativeSSet N) _⦋4⦌) :
    topCellEvaluation N I 4 p a b s (diagonal 4) -
        topCellEvaluation N I 4 p a b s (alexanderWhitneyDiagonal 4) =
      ∑ i : Fin 5, (-1 : ℤ)^i.val • topPrismValue N I p a b
        ((nativeSSet N).map (SimplexCategory.δ i).op s) := by
  have hclosed := good_closed_evaluation 4 5 (topCellEvaluation N I 4 p a b s)
    (topCellEvaluation_boundary N I 4 p a b ha hb s) (prism 4) prism_good_four
  rw [evaluate_prism_four _ hclosed]
  simp only [faceSum,map_sum,map_zsmul]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact topCellEvaluation_mapFace N I 3 p a b s (prism 3) prism_good_three i

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
