import SC24TopPairIntegration
import SC24CellNaturality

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal SC22 SC22R1
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def topCellValue (m : ℕ) (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (c : Universal.Cell) : ℂ :=
  if hc : Valid m 4 c then
    topPairIntegral x d n hn p a b
      (realizeCell (actualSmoothSingular x d n hn) m 4 s c hc false)
      (realizeCell (actualSmoothSingular x d n hn) m 4 s c hc true)
  else 0

def topCellEvaluation (m : ℕ) (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) : Universal.Chain →+ ℂ :=
  FreeAbelianGroup.lift (topCellValue x d n hn m p a b s)

@[simp] theorem topCellEvaluation_simplex (m : ℕ) (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (c : Universal.Cell) :
    topCellEvaluation x d n hn m p a b s (simplex c) = topCellValue x d n hn m p a b s c := by
  simp [topCellEvaluation,simplex]

theorem topCellEvaluation_valid (m : ℕ) (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (c : Universal.Cell) (hc : Valid m 4 c) :
    topCellEvaluation x d n hn m p a b s (simplex c) =
      topPairIntegral x d n hn p a b
        (realizeCell (actualSmoothSingular x d n hn) m 4 s c hc false)
        (realizeCell (actualSmoothSingular x d n hn) m 4 s c hc true) := by
  rw [topCellEvaluation_simplex]
  simp only [topCellValue,dif_pos hc]

theorem topCellEvaluation_boundary (m : ℕ) (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) p.val a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) (4-p.val) b = 0)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (c : Universal.Cell) (hc : Valid m 5 c) :
    topCellEvaluation x d n hn m p a b s (boundaryCell c) = 0 := by
  rw [boundaryCell_eq_delete, map_sum]
  simp only [map_zsmul]
  rw [hc.1,Finset.sum_range]
  convert topPairIntegral_stokes x d n hn p a b ha hb
    (realizeCell (actualSmoothSingular x d n hn) m 5 s c hc false)
    (realizeCell (actualSmoothSingular x d n hn) m 5 s c hc true) using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [topCellEvaluation_valid x d n hn m p a b s _ (valid_eraseIdx m 4 c hc i)]
  rw [realizeCell_eraseIdx,realizeCell_eraseIdx]
  rfl

theorem topCellEvaluation_mapFace (m : ℕ) (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋m+1⦌) (c : Universal.Chain)
    (hc : c ∈ Good m 4) (i : Fin (m+2)) :
    topCellEvaluation x d n hn (m+1) p a b s (mapVertices (faceVertex i.val) c) =
      topCellEvaluation x d n hn m p a b
        ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s) c := by
  apply good_evaluation_congr m 4
    ((topCellEvaluation x d n hn (m+1) p a b s).comp (mapVertices (faceVertex i.val)))
    (topCellEvaluation x d n hn m p a b
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s)) _ c hc
  intro t ht
  change topCellEvaluation x d n hn (m+1) p a b s (mapVertices (faceVertex i.val) (simplex t)) = _
  rw [mapVertices_simplex,
    topCellEvaluation_valid x d n hn (m+1) p a b s _ (valid_mapFace m 4 t ht i.val),
    topCellEvaluation_valid x d n hn m p a b _ t ht,
    realizeCell_mapFace,realizeCell_mapFace]

/-- Literal integral over the fixed universal affine four-prism on a
three-simplex. Its input forms are the original filled native forms. -/
def topPrismValue (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (s : (actualSmoothSingular x d n hn) _⦋3⦌) : ℂ :=
  topCellEvaluation x d n hn 3 p a b s (prism 3)

/-- Original closed forms evaluated on the universal prism give the
explicit ordered-face coboundary before the diagonal/shuffle readbacks. -/
theorem universal_top_prism_integral (p : Fin 5) (a : SC01.OmegaF x d n hn p.val)
    (b : SC01.OmegaF x d n hn (4-p.val))
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) p.val a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) (4-p.val) b = 0)
    (s : (actualSmoothSingular x d n hn) _⦋4⦌) :
    topCellEvaluation x d n hn 4 p a b s (diagonal 4) -
        topCellEvaluation x d n hn 4 p a b s (alexanderWhitneyDiagonal 4) =
      ∑ i : Fin 5, (-1 : ℤ)^i.val • topPrismValue x d n hn p a b
        ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s) := by
  have hclosed := good_closed_evaluation 4 5 (topCellEvaluation x d n hn 4 p a b s)
    (topCellEvaluation_boundary x d n hn 4 p a b ha hb s) (prism 4) prism_good_four
  rw [evaluate_prism_four _ hclosed]
  simp only [faceSum,map_sum,map_zsmul]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact topCellEvaluation_mapFace x d n hn 3 p a b s (prism 3) prism_good_three i

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
