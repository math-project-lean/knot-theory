import SC24LowerPairIntegration
import SC24LowerPrismSupport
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

def lowerCellValue (m : ℕ) (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (c : Universal.Cell) : ℂ :=
  if hc : Valid m l.degree c then
    lowerPairIntegral x d n hn l a b
      (realizeCell (actualSmoothSingular x d n hn) m l.degree s c hc false)
      (realizeCell (actualSmoothSingular x d n hn) m l.degree s c hc true)
  else 0

def lowerCellEvaluation (m : ℕ) (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) : Universal.Chain →+ ℂ :=
  FreeAbelianGroup.lift (lowerCellValue x d n hn m l a b s)

@[simp] theorem lowerCellEvaluation_simplex (m : ℕ) (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (c : Universal.Cell) :
    lowerCellEvaluation x d n hn m l a b s (simplex c) = lowerCellValue x d n hn m l a b s c := by
  simp [lowerCellEvaluation,simplex]

theorem lowerCellEvaluation_valid (m : ℕ) (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (c : Universal.Cell) (hc : Valid m l.degree c) :
    lowerCellEvaluation x d n hn m l a b s (simplex c) =
      lowerPairIntegral x d n hn l a b
        (realizeCell (actualSmoothSingular x d n hn) m l.degree s c hc false)
        (realizeCell (actualSmoothSingular x d n hn) m l.degree s c hc true) := by
  rw [lowerCellEvaluation_simplex]
  simp only [lowerCellValue,dif_pos hc]

theorem lowerCellEvaluation_boundary (m : ℕ) (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) l.left a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) l.right b = 0)
    (s : (actualSmoothSingular x d n hn) _⦋m⦌) (c : Universal.Cell) (hc : Valid m (l.degree+1) c) :
    lowerCellEvaluation x d n hn m l a b s (boundaryCell c) = 0 := by
  rw [boundaryCell_eq_delete, map_sum]
  simp only [map_zsmul]
  rw [hc.1,Finset.sum_range]
  convert lowerPairIntegral_stokes x d n hn l a b ha hb
    (realizeCell (actualSmoothSingular x d n hn) m (l.degree+1) s c hc false)
    (realizeCell (actualSmoothSingular x d n hn) m (l.degree+1) s c hc true) using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [lowerCellEvaluation_valid x d n hn m l a b s _ (valid_eraseIdx m l.degree c hc i)]
  rw [realizeCell_eraseIdx,realizeCell_eraseIdx]
  rfl

theorem lowerCellEvaluation_mapFace (m : ℕ) (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋m+1⦌) (c : Universal.Chain)
    (hc : c ∈ Good m l.degree) (i : Fin (m+2)) :
    lowerCellEvaluation x d n hn (m+1) l a b s (mapVertices (faceVertex i.val) c) =
      lowerCellEvaluation x d n hn m l a b
        ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s) c := by
  apply good_evaluation_congr m l.degree
    ((lowerCellEvaluation x d n hn (m+1) l a b s).comp (mapVertices (faceVertex i.val)))
    (lowerCellEvaluation x d n hn m l a b
      ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s)) _ c hc
  intro t ht
  change lowerCellEvaluation x d n hn (m+1) l a b s (mapVertices (faceVertex i.val) (simplex t)) = _
  rw [mapVertices_simplex,
    lowerCellEvaluation_valid x d n hn (m+1) l a b s _ (valid_mapFace m l.degree t ht i.val),
    lowerCellEvaluation_valid x d n hn m l a b _ t ht,
    realizeCell_mapFace,realizeCell_mapFace]

/-- Literal integral over the fixed universal affine four-prism on a
three-simplex. Its input forms are the original filled native forms. -/
def lowerPrismValue (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (s : (actualSmoothSingular x d n hn) _⦋l.pred⦌) : ℂ :=
  lowerCellEvaluation x d n hn l.pred l a b s (prism l.pred)

/-- Original closed forms evaluated on the universal prism give the
explicit ordered-face coboundary before the diagonal/shuffle readbacks. -/
theorem universal_lower_prism_integral (l : LowerSplit) (a : SC01.OmegaF x d n hn l.left)
    (b : SC01.OmegaF x d n hn l.right)
    (ha : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) l.left a = 0)
    (hb : letI := capFilledChartedSpace x d n hn; letI := capFilledIsManifold x d n hn;
      SC01.nativeD (𝓡∂4) l.right b = 0)
    (s : (actualSmoothSingular x d n hn) _⦋l.degree⦌) :
    lowerCellEvaluation x d n hn l.degree l a b s (diagonal l.degree) -
        lowerCellEvaluation x d n hn l.degree l a b s (alexanderWhitneyDiagonal l.degree) =
      ∑ i : Fin (l.degree+1), (-1 : ℤ)^i.val • lowerPrismValue x d n hn l a b
        ((actualSmoothSingular x d n hn).map (SimplexCategory.δ i).op s) := by
  have hclosed := good_closed_evaluation l.degree (l.degree+1) (lowerCellEvaluation x d n hn l.degree l a b s)
    (lowerCellEvaluation_boundary x d n hn l.degree l a b ha hb s) (prism l.degree) (lower_prism_good l)
  rw [evaluate_lower_prism l _ hclosed]
  simp only [faceSum,map_sum,map_zsmul]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact lowerCellEvaluation_mapFace x d n hn l.pred l a b s (prism l.pred) (lower_prev_prism_good l) i

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
