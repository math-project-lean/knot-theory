import SC24CellFaces
import SC24CellNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal SC20Actual

/-- The literal degreewise product of the supplied original simplicial
set. Its chains below use the unchanged rational coefficient object. -/
def productSSet (S : SSet.{0}) : SSet.{0} where
  obj m := S.obj m × S.obj m
  map f := TypeCat.ofHom (fun z => (S.map f z.1,S.map f z.2))
  map_id m := by
    ext z <;> simp only [S.map_id] <;> rfl
  map_comp f g := by
    ext z <;> simp only [S.map_comp] <;> rfl

def pairGenerator (S : SSet.{0}) (k : ℕ) (s t : S _⦋k⦌) :
    ((productSSet S).chainComplex rationalCoeff).X k :=
  ((productSSet S).ιChainComplex (R := rationalCoeff) (s,t)).hom (ULift.up (1 : ℚ))

theorem pairGenerator_boundary (S : SSet.{0}) (k : ℕ) (s t : S _⦋k+1⦌) :
    (((productSSet S).chainComplex rationalCoeff).d (k+1) k).hom
      (pairGenerator S (k+1) s t) =
      ∑ i : Fin (k+2), (-1 : ℤ)^i.val • pairGenerator S k
        (S.map (SimplexCategory.δ i).op s) (S.map (SimplexCategory.δ i).op t) := by
  have h := ConcreteCategory.congr_hom
    (SSet.ιChainComplex_d (R := rationalCoeff) (X := productSSet S) (x := (s,t)))
    (ULift.up (1 : ℚ))
  simp only [ModuleCat.hom_sum,LinearMap.sum_apply] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rfl

def realizedCell (S : SSet.{0}) (m k : ℕ) (s : S _⦋m⦌) (c : Universal.Cell) :
    ((productSSet S).chainComplex rationalCoeff).X k :=
  if hc : Valid m k c then pairGenerator S k
    (realizeCell S m k s c hc false) (realizeCell S m k s c hc true) else 0

def realizedChain (S : SSet.{0}) (m k : ℕ) (s : S _⦋m⦌) :
    Universal.Chain →+ ((productSSet S).chainComplex rationalCoeff).X k :=
  FreeAbelianGroup.lift (realizedCell S m k s)

theorem realizedChain_valid (S : SSet.{0}) (m k : ℕ) (s : S _⦋m⦌)
    (c : Universal.Cell) (hc : Valid m k c) :
    realizedChain S m k s (simplex c) = pairGenerator S k
      (realizeCell S m k s c hc false) (realizeCell S m k s c hc true) := by
  simp [realizedChain,simplex,realizedCell,hc]

theorem realizedChain_boundary_cell (S : SSet.{0}) (m k : ℕ) (s : S _⦋m⦌)
    (c : Universal.Cell) (hc : Valid m (k+1) c) :
    realizedChain S m k s (boundaryCell c) =
      (((productSSet S).chainComplex rationalCoeff).d (k+1) k).hom
        (realizedChain S m (k+1) s (simplex c)) := by
  rw [realizedChain_valid S m (k+1) s c hc,pairGenerator_boundary,
    boundaryCell_eq_delete,map_sum,hc.1,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,realizedChain_valid S m k s _ (valid_eraseIdx m k c hc i)]
  congr 1
  exact congrArg₂ (pairGenerator S k)
    (realizeCell_eraseIdx S m k s c hc i false)
    (realizeCell_eraseIdx S m k s c hc i true)

theorem realizedChain_boundary (S : SSet.{0}) (m k : ℕ) (s : S _⦋m⦌)
    (c : Universal.Chain) (hc : c ∈ Good m (k+1)) :
    realizedChain S m k s (boundary c) =
      (((productSSet S).chainComplex rationalCoeff).d (k+1) k).hom
        (realizedChain S m (k+1) s c) := by
  apply good_evaluation_congr m (k+1)
    ((realizedChain S m k s).comp boundary)
    (((((productSSet S).chainComplex rationalCoeff).d (k+1) k).hom.toAddMonoidHom).comp
      (realizedChain S m (k+1) s)) _ c hc
  intro t ht
  change realizedChain S m k s (boundary (simplex t)) = _
  rw [boundary_simplex]
  exact realizedChain_boundary_cell S m k s t ht

theorem realizedChain_mapFace (S : SSet.{0}) (m k : ℕ) (s : S _⦋m+1⦌)
    (i : Fin (m+2)) (c : Universal.Chain) (hc : c ∈ Good m k) :
    realizedChain S (m+1) k s (mapVertices (faceVertex i.val) c) =
      realizedChain S m k (S.map (SimplexCategory.δ i).op s) c := by
  apply good_evaluation_congr m k
    ((realizedChain S (m+1) k s).comp (mapVertices (faceVertex i.val)))
    (realizedChain S m k (S.map (SimplexCategory.δ i).op s)) _ c hc
  intro t ht
  change realizedChain S (m+1) k s (mapVertices (faceVertex i.val) (simplex t)) = _
  rw [mapVertices_simplex,realizedChain_valid S (m+1) k s _ (valid_mapFace m k t ht i.val),
    realizedChain_valid S m k _ t ht]
  exact congrArg₂ (pairGenerator S k)
    (realizeCell_mapFace S m k s t ht i false)
    (realizeCell_mapFace S m k s t ht i true)

/-- The explicit universal prism is an actual chain homotopy in the
original unnormalized rational chains of the simplicial product. -/
theorem actual_product_prism_boundary (S : SSet.{0}) (s : S _⦋4⦌) :
    (((productSSet S).chainComplex rationalCoeff).d 5 4).hom (realizedChain S 4 5 s (prism 4)) =
      realizedChain S 4 4 s (diagonal 4) -
      realizedChain S 4 4 s (alexanderWhitneyDiagonal 4) -
      ∑ i : Fin 5, (-1 : ℤ)^i.val • realizedChain S 3 4
        (S.map (SimplexCategory.δ i).op s) (prism 3) := by
  rw [← realizedChain_boundary S 4 4 s (prism 4) prism_good_four,prism_boundary_four]
  rw [map_sub,defect,map_sub]
  congr 1
  unfold faceSum
  rw [map_sum,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,realizedChain_mapFace S 3 4 s i (prism 3) prism_good_three]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
