import SC24ActualCallSites

/-! Literal external cup and diagonal evaluation on the original simplicial
product.  This binds the SC24 prism to a concrete cross cochain. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
open SC20Actual SC22 SC24

def productProjection (S : SSet.{0}) (right : Bool) : productSSet S ⟶ S where
  app _ := TypeCat.ofHom (fun z => if right then z.2 else z.1)
  naturality _ _ _ := by cases right <;> rfl

def diagonalMorphism (S : SSet.{0}) : S ⟶ productSSet S where
  app _ := TypeCat.ofHom (fun z => (z,z))
  naturality _ _ _ := rfl

def actualCrossCup (S : SSet.{0}) (p q : ℕ) (a : Cochain S p) (b : Cochain S q) :
    Cochain (productSSet S) (p+q) :=
  awCup (productSSet S) p q
    (cochainPullback (productProjection S false) p a)
    (cochainPullback (productProjection S true) q b)

theorem actualCrossCup_simplex (S : SSet.{0}) (p q : ℕ)
    (a : Cochain S p) (b : Cochain S q) (s t : S _⦋p+q⦌) :
    simplexValue (productSSet S) (p+q) (actualCrossCup S p q a b) (s,t) =
      simplexValue S p a (front S p q s) * simplexValue S q b (back S p q t) := by
  rw [actualCrossCup, awCup_simplex, simplexValue_pullback, simplexValue_pullback]
  rfl

theorem cochainPullback_closed {S T : SSet.{0}} (f : S ⟶ T) (k : ℕ)
    (a : Cochain T k) (ha : cochainD T k a = 0) :
    cochainD S k (cochainPullback f k a) = 0 := by
  change (T.chainComplex rationalCoeff).d (k+1) k ≫ a = 0 at ha
  change (S.chainComplex rationalCoeff).d (k+1) k ≫
    (SSet.chainComplexMap f rationalCoeff).f k ≫ a = 0
  rw [← Category.assoc, ← (SSet.chainComplexMap f rationalCoeff).comm (k+1) k,
    Category.assoc, ha, comp_zero]

theorem actualCrossCup_closed (S : SSet.{0}) (a b : Cochain S 2)
    (ha : cochainD S 2 a = 0) (hb : cochainD S 2 b = 0) :
    cochainD (productSSet S) 4 (actualCrossCup S 2 2 a b) = 0 :=
  finiteCup_closed (productSSet S) (2 : Fin 5) (2 : Fin 5) _ _
    (cochainPullback_closed _ 2 a ha) (cochainPullback_closed _ 2 b hb)

theorem actualCrossCup_diagonal_pullback (S : SSet.{0}) (p q : ℕ)
    (a : Cochain S p) (b : Cochain S q) :
    cochainPullback (diagonalMorphism S) (p+q) (actualCrossCup S p q a b) =
      awCup S p q a b := by
  apply SC28ComplexPairing.cochain_ext_simplex S (p+q)
  intro s
  rw [simplexValue_pullback]
  exact (actualCrossCup_simplex S p q a b s s).trans (awCup_simplex S p q a b s).symm

private theorem diagonal_cell_map (right : Bool) :
    Universal.cellMap 4 4 ((List.range 5).map (fun j => (j,j))) (by decide) right =
      𝟙 ⦋4⦌ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  fin_cases i <;> cases right <;> rfl

theorem diagonalOperator_generator (S : SSet.{0}) (s : S _⦋4⦌) :
    (diagonalOperator S 4).hom (chainGenerator S 4 s) = pairGenerator S 4 s s := by
  rw [diagonalOperator, operatorOfValues_generator]
  change realizedChain S 4 4 s
    (Universal.simplex ((List.range 5).map (fun j => (j,j)))) = _
  rw [realizedChain_valid S 4 4 s _ (by decide)]
  have he (right : Bool) : Universal.realizeCell S 4 4 s
      ((List.range 5).map (fun j => (j,j))) (by decide) right = s := by
    unfold Universal.realizeCell
    rw [diagonal_cell_map, op_id, S.map_id]
    rfl
  rw [he false, he true]

theorem actualCrossCup_diagonal_evaluation (S : SSet.{0})
    (a b : Cochain S 2) (z : (S.chainComplex rationalCoeff).X 4) :
    (actualCrossCup S 2 2 a b).hom ((diagonalOperator S 4).hom z) =
      (awCup S 2 2 a b).hom z := by
  have h : diagonalOperator S 4 ≫ actualCrossCup S 2 2 a b = awCup S 2 2 a b := by
    apply chain_hom_ext_generator S 4
    intro s
    change (actualCrossCup S 2 2 a b).hom
      ((diagonalOperator S 4).hom (chainGenerator S 4 s)) = _
    rw [diagonalOperator_generator]
    exact (actualCrossCup_simplex S 2 2 a b s s).trans (awCup_simplex S 2 2 a b s).symm
  exact ConcreteCategory.congr_hom h z

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG07
