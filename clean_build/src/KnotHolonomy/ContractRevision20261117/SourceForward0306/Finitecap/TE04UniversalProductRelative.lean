import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04UniversalProductHomotopy

/-! Exact source-only CP013. No import through historical AD07TE04;
the same relative quotient is the original sum of the two actual ranges. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
open TE03.PureAW
open AD07.Relative
open KnotHolonomy.Topology.SingularLoopClass

abbrev productChainOriginal (X Y : TopCat.{0}) := chainComplexQ (actualProduct X Y)

def originalLeftInclusion (X Y : TopCat.{0}) (A : Set X) :
    TopCat.toSSet.obj (actualProduct (originalSubspaceTop X A) Y) ⟶ TopCat.toSSet.obj (actualProduct X Y) :=
  TopCat.toSSet.map (actualProductMap (originalSubspaceInclusion X A) (𝟙 Y))

def originalRightInclusion (X Y : TopCat.{0}) (B : Set Y) :
    TopCat.toSSet.obj (actualProduct X (originalSubspaceTop Y B)) ⟶ TopCat.toSSet.obj (actualProduct X Y) :=
  TopCat.toSSet.map (actualProductMap (𝟙 X) (originalSubspaceInclusion Y B))

def originalRelativeProduct (X Y : TopCat.{0}) (A : Set X) (B : Set Y) :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  sumQuotient (originalLeftInclusion X Y A) (originalRightInclusion X Y B)

def originalRelativeProductπ (X Y : TopCat.{0}) (A : Set X) (B : Set Y) :
    productChainOriginal X Y ⟶ originalRelativeProduct X Y A B :=
  sumQuotientπ (originalLeftInclusion X Y A) (originalRightInclusion X Y B)

theorem originalRelativeProduct_literal (X Y : TopCat.{0}) (A : Set X) (B : Set Y) (k : ℕ) :
    (originalRelativeProduct X Y A B).X k =
      ModuleCat.of ℚ ((productChainOriginal X Y).X k ⧸ originalProductPieceSupport X Y A B k) := rfl

theorem originalRelativeProductπ_literal (X Y : TopCat.{0}) (A : Set X) (B : Set Y)
    (k : ℕ) (z : (productChainOriginal X Y).X k) :
    (originalRelativeProductπ X Y A B).f k z =
      (originalProductPieceSupport X Y A B k).mkQ z := rfl

private theorem originalRelativeProductDStable (X Y : TopCat.{0}) (A : Set X) (B : Set Y) :
    AD07.ImageQuotient.DifferentialStable (productChainOriginal X Y)
      (originalProductPieceSupport X Y A B) :=
  sumDifferentialStable (originalLeftInclusion X Y A) (originalRightInclusion X Y B)

private theorem originalShAW_preserves_piece (X Y : TopCat.{0}) (A : Set X) (B : Set Y) (i : ℕ)
    (z : (productChainOriginal X Y).X i) (hz : z ∈ originalProductPieceSupport X Y A B i) :
    (originalShAWMap X Y).f i z ∈ originalProductPieceSupport X Y A B i :=
  actualShuffleChainMap_preserves_tensorPieceSupport X Y A B i _
    (actualAWChainMap_preserves_productPieceSupport X Y A B i _ hz)

def originalRelativeShAW (X Y : TopCat.{0}) (A : Set X) (B : Set Y) :
    originalRelativeProduct X Y A B ⟶ originalRelativeProduct X Y A B :=
  AD07.ImageQuotient.map (productChainOriginal X Y) (originalProductPieceSupport X Y A B)
    (originalRelativeProductDStable X Y A B) (originalShAWMap X Y)
    (fun i z hz => originalShAW_preserves_piece X Y A B i z hz)

theorem originalRelativeShAW_π (X Y : TopCat.{0}) (A : Set X) (B : Set Y) :
    originalRelativeProductπ X Y A B ≫ originalRelativeShAW X Y A B =
      originalShAWMap X Y ≫ originalRelativeProductπ X Y A B :=
  AD07.ImageQuotient.π_map ..

/-- The actual universal K descends under the same old quotient map,
and gives an actual homotopy from the identity to original relative shAW. -/
def originalRelativeKHomotopy (X Y : TopCat.{0}) (A : Set X) (B : Set Y) :
    Homotopy (𝟙 (originalRelativeProduct X Y A B)) (originalRelativeShAW X Y A B) :=
  (Homotopy.ofEq (AD07.ImageQuotient.map_id (productChainOriginal X Y)
    (originalProductPieceSupport X Y A B) (originalRelativeProductDStable X Y A B)
    (fun i z hz => hz)).symm).trans
    (AD07.ImageQuotient.homotopy (productChainOriginal X Y)
      (originalProductPieceSupport X Y A B) (originalRelativeProductDStable X Y A B)
      (𝟙 (productChainOriginal X Y)) (originalShAWMap X Y)
      (fun _ _ hz => hz) (fun i z hz => originalShAW_preserves_piece X Y A B i z hz)
      (originalProductHomotopy X Y)
      (fun i j z hz => originalK_pieceSupport X Y A B i j z hz))

theorem originalRelativeK_π (X Y : TopCat.{0}) (A : Set X) (B : Set Y) (i j : ℕ) :
    (originalRelativeProductπ X Y A B).f i ≫
      (originalRelativeKHomotopy X Y A B).hom i j =
    originalK X Y i j ≫ (originalRelativeProductπ X Y A B).f j := by
  let C := productChainOriginal X Y
  let S := originalProductPieceSupport X Y A B
  let hD := originalRelativeProductDStable X Y A B
  let K := originalK X Y i j
  have hK : S i ≤ Submodule.comap K.hom (S j) :=
    fun z hz => originalK_pieceSupport X Y A B i j z hz
  let op := AD07.ImageQuotient.operator C S hD i j K hK
  change (AD07.ImageQuotient.π C S hD).f i ≫ (0 + op) =
    K ≫ (AD07.ImageQuotient.π C S hD).f j
  rw [zero_add]
  exact AD07.ImageQuotient.π_operator C S hD i j K hK

#print axioms originalRelativeProductπ_literal
#print axioms originalRelativeKHomotopy
#print axioms originalRelativeK_π

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.UniversalProduct
