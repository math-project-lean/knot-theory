import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01HomologicalKronecker
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalAWFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
abbrev awQChains (X : TopCat.{0}) := (TopCat.toSSet.obj X).chainComplex coeff
abbrev qPush {X Y : TopCat.{0}} (f : X ⟶ Y) := SSet.chainComplexMap (TopCat.toSSet.map f) coeff

/-- On every singular rational chain in the original unnormalized coproduct,
evaluate the cochain on the front face and use that coefficient on the back. -/
def rationalAWChains (X : TopCat.{0}) (p q : ℕ)
    (A : (awQChains X).X p ⟶ coeff) : (awQChains X).X (p+q) ⟶ (awQChains X).X q :=
  let S := TopCat.toSSet.obj X
  Sigma.desc (fun s : simplex X (p+q) =>
    S.ιChainComplex (awFaces X p q s).1 ≫ A ≫ S.ιChainComplex (awFaces X p q s).2)

@[reassoc] theorem rationalAWChains_onSimplex (X : TopCat.{0}) (p q : ℕ)
    (A : (awQChains X).X p ⟶ coeff) (s : simplex X (p+q)) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ rationalAWChains X p q A =
    (TopCat.toSSet.obj X).ιChainComplex (awFaces X p q s).1 ≫
      A ≫ (TopCat.toSSet.obj X).ιChainComplex (awFaces X p q s).2 := by
  simp [rationalAWChains,SSet.ιChainComplex]

@[reassoc] theorem qPush_generator {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (s : simplex X n) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ (qPush f).f n =
      (TopCat.toSSet.obj Y).ιChainComplex (pushSimplex f n s) :=
  SSet.ι_chainComplexMap_f _ _ _ coeff s

theorem rationalAWChains_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (A : (awQChains Y).X p ⟶ coeff) :
    (qPush f).f (p+q) ≫ rationalAWChains Y p q A =
      rationalAWChains X p q ((qPush f).f p ≫ A) ≫ (qPush f).f q := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [qPush_generator_assoc,rationalAWChains_onSimplex,rationalAWChains_onSimplex_assoc,awFaces_push]
  simp only [Category.assoc,qPush_generator,qPush_generator_assoc]

theorem firstCopy_rationalAW_four_chain
    (x : KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint)
    (d : KnotHolonomy.ContractRevision20261109.SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n)
    (A : (awQChains (doubleTop x d n hn)).X 2 ⟶ coeff) (c : (awQChains (capTop x d n)).X 4) :
    let i := firstCopyTop x d n hn
    (rationalAWChains (doubleTop x d n hn) 2 2 A) ((qPush i).f 4 c) =
      (qPush i).f 2 (rationalAWChains (capTop x d n) 2 2 ((qPush i).f 2 ≫ A) c) :=
  ConcreteCategory.congr_hom (rationalAWChains_natural (firstCopyTop x d n hn) 2 2 A) c
#print axioms rationalAWChains_natural
#print axioms firstCopy_rationalAW_four_chain


@[simp] theorem rationalAWChains_zero (Y : TopCat.{0}) (p q : ℕ) :
    rationalAWChains Y p q 0 = 0 := by
  apply (TopCat.toSSet.obj Y).chainComplex_hom_ext
  intro s
  rw [rationalAWChains_onSimplex]
  simp

abbrev pairπ (P : TopPair.{0}) (k : ℕ) : (awQChains P.right).X k ⟶ ((TopPair.toSSetPair.obj P).chainComplex coeff).X k := ((TopPair.toSSetPair.obj P).chainComplexπ coeff).f k

theorem support_to_relative_zero (P : TopPair.{0}) (k : ℕ) :
    (qPush P.hom).f k ≫ pairπ P k = 0 := by
  let T := SSetPair.chainComplexFunctorLeftToRight (ModuleCat.{0} ℚ)
  have h := cokernel.condition T
  exact congrArg (fun u => ((u.app coeff).app (TopPair.toSSetPair.obj P)).f k) h

/-- Before taking any homology or choosing any fundamental class, a supported
chain has zero cap with any original relative cochain. -/
theorem support_relativeAW_annihilates (P : TopPair.{0}) (p q : ℕ)
    (A : ((TopPair.toSSetPair.obj P).chainComplex coeff).X p ⟶ coeff) :
    (qPush P.hom).f (p+q) ≫ rationalAWChains P.right p q (pairπ P p ≫ A) = 0 := by
  let i : P.left ⟶ P.right := P.hom
  have h0 : (qPush i).f p ≫ pairπ P p = 0 := support_to_relative_zero P p
  calc
    _ = rationalAWChains P.left p q ((qPush i).f p ≫ pairπ P p ≫ A) ≫ (qPush i).f q :=
      rationalAWChains_natural i p q (pairπ P p ≫ A)
    _ = 0 := by rw [←Category.assoc ((qPush i).f p) (pairπ P p),h0]; simp

theorem secondCopy_supported_AW_vanishes
    (x : KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint)
    (d : KnotHolonomy.ContractRevision20261109.SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (A : ((doubleRel x d n hn).chainComplex coeff).X 2 ⟶ coeff)
    (z : (awQChains (actualDoublePair x d n hn).left).X 4) :
    let P := actualDoublePair x d n hn
    (rationalAWChains P.right 2 2 (pairπ P 2 ≫ A)) ((qPush P.hom).f 4 z) = 0 :=
  ConcreteCategory.congr_hom (support_relativeAW_annihilates (actualDoublePair x d n hn) 2 2 A) z

#print axioms support_to_relative_zero
#print axioms secondCopy_supported_AW_vanishes


private abbrev pairEval (P : TopPair.{0}) (k : ℕ) :=
  (evaluation (ModuleCat.{0} ℚ) (SSetPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj coeff ⋙
    (evaluation SSetPair.{0} (ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj (TopPair.toSSetPair.obj P) ⋙
    HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) k

private abbrev arrowLR := SSetPair.chainComplexFunctorLeftToRight (ModuleCat.{0} ℚ)

/-- Universal degree quotient at the actual relative rational chain object.
No chosen lift or replacement with a different free-chain model. -/
def pairDegreeDesc (P : TopPair.{0}) (k : ℕ) {V : ModuleCat.{0} ℚ} (L : (awQChains P.right).X k ⟶ V)
    (hL : (qPush P.hom).f k ≫ L = 0) : ((TopPair.toSSetPair.obj P).chainComplex coeff).X k ⟶ V :=
  (PreservesCokernel.iso (pairEval P k) arrowLR).hom ≫ cokernel.desc _ L hL

theorem pairDegreeDesc_π (P : TopPair.{0}) (k : ℕ) {V : ModuleCat.{0} ℚ} (L : (awQChains P.right).X k ⟶ V)
    (hL : (qPush P.hom).f k ≫ L = 0) : pairπ P k ≫ pairDegreeDesc P k L hL = L := by
  let G := pairEval P k
  have h : G.map (cokernel.π arrowLR) ≫ (PreservesCokernel.iso G arrowLR).hom =
      cokernel.π (G.map arrowLR) := by
    apply (cancel_mono (PreservesCokernel.iso G arrowLR).inv).mp
    simp [PreservesCokernel.iso_inv]
  change G.map (cokernel.π arrowLR) ≫ (PreservesCokernel.iso G arrowLR).hom ≫ _ = L
  rw [←Category.assoc,h,cokernel.π_desc]

/-- A rational relative cochain gives an ordinary output chain by capping
a relative input chain. Its independence of the supported representative is
derived from the original pair quotient. -/
def relativeAWChains (P : TopPair.{0}) (p q : ℕ)
    (A : ((TopPair.toSSetPair.obj P).chainComplex coeff).X p ⟶ coeff) :=
  pairDegreeDesc P (p+q) (rationalAWChains P.right p q (pairπ P p ≫ A))
    (support_relativeAW_annihilates P p q A)

theorem relativeAWChains_π (P : TopPair.{0}) (p q : ℕ)
    (A : ((TopPair.toSSetPair.obj P).chainComplex coeff).X p ⟶ coeff) :
    pairπ P (p+q) ≫ relativeAWChains P p q A =
      rationalAWChains P.right p q (pairπ P p ≫ A) :=
  pairDegreeDesc_π _ _ _ _
#print axioms pairDegreeDesc_π
#print axioms relativeAWChains_π


abbrev pairChainMap {P Q : TopPair.{0}} (f : P ⟶ Q) :=
  SSetPair.chainComplexMap (TopPair.toSSetPair.map f) coeff

theorem pairπ_natural_f {P Q : TopPair.{0}} (f : P ⟶ Q) (k : ℕ) :
    (qPush (f.right : P.right ⟶ Q.right)).f k ≫ pairπ Q k = pairπ P k ≫ (pairChainMap f).f k := by
  exact congrArg (fun u => u.f k) (SSetPair.chainComplexπ_naturality coeff (TopPair.toSSetPair.map f))

theorem pairπ_epi (P : TopPair.{0}) (k : ℕ) : Epi (pairπ P k) := by
  let G := (evaluation (ModuleCat.{0} ℚ) (SSetPair.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj coeff ⋙
    (evaluation SSetPair.{0} (ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj (TopPair.toSSetPair.obj P) ⋙
    HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) k
  change Epi (G.map (cokernel.π _))
  infer_instance

theorem relativeAWChains_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (p q : ℕ)
    (A : ((TopPair.toSSetPair.obj Q).chainComplex coeff).X p ⟶ coeff) :
    (pairChainMap f).f (p+q) ≫ relativeAWChains Q p q A =
      relativeAWChains P p q ((pairChainMap f).f p ≫ A) ≫ (qPush (f.right : P.right ⟶ Q.right)).f q := by
  let i : P.right ⟶ Q.right := f.right
  letI := pairπ_epi P (p+q)
  apply (cancel_epi (pairπ P (p+q))).mp
  rw [←Category.assoc (pairπ P (p+q)) ((pairChainMap f).f (p+q)),←pairπ_natural_f f]
  rw [Category.assoc,relativeAWChains_π]
  rw [←Category.assoc (pairπ P (p+q)) (relativeAWChains P p q _),relativeAWChains_π]
  have square : (qPush i).f p ≫ pairπ Q p ≫ A = pairπ P p ≫ (pairChainMap f).f p ≫ A := by
    simpa only [Category.assoc] using congrArg (fun u => u ≫ A) (pairπ_natural_f f p)
  exact (rationalAWChains_natural i p q (pairπ Q p ≫ A)).trans
    (congrArg (fun b => rationalAWChains P.right p q b ≫ (qPush i).f q) square)

theorem firstCopy_relativeAW_four_chain
    (x : KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint)
    (d : KnotHolonomy.ContractRevision20261109.SourceEndpointContracts.SourceWorkingDisk x)
    (n : ℕ) (hn : 0 < n) (A : ((doubleRel x d n hn).chainComplex coeff).X 2 ⟶ coeff)
    (z : ((capRel x d n hn).chainComplex coeff).X 4) :
    relativeAWChains (actualDoublePair x d n hn) 2 2 A
      ((firstCopyRelativeChain x d n hn).f 4 z) =
      (firstCopyChain x d n hn).f 2
        (relativeAWChains (actualCapPair x d n hn) 2 2
          ((firstCopyRelativeChain x d n hn).f 2 ≫ A) z) :=
  ConcreteCategory.congr_hom (relativeAWChains_natural (actualFirstCopyPair x d n hn) 2 2 A) z
#print axioms relativeAWChains_natural
#print axioms firstCopy_relativeAW_four_chain


def awSelect (X : TopCat.{0}) {n k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) (s : simplex X n) : simplex X k :=
  (TopCat.toSSet.obj X).map f.op s

theorem awSelect_comp (X : TopCat.{0}) {n k j : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) (g : ⦋j⦌ ⟶ ⦋k⦌)
    (s : simplex X n) : awSelect X g (awSelect X f s) = awSelect X (g ≫ f) s :=
  ((TopCat.toSSet.obj X).map_comp_apply f.op g.op s).symm

def awTerm (X : TopCat.{0}) {n p q : ℕ} (A : (awQChains X).X p ⟶ coeff) (s : simplex X n)
    (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋n⦌) : coeff ⟶ (awQChains X).X q :=
  (TopCat.toSSet.obj X).ιChainComplex (awSelect X f s) ≫ A ≫
    (TopCat.toSSet.obj X).ιChainComplex (awSelect X g s)

theorem awInputBoundary_terms (X : TopCat.{0}) (p q : ℕ) (A : (awQChains X).X p ⟶ coeff)
    (s : simplex X (p+q+1)) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ (awQChains X).d (p+q+1) (p+q) ≫ rationalAWChains X p q A =
    ∑ i : Fin (p+q+2), ((-1:ℤ)^i.val) • awTerm X A s (awFront p q ≫ SimplexCategory.δ i)
      (awBack p q ≫ SimplexCategory.δ i) := by
  rw [← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Preadditive.zsmul_comp,rationalAWChains_onSimplex]
  change _ • ((TopCat.toSSet.obj X).ιChainComplex
    (awSelect X (awFront p q) (awSelect X (SimplexCategory.δ i) s)) ≫ A ≫
    (TopCat.toSSet.obj X).ιChainComplex (awSelect X (awBack p q) (awSelect X (SimplexCategory.δ i) s))) = _
  rw [awSelect_comp,awSelect_comp]
  rfl

theorem awOutputBoundary_terms (X : TopCat.{0}) (p q : ℕ) (A : (awQChains X).X p ⟶ coeff)
    (s : simplex X (p+(q+1))) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ rationalAWChains X p (q+1) A ≫ (awQChains X).d (q+1) q =
    ∑ i : Fin (q+2), ((-1:ℤ)^i.val) • awTerm X A s (awFront p (q+1))
      (SimplexCategory.δ i ≫ awBack p (q+1)) := by
  rw [rationalAWChains_onSimplex_assoc,SSet.ιChainComplex_d]
  simp only [Preadditive.comp_sum,Preadditive.comp_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  change _ • ((TopCat.toSSet.obj X).ιChainComplex (awSelect X (awFront p (q+1)) s) ≫ A ≫
    (TopCat.toSSet.obj X).ιChainComplex (awSelect X (SimplexCategory.δ i) (awSelect X (awBack p (q+1)) s))) = _
  rw [awSelect_comp]
  rfl

theorem awCochainBoundary_terms (X : TopCat.{0}) (p q : ℕ) (A : (awQChains X).X p ⟶ coeff)
    (s : simplex X ((p+1)+q)) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ rationalAWChains X (p+1) q ((awQChains X).d (p+1) p ≫ A) =
    ∑ i : Fin (p+2), ((-1:ℤ)^i.val) • awTerm X A s (SimplexCategory.δ i ≫ awFront (p+1) q)
      (awBack (p+1) q) := by
  rw [rationalAWChains_onSimplex]
  simp only [← Category.assoc,SSet.ιChainComplex_d,Preadditive.sum_comp,Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i _
  change _ • (((TopCat.toSSet.obj X).ιChainComplex (awSelect X (SimplexCategory.δ i) (awSelect X (awFront (p+1) q) s)) ≫ A) ≫
    (TopCat.toSSet.obj X).ιChainComplex (awSelect X (awBack (p+1) q) s)) = _
  rw [awSelect_comp,Category.assoc]
  rfl

#print axioms awInputBoundary_terms
#print axioms awOutputBoundary_terms
#print axioms awCochainBoundary_terms

theorem awLeibniz21 (X : TopCat.{0}) (A : (awQChains X).X 2 ⟶ coeff) :
    (awQChains X).d 4 3 ≫ rationalAWChains X 2 1 A =
    rationalAWChains X 3 1 ((awQChains X).d 3 2 ≫ A) +
      (rationalAWChains X 2 2 A ≫ (awQChains X).d 2 1) := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_add,awInputBoundary_terms X 2 1,awCochainBoundary_terms X 2 1,awOutputBoundary_terms X 2 1]
  have h0 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (0 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (0 : Fin 5)) = awTerm X A s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (1 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (1 : Fin 5)) = awTerm X A s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (2 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (2 : Fin 5)) = awTerm X A s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 1) (awBack 3 1) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (3 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (3 : Fin 5)) = awTerm X A s (awFront 2 2) (SimplexCategory.δ (1 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : awTerm X A s (awFront 2 1 ≫ SimplexCategory.δ (4 : Fin 5)) (awBack 2 1 ≫ SimplexCategory.δ (4 : Fin 5)) = awTerm X A s (awFront 2 2) (SimplexCategory.δ (2 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : awTerm X A s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 1) (awBack 3 1) = awTerm X A s (awFront 2 2) (SimplexCategory.δ (0 : Fin 3) ≫ awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5]
  abel

#print axioms awLeibniz21

theorem awLeibniz22 (X : TopCat.{0}) (A : (awQChains X).X 2 ⟶ coeff) :
    (awQChains X).d 5 4 ≫ rationalAWChains X 2 2 A =
    rationalAWChains X 3 2 ((awQChains X).d 3 2 ≫ A) +
      (rationalAWChains X 2 3 A ≫ (awQChains X).d 3 2) := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_add,awInputBoundary_terms X 2 2,awCochainBoundary_terms X 2 2,awOutputBoundary_terms X 2 2]
  have h0 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (0 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (0 : Fin 6)) = awTerm X A s (SimplexCategory.δ (0 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (1 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (1 : Fin 6)) = awTerm X A s (SimplexCategory.δ (1 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (2 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (2 : Fin 6)) = awTerm X A s (SimplexCategory.δ (2 : Fin 4) ≫ awFront 3 2) (awBack 3 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (3 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (3 : Fin 6)) = awTerm X A s (awFront 2 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (4 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (4 : Fin 6)) = awTerm X A s (awFront 2 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : awTerm X A s (awFront 2 2 ≫ SimplexCategory.δ (5 : Fin 6)) (awBack 2 2 ≫ SimplexCategory.δ (5 : Fin 6)) = awTerm X A s (awFront 2 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h6 : awTerm X A s (SimplexCategory.δ (3 : Fin 4) ≫ awFront 3 2) (awBack 3 2) = awTerm X A s (awFront 2 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 2 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5,h6]
  abel

theorem awLeibniz12 (X : TopCat.{0}) (A : (awQChains X).X 1 ⟶ coeff) :
    (awQChains X).d 4 3 ≫ rationalAWChains X 1 2 A =
    rationalAWChains X 2 2 ((awQChains X).d 2 1 ≫ A) -
      (rationalAWChains X 1 3 A ≫ (awQChains X).d 3 2) := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [Preadditive.comp_sub,awInputBoundary_terms X 1 2,awCochainBoundary_terms X 1 2,awOutputBoundary_terms X 1 2]
  have h0 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (0 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (0 : Fin 5)) = awTerm X A s (SimplexCategory.δ (0 : Fin 3) ≫ awFront 2 2) (awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h1 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (1 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (1 : Fin 5)) = awTerm X A s (SimplexCategory.δ (1 : Fin 3) ≫ awFront 2 2) (awBack 2 2) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h2 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (2 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (2 : Fin 5)) = awTerm X A s (awFront 1 3) (SimplexCategory.δ (1 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h3 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (3 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (3 : Fin 5)) = awTerm X A s (awFront 1 3) (SimplexCategory.δ (2 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h4 : awTerm X A s (awFront 1 2 ≫ SimplexCategory.δ (4 : Fin 5)) (awBack 1 2 ≫ SimplexCategory.δ (4 : Fin 5)) = awTerm X A s (awFront 1 3) (SimplexCategory.δ (3 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  have h5 : awTerm X A s (SimplexCategory.δ (2 : Fin 3) ≫ awFront 2 2) (awBack 2 2) = awTerm X A s (awFront 1 3) (SimplexCategory.δ (0 : Fin 4) ≫ awBack 1 3) := by
    congr 1 <;> (apply SimplexCategory.Hom.ext; ext k; fin_cases k <;> rfl)
  norm_num [Fin.sum_univ_succ]
  rw [h0,h1,h2,h3,h4,h5]
  abel

#print axioms awLeibniz22
#print axioms awLeibniz12

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
