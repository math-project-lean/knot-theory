import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Admissible

universe u v w

section Restrict

variable {X Y : SSet.{w}} (K : X.Subcomplex) (L : Y.Subcomplex)
  (f g : X ⟶ Y)

/-- Restrict a simplicial map without changing any underlying simplex. -/
def restrictMap
    (hf : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → f.app a s ∈ L.obj a) :
    K.toSSet ⟶ L.toSSet where
  app a := ↾fun s => ⟨f.app a s.val, hf a s.val s.property⟩
  naturality a b i := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (f.naturality i) s.val

@[simp]
theorem restrictMap_app_val
    (hf : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → f.app a s ∈ L.obj a)
    (a : SimplexCategoryᵒᵖ) (s : K.toSSet.obj a) :
    ((restrictMap K L f hf).app a s).val = f.app a s.val := rfl

@[reassoc]
theorem restrictMap_ι
    (hf : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → f.app a s ∈ L.obj a) :
    restrictMap K L f hf ≫ L.ι = K.ι ≫ f := rfl

@[simp]
theorem restrictMap_id
    (h : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a),
      s ∈ K.obj a → (𝟙 X : X ⟶ X).app a s ∈ K.obj a) :
    restrictMap K K (𝟙 X) h = 𝟙 K.toSSet := by
  rfl

variable
  (hf : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → f.app a s ∈ L.obj a)
  (hg : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → g.app a s ∈ L.obj a)
  (H : SimplicialObject.Homotopy f g)
  (hH : ∀ (n : ℕ) (i : Fin (n+1)) (s : X _⦋n⦌),
    s ∈ K.obj (op ⦋n⦌) → H.h i s ∈ L.obj (op ⦋n+1⦌))

/-- The literal staircase operators of the supplied homotopy, restricted
to the given admissible subcomplexes. No new geometric homotopy is chosen. -/
def restrictHomotopy :
    SimplicialObject.Homotopy (restrictMap K L f hf) (restrictMap K L g hg) where
  h {n} i := ↾fun s => ⟨H.h i s.val, hH n i s.val s.property⟩
  h_zero_comp_δ_zero n := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (H.h_zero_comp_δ_zero n) s.val
  h_last_comp_δ_last n := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (H.h_last_comp_δ_last n) s.val
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (H.h_succ_comp_δ_castSucc_of_lt i j hij) s.val
  h_succ_comp_δ_castSucc_succ j := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (H.h_succ_comp_δ_castSucc_succ j) s.val
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (H.h_castSucc_comp_δ_succ_of_lt i j hji) s.val
  h_comp_σ_castSucc_of_le i j hij := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (H.h_comp_σ_castSucc_of_le i j hij) s.val
  h_comp_σ_succ_of_lt i j hji := by
    ext s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (H.h_comp_σ_succ_of_lt i j hji) s.val

@[reassoc]
theorem restrictHomotopy_h_ι (n : ℕ) (i : Fin (n+1)) :
    (restrictHomotopy K L f g hf hg H hH).h i ≫ L.ι.app (op ⦋n+1⦌) =
      K.ι.app (op ⦋n⦌) ≫ H.h i := rfl

end Restrict

section Chains

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) {X Y X' Y' : SSet.{w}} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}

/-- The original sign convention is the negative alternating sum supplied
by the standard simplicial-to-chain homotopy construction. -/
theorem chainHomotopy_hom_succ (H : SimplicialObject.Homotopy f g) (n : ℕ) :
    (H.sSetChainComplexMap R).hom n (n+1) =
      -∑ i : Fin (n+1), ((-1 : ℤ)^i.val) • (sigmaConst.obj R).map (H.h i) := by
  exact SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ n

/-- Termwise equality of staircase operators passes through the original
free-chain functor and the exact signed sum, in all degrees. -/
theorem chainHomotopy_naturality
    (H : SimplicialObject.Homotopy f g) (H' : SimplicialObject.Homotopy f' g')
    (a : X' ⟶ X) (b : Y' ⟶ Y)
    (hh : ∀ (n : ℕ) (i : Fin (n+1)),
      H'.h i ≫ b.app (op ⦋n+1⦌) = a.app (op ⦋n⦌) ≫ H.h i)
    (p q : ℕ) :
    (H'.sSetChainComplexMap R).hom p q ≫ (SSet.chainComplexMap b R).f q =
      (SSet.chainComplexMap a R).f p ≫ (H.sSetChainComplexMap R).hom p q := by
  by_cases hpq : p+1=q
  · subst q
    rw [chainHomotopy_hom_succ, chainHomotopy_hom_succ,
      Preadditive.neg_comp, Preadditive.comp_neg,
      Preadditive.sum_comp, Preadditive.comp_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    congr 1
    change (sigmaConst.obj R).map (H'.h i) ≫ (sigmaConst.obj R).map (b.app _) =
      (sigmaConst.obj R).map (a.app _) ≫ (sigmaConst.obj R).map (H.h i)
    rw [← Functor.map_comp, ← Functor.map_comp, hh p i]
  · have hz : ¬ (ComplexShape.down ℕ).Rel q p := by
      simpa only [ComplexShape.down_Rel] using hpq
    rw [(H'.sSetChainComplexMap R).zero p q hz,
      (H.sSetChainComplexMap R).zero p q hz, zero_comp, comp_zero]

end Chains

section RestrictedChains

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) {X Y : SSet.{w}} (K : X.Subcomplex) (L : Y.Subcomplex)
  (f g : X ⟶ Y)
  (hf : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → f.app a s ∈ L.obj a)
  (hg : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → g.app a s ∈ L.obj a)

/-- Forgetting admissibility commutes with the original chain map. -/
@[reassoc]
theorem restrictChainMap_ι :
    SSet.chainComplexMap (restrictMap K L f hf) R ≫ SSet.chainComplexMap L.ι R =
      SSet.chainComplexMap K.ι R ≫ SSet.chainComplexMap f R := by
  change ((SSet.chainComplexFunctor C).obj R).map _ ≫
      ((SSet.chainComplexFunctor C).obj R).map _ =
    ((SSet.chainComplexFunctor C).obj R).map _ ≫
      ((SSet.chainComplexFunctor C).obj R).map _
  rw [← Functor.map_comp, restrictMap_ι, Functor.map_comp]

/-- The inherited face differential commutes with the original inclusion. -/
@[reassoc]
theorem inclusion_d (p q : ℕ) :
    (SSet.chainComplexMap K.ι R).f p ≫ (X.chainComplex R).d p q =
      (K.toSSet.chainComplex R).d p q ≫ (SSet.chainComplexMap K.ι R).f q :=
  (SSet.chainComplexMap K.ι R).comm p q

variable (H : SimplicialObject.Homotopy f g)
  (hH : ∀ (n : ℕ) (i : Fin (n+1)) (s : X _⦋n⦌),
    s ∈ K.obj (op ⦋n⦌) → H.h i s ∈ L.obj (op ⦋n+1⦌))

/-- The admissible chain prism is the original ordinary signed prism
after inclusion, in every pair of degrees. -/
@[reassoc]
theorem restrictChainHomotopy_ι (p q : ℕ) :
    ((restrictHomotopy K L f g hf hg H hH).sSetChainComplexMap R).hom p q ≫
      (SSet.chainComplexMap L.ι R).f q =
    (SSet.chainComplexMap K.ι R).f p ≫ (H.sSetChainComplexMap R).hom p q :=
  chainHomotopy_naturality R H (restrictHomotopy K L f g hf hg H hH)
    K.ι L.ι (fun _ _ => rfl) p q

end RestrictedChains

/-- A combinatorial homotopy of pairs. Both components use the same
staircase after the original boundary inclusion. -/
structure PairHomotopy {P Q : SSetPair.{w}} (f g : P ⟶ Q) where
  total : SimplicialObject.Homotopy f.right g.right
  boundary : SimplicialObject.Homotopy f.left g.left
  compat : ∀ (n : ℕ) (i : Fin (n+1)),
    boundary.h i ≫ Q.hom.app (op ⦋n+1⦌) =
      P.hom.app (op ⦋n⦌) ≫ total.h i

section SubcomplexPair

variable {X Y : SSet.{w}} (D K : X.Subcomplex) (E L : Y.Subcomplex)
  (hDK : D ≤ K) (hEL : E ≤ L)

/-- The original inclusion of one subcomplex into another, regarded as a pair. -/
abbrev subcomplexPair : SSetPair.{w} :=
  SSetPair.of (SSet.Subcomplex.homOfLE hDK)

variable (f g : X ⟶ Y)
  (hfD : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ D.obj a → f.app a s ∈ E.obj a)
  (hfK : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → f.app a s ∈ L.obj a)
  (hgD : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ D.obj a → g.app a s ∈ E.obj a)
  (hgK : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a), s ∈ K.obj a → g.app a s ∈ L.obj a)

/-- Restriction of the same ambient endpoint on both members of a pair. -/
def restrictPairMap : subcomplexPair D K hDK ⟶ subcomplexPair E L hEL :=
  SSetPair.homMk (restrictMap D E f hfD) (restrictMap K L f hfK) (by rfl)

/-- If an endpoint lands in the boundary, the literal restricted map
factors through that same boundary inclusion. -/
theorem restrictPairMap_factor
    (ht : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a),
      s ∈ K.obj a → f.app a s ∈ E.obj a) :
    restrictMap K E f ht ≫ (subcomplexPair E L hEL).hom =
      (restrictPairMap D K E L hDK hEL f hfD hfK).right := rfl

@[simp]
theorem restrictPairMap_id
    (hD : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a),
      s ∈ D.obj a → (𝟙 X : X ⟶ X).app a s ∈ D.obj a)
    (hK : ∀ (a : SimplexCategoryᵒᵖ) (s : X.obj a),
      s ∈ K.obj a → (𝟙 X : X ⟶ X).app a s ∈ K.obj a) :
    restrictPairMap D K D K hDK hDK (𝟙 X) hD hK = 𝟙 (subcomplexPair D K hDK) := rfl

/-- Restrict one ambient homotopy simultaneously to the total and boundary
subcomplexes. Compatibility is definitional, since the staircase is unchanged. -/
def restrictPairHomotopy
    (H : SimplicialObject.Homotopy f g)
    (hHD : ∀ (n : ℕ) (i : Fin (n+1)) (s : X _⦋n⦌),
      s ∈ D.obj (op ⦋n⦌) → H.h i s ∈ E.obj (op ⦋n+1⦌))
    (hHK : ∀ (n : ℕ) (i : Fin (n+1)) (s : X _⦋n⦌),
      s ∈ K.obj (op ⦋n⦌) → H.h i s ∈ L.obj (op ⦋n+1⦌)) :
    PairHomotopy (restrictPairMap D K E L hDK hEL f hfD hfK)
      (restrictPairMap D K E L hDK hEL g hgD hgK) where
  total := restrictHomotopy K L f g hfK hgK H hHK
  boundary := restrictHomotopy D E f g hfD hgD H hHD
  compat _ _ := rfl

end SubcomplexPair

section Relative

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) {P Q : SSetPair.{w}} {f g : P ⟶ Q}

theorem pairπ_naturality (f : P ⟶ Q) (n : ℕ) :
    (P.chainComplexπ R).f n ≫ (SSetPair.chainComplexMap f R).f n =
      (SSet.chainComplexMap f.right R).f n ≫ (Q.chainComplexπ R).f n := by
  have h := (((SSetPair.chainComplexFunctorπ C).app R).naturality f)
  exact (congrArg (fun z => z.f n) h).symm

namespace PairHomotopy

variable (H : PairHomotopy f g)

/-- Descent through the actual degreewise cokernel defining the original
relative simplicial chain complex. The attached equality is its readback. -/
def quotientPrismData (p q : ℕ) :
    { h : (P.chainComplex R).X p ⟶ (Q.chainComplex R).X q //
      (P.chainComplexπ R).f p ≫ h =
        (H.total.sSetChainComplexMap R).hom p q ≫ (Q.chainComplexπ R).f q } :=
  CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplexX R p)
    ((H.total.sSetChainComplexMap R).hom p q ≫ (Q.chainComplexπ R).f q) (by
      rw [← Category.assoc,
        ← chainHomotopy_naturality R H.total H.boundary P.hom Q.hom H.compat p q,
        Category.assoc, Q.chainComplex_condition_f R q, comp_zero])

def quotientPrism (p q : ℕ) :
    (P.chainComplex R).X p ⟶ (Q.chainComplex R).X q :=
  (quotientPrismData R H p q).val

@[reassoc]
theorem π_quotientPrism (p q : ℕ) :
    (P.chainComplexπ R).f p ≫ quotientPrism R H p q =
      (H.total.sSetChainComplexMap R).hom p q ≫ (Q.chainComplexπ R).f q :=
  (quotientPrismData R H p q).property

theorem π_dNext (n : ℕ) :
    (P.chainComplexπ R).f n ≫ dNext n (quotientPrism R H) =
      dNext n (H.total.sSetChainComplexMap R).hom ≫ (Q.chainComplexπ R).f n := by
  change (P.chainComplexπ R).f n ≫
      ((P.chainComplex R).d n ((ComplexShape.down ℕ).next n) ≫
        quotientPrism R H ((ComplexShape.down ℕ).next n) n) = _
  rw [← Category.assoc, (P.chainComplexπ R).comm, Category.assoc,
    π_quotientPrism, ← Category.assoc]
  rfl

theorem π_prevD (n : ℕ) :
    (P.chainComplexπ R).f n ≫ prevD n (quotientPrism R H) =
      prevD n (H.total.sSetChainComplexMap R).hom ≫ (Q.chainComplexπ R).f n := by
  change (P.chainComplexπ R).f n ≫
      (quotientPrism R H n ((ComplexShape.down ℕ).prev n) ≫
        (Q.chainComplex R).d ((ComplexShape.down ℕ).prev n) n) = _
  rw [← Category.assoc, π_quotientPrism, Category.assoc,
    (Q.chainComplexπ R).comm, ← Category.assoc]
  rfl

/-- The full relative chain homotopy, including degree zero, descended
from the same total and boundary simplicial staircase operators. -/
def relativeHomotopy :
    _root_.Homotopy (SSetPair.chainComplexMap f R) (SSetPair.chainComplexMap g R) where
  hom := quotientPrism R H
  zero p q hpq := by
    apply (cancel_epi ((P.chainComplexπ R).f p)).1
    rw [π_quotientPrism, (H.total.sSetChainComplexMap R).zero p q hpq,
      zero_comp, comp_zero]
  comm n := by
    apply (cancel_epi ((P.chainComplexπ R).f n)).1
    rw [Preadditive.comp_add, Preadditive.comp_add,
      pairπ_naturality, pairπ_naturality, π_dNext, π_prevD]
    exact congrArg (fun h => h ≫ (Q.chainComplexπ R).f n)
      ((H.total.sSetChainComplexMap R).comm n) |>.trans
        (by simp only [Preadditive.add_comp])

@[reassoc]
theorem relativeHomotopy_π (p q : ℕ) :
    (P.chainComplexπ R).f p ≫ (relativeHomotopy R H).hom p q =
      (H.total.sSetChainComplexMap R).hom p q ≫ (Q.chainComplexπ R).f q :=
  π_quotientPrism R H p q

/-- A compatible inclusion of pairs commutes with the descended prism.
This supplies the admissible-to-ordinary relative readback. -/
@[reassoc]
theorem relativeHomotopy_naturality
    {P' Q' : SSetPair.{w}} {f' g' : P' ⟶ Q'}
    (H' : PairHomotopy f' g') (a : P' ⟶ P) (b : Q' ⟶ Q)
    (hh : ∀ (n : ℕ) (i : Fin (n+1)),
      H'.total.h i ≫ b.right.app (op ⦋n+1⦌) =
        a.right.app (op ⦋n⦌) ≫ H.total.h i)
    (p q : ℕ) :
    (relativeHomotopy R H').hom p q ≫ (SSetPair.chainComplexMap b R).f q =
      (SSetPair.chainComplexMap a R).f p ≫ (relativeHomotopy R H).hom p q := by
  apply (cancel_epi ((P'.chainComplexπ R).f p)).1
  calc
    (P'.chainComplexπ R).f p ≫
        ((relativeHomotopy R H').hom p q ≫ (SSetPair.chainComplexMap b R).f q) =
      ((H'.total.sSetChainComplexMap R).hom p q ≫ (Q'.chainComplexπ R).f q) ≫
        (SSetPair.chainComplexMap b R).f q := by
          rw [← Category.assoc, relativeHomotopy_π]
    _ = (H'.total.sSetChainComplexMap R).hom p q ≫
        (SSet.chainComplexMap b.right R).f q ≫ (Q.chainComplexπ R).f q := by
          rw [Category.assoc, pairπ_naturality]
    _ = (SSet.chainComplexMap a.right R).f p ≫
        (H.total.sSetChainComplexMap R).hom p q ≫ (Q.chainComplexπ R).f q := by
          rw [← Category.assoc,
            chainHomotopy_naturality R H.total H'.total a.right b.right hh,
            Category.assoc]
    _ = (P'.chainComplexπ R).f p ≫
        ((SSetPair.chainComplexMap a R).f p ≫ (relativeHomotopy R H).hom p q) := by
          symm
          rw [← Category.assoc, pairπ_naturality, Category.assoc, relativeHomotopy_π]

end PairHomotopy

/-- Any endpoint factoring through the same boundary subcomplex is
zero on the original relative chain complex in every degree. -/
theorem relativeMap_eq_zero_of_factor (f : P ⟶ Q)
    (t : P.right ⟶ Q.left) (ht : t ≫ Q.hom = f.right) :
    SSetPair.chainComplexMap f R = 0 := by
  ext n
  apply (cancel_epi ((P.chainComplexπ R).f n)).1
  rw [pairπ_naturality, HomologicalComplex.zero_f, comp_zero]
  rw [← ht]
  rw [show SSet.chainComplexMap (t ≫ Q.hom) R =
    SSet.chainComplexMap t R ≫ SSet.chainComplexMap Q.hom R from
      ((SSet.chainComplexFunctor C).obj R).map_comp t Q.hom,
    HomologicalComplex.comp_f, Category.assoc,
    Q.chainComplex_condition_f R n, comp_zero]

namespace PairHomotopy

variable {g : P ⟶ P} (H : PairHomotopy (𝟙 P) g)
  (t : P.right ⟶ P.left) (ht : t ≫ P.hom = g.right)

/-- A relative contraction from a pair homotopy whose constant endpoint
factors through the same boundary. Its prism is exactly the descended prism. -/
def relativeContraction : _root_.Homotopy (𝟙 (P.chainComplex R)) 0 where
  hom := (relativeHomotopy R H).hom
  zero := (relativeHomotopy R H).zero
  comm n := by
    have hi : SSetPair.chainComplexMap (𝟙 P) R = 𝟙 (P.chainComplex R) :=
      ((SSetPair.chainComplexFunctor C).obj R).map_id P
    have hz := relativeMap_eq_zero_of_factor R g t ht
    simpa only [hi, hz] using (relativeHomotopy R H).comm n

@[reassoc]
theorem relativeContraction_π (p q : ℕ) :
    (P.chainComplexπ R).f p ≫ (relativeContraction R H t ht).hom p q =
      (H.total.sSetChainComplexMap R).hom p q ≫ (P.chainComplexπ R).f q :=
  relativeHomotopy_π R H p q

/-- In degree zero the relative boundary of the prism is the identity. -/
theorem relativeContraction_degreeZero :
    (relativeContraction R H t ht).hom 0 1 ≫ (P.chainComplex R).d 1 0 =
      𝟙 ((P.chainComplex R).X 0) := by
  have h := (relativeContraction R H t ht).comm 0
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
    _root_.Homotopy.dNext_zero_chainComplex, _root_.Homotopy.prevD_chainComplex,
    zero_add, add_zero] using h.symm

/-- All positive-degree contraction identities, with the same prism. -/
theorem relativeContraction_degreeSucc (n : ℕ) :
    (P.chainComplex R).d (n+1) n ≫ (relativeContraction R H t ht).hom n (n+1) +
      (relativeContraction R H t ht).hom (n+1) (n+2) ≫
        (P.chainComplex R).d (n+2) (n+1) =
      𝟙 ((P.chainComplex R).X (n+1)) := by
  have h := (relativeContraction R H t ht).comm (n+1)
  simpa only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
    _root_.Homotopy.dNext_succ_chainComplex, _root_.Homotopy.prevD_chainComplex,
    add_zero] using h.symm

end PairHomotopy

end Relative

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P013Admissible
