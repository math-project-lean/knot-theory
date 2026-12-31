import KnotHolonomy.Geometry.SurfaceHomology
import KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSimplexGeometry
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Tactic.Abel

/-!
# Actual degree-one midpoint subdivision and its filling

The operations below act on the existing singular-chain objects with the
project's universe-matched rational coefficients. They are degree-one data;
no full chain endomorphism, excision theorem, or original slice obstruction
is asserted here.
-/
noncomputable section
set_option autoImplicit false

universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Task0304SingularMidpointSimplexGeometry

/-- The actual singular simplices, including their existing universe lift. -/
abbrev singularSimplex (X : TopCat.{u}) (n : ℕ) : Type u :=
  ULift.{0} (SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X)

/-- The explicit normal form is definitionally the original singular-simplex object. -/
theorem singularSimplex_eq_actual (X : TopCat.{u}) (n : ℕ) :
    singularSimplex X n = (TopCat.toSSet.obj X).obj (op ⦋n⦌) := by
  rfl

/-- The existing singular-chain object, with the original rational coefficients. -/
abbrev rationalSingularChains (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).obj X)

/-- This is definitionally the map of the same singular-chain functor. -/
abbrev rationalSingularChainMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    rationalSingularChains X ⟶ rationalSingularChains Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient.{u}

/-- Precomposition of an actual singular simplex by an actual lifted simplex map. -/
def precompSimplex {X : TopCat.{u}} {m n : ℕ}
    (a : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌)
    (σ : singularSimplex X n) : singularSimplex X m :=
  ULift.up (a ≫ σ.down)

@[simp]
theorem precompSimplex_id {X : TopCat.{u}} {n : ℕ} (σ : singularSimplex X n) :
    precompSimplex (𝟙 _) σ = σ := by
  change ULift.up (𝟙 _ ≫ σ.down) = σ
  calc
    _ = ULift.up σ.down :=
      congrArg
        (fun h : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X => ULift.up h)
        (Category.id_comp σ.down)
    _ = σ := ULift.up_down σ

@[simp]
theorem precompSimplex_comp {X : TopCat.{u}} {k m n : ℕ}
    (a : SimplexCategory.toTop.{u}.obj ⦋k⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋m⦌)
    (b : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌)
    (σ : singularSimplex X n) :
    precompSimplex a (precompSimplex b σ) = precompSimplex (a ≫ b) σ := by
  change ULift.up (a ≫ (b ≫ σ.down)) = ULift.up ((a ≫ b) ≫ σ.down)
  simp only [Category.assoc]

/-- Singular cofaces are the actual precompositions from the singular functor. -/
theorem face_eq_precompSimplex {X : TopCat.{u}} {n : ℕ}
    (i : Fin (n + 2)) (σ : singularSimplex X (n + 1)) :
    (TopCat.toSSet.obj X).δ i σ =
      precompSimplex (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) σ := by
  rfl

@[simp]
theorem precompSimplex_map {X Y : TopCat.{u}} {m n : ℕ} (f : X ⟶ Y)
    (a : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌)
    (σ : singularSimplex X n) :
    precompSimplex a ((TopCat.toSSet.map f).app (op ⦋n⦌) σ) =
      (TopCat.toSSet.map f).app (op ⦋m⦌) (precompSimplex a σ) := by
  change ULift.up (a ≫ (σ.down ≫ f)) = ULift.up ((a ≫ σ.down) ≫ f)
  simp only [Category.assoc]

/-- Each precomposition stays in the image of the same original simplex. -/
theorem precompSimplex_range_subset {X : TopCat.{u}} {m n : ℕ}
    (a : SimplexCategory.toTop.{u}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{u}.obj ⦋n⦌)
    (σ : singularSimplex X n) :
    Set.range (precompSimplex a σ).down ⊆ Set.range σ.down := by
  rintro x ⟨y, rfl⟩
  exact ⟨a y, rfl⟩

/-- Sum of the two actual half-path generators, extended by the coproduct property. -/
def sd1 (X : TopCat.{u}) :
    (rationalSingularChains X).X 1 ⟶ (rationalSingularChains X).X 1 :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan rationalCoefficient.{u} 1).desc
    (Cofan.mk _ (fun σ : singularSimplex X 1 =>
      (TopCat.toSSet.obj X).ιChainComplex (precompSimplex leftTop σ) +
        (TopCat.toSSet.obj X).ιChainComplex (precompSimplex rightTop σ)))

/-- The actual singular two-simplex with interval coordinate λ₁/2+λ₂. -/
def h1 (X : TopCat.{u}) :
    (rationalSingularChains X).X 1 ⟶ (rationalSingularChains X).X 2 :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan rationalCoefficient.{u} 1).desc
    (Cofan.mk _ (fun σ : singularSimplex X 1 =>
      (TopCat.toSSet.obj X).ιChainComplex (precompSimplex triangleTop σ)))

@[reassoc (attr := simp)]
theorem ι_sd1 (X : TopCat.{u}) (σ : singularSimplex X 1) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ sd1 X =
      (TopCat.toSSet.obj X).ιChainComplex (precompSimplex leftTop σ) +
        (TopCat.toSSet.obj X).ιChainComplex (precompSimplex rightTop σ) := by
  exact ((TopCat.toSSet.obj X).isColimitChainComplexXCofan rationalCoefficient.{u} 1).fac
    (Cofan.mk _ (fun σ : singularSimplex X 1 =>
      (TopCat.toSSet.obj X).ιChainComplex (precompSimplex leftTop σ) +
        (TopCat.toSSet.obj X).ιChainComplex (precompSimplex rightTop σ))) ⟨σ⟩

@[reassoc (attr := simp)]
theorem ι_h1 (X : TopCat.{u}) (σ : singularSimplex X 1) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ h1 X =
      (TopCat.toSSet.obj X).ιChainComplex (precompSimplex triangleTop σ) := by
  exact ((TopCat.toSSet.obj X).isColimitChainComplexXCofan rationalCoefficient.{u} 1).fac
    (Cofan.mk _ (fun σ : singularSimplex X 1 =>
      (TopCat.toSSet.obj X).ιChainComplex (precompSimplex triangleTop σ))) ⟨σ⟩

/-- Midpoint subdivision preserves the actual degree-one boundary. -/
theorem sd1_boundary (X : TopCat.{u}) :
    sd1 X ≫ (rationalSingularChains X).d 1 0 =
      (rationalSingularChains X).d 1 0 := by
  let SX := TopCat.toSSet.obj X
  let C := SX.chainComplex rationalCoefficient.{u}
  let I0 (τ : singularSimplex X 0) : rationalCoefficient.{u} ⟶ C.X 0 :=
    SX.ιChainComplex (R := rationalCoefficient.{u}) τ
  let I1 (τ : singularSimplex X 1) : rationalCoefficient.{u} ⟶ C.X 1 :=
    SX.ιChainComplex (R := rationalCoefficient.{u}) τ
  let E0 := SimplexCategory.toTop.{u}.map (SimplexCategory.δ (0 : Fin 2))
  let E1 := SimplexCategory.toTop.{u}.map (SimplexCategory.δ (1 : Fin 2))
  let s : C.X 1 ⟶ C.X 1 := sd1 X
  have hs (σ : singularSimplex X 1) :
      I1 σ ≫ s = I1 (precompSimplex leftTop σ) + I1 (precompSimplex rightTop σ) := by
    exact ι_sd1 X σ
  have hfinite (g : Fin 2 → (rationalCoefficient.{u} ⟶ C.X 0)) :
      (∑ i : Fin 2, (-1 : ℤ) ^ i.val • g i) = g 0 - g 1 := by
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  have hd (τ : singularSimplex X 1) :
      I1 τ ≫ C.d 1 0 =
        I0 (precompSimplex E0 τ) - I0 (precompSimplex E1 τ) := by
    have hsum :
        (∑ i : Fin 2, (-1 : ℤ) ^ i.val • I0 (SX.δ i τ)) =
          ∑ i : Fin 2, (-1 : ℤ) ^ i.val •
            I0 (precompSimplex (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) τ) :=
      Finset.sum_congr rfl (fun i _ =>
        congrArg
          (fun k : rationalCoefficient.{u} ⟶ C.X 0 => (-1 : ℤ) ^ i.val • k)
          (congrArg I0 (face_eq_precompSimplex i τ)))
    exact (SSet.ιChainComplex_d (X := SX) (R := rationalCoefficient.{u})
      (n := 0) τ).trans (hsum.trans (hfinite (fun i =>
        I0 (precompSimplex (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) τ))))
  have hcancel (a b c : rationalCoefficient.{u} ⟶ C.X 0) :
      (b - a) + (c - b) = c - a := by
    abel
  change s ≫ C.d 1 0 = C.d 1 0
  apply SX.chainComplex_hom_ext (R := rationalCoefficient.{u})
  intro σ
  change singularSimplex X 1 at σ
  change I1 σ ≫ (s ≫ C.d 1 0) = I1 σ ≫ C.d 1 0
  have hL0 : precompSimplex E0 (precompSimplex leftTop σ) =
      precompSimplex midpointTop σ :=
    (precompSimplex_comp E0 leftTop σ).trans
      (congrArg
        (fun a : SimplexCategory.toTop.{u}.obj ⦋0⦌ ⟶
          SimplexCategory.toTop.{u}.obj ⦋1⦌ => precompSimplex a σ)
        face0_leftTop)
  have hL1 : precompSimplex E1 (precompSimplex leftTop σ) = precompSimplex E1 σ :=
    (precompSimplex_comp E1 leftTop σ).trans
      (congrArg
        (fun a : SimplexCategory.toTop.{u}.obj ⦋0⦌ ⟶
          SimplexCategory.toTop.{u}.obj ⦋1⦌ => precompSimplex a σ)
        face1_leftTop)
  have hR0 : precompSimplex E0 (precompSimplex rightTop σ) = precompSimplex E0 σ :=
    (precompSimplex_comp E0 rightTop σ).trans
      (congrArg
        (fun a : SimplexCategory.toTop.{u}.obj ⦋0⦌ ⟶
          SimplexCategory.toTop.{u}.obj ⦋1⦌ => precompSimplex a σ)
        face0_rightTop)
  have hR1 : precompSimplex E1 (precompSimplex rightTop σ) =
      precompSimplex midpointTop σ :=
    (precompSimplex_comp E1 rightTop σ).trans
      (congrArg
        (fun a : SimplexCategory.toTop.{u}.obj ⦋0⦌ ⟶
          SimplexCategory.toTop.{u}.obj ⦋1⦌ => precompSimplex a σ)
        face1_rightTop)
  have hdL : I1 (precompSimplex leftTop σ) ≫ C.d 1 0 =
      I0 (precompSimplex midpointTop σ) - I0 (precompSimplex E1 σ) :=
    (hd (precompSimplex leftTop σ)).trans
      (congrArg₂ (fun a b : singularSimplex X 0 => I0 a - I0 b) hL0 hL1)
  have hdR : I1 (precompSimplex rightTop σ) ≫ C.d 1 0 =
      I0 (precompSimplex E0 σ) - I0 (precompSimplex midpointTop σ) :=
    (hd (precompSimplex rightTop σ)).trans
      (congrArg₂ (fun a b : singularSimplex X 0 => I0 a - I0 b) hR0 hR1)
  calc
    I1 σ ≫ (s ≫ C.d 1 0) = (I1 σ ≫ s) ≫ C.d 1 0 :=
      (Category.assoc (I1 σ) s (C.d 1 0)).symm
    _ = (I1 (precompSimplex leftTop σ) + I1 (precompSimplex rightTop σ)) ≫ C.d 1 0 :=
      congrArg (fun k : rationalCoefficient.{u} ⟶ C.X 1 => k ≫ C.d 1 0) (hs σ)
    _ = I1 (precompSimplex leftTop σ) ≫ C.d 1 0 +
        I1 (precompSimplex rightTop σ) ≫ C.d 1 0 :=
      Preadditive.add_comp _ _ _
        (I1 (precompSimplex leftTop σ)) (I1 (precompSimplex rightTop σ)) (C.d 1 0)
    _ = (I0 (precompSimplex midpointTop σ) - I0 (precompSimplex E1 σ)) +
        (I0 (precompSimplex E0 σ) - I0 (precompSimplex midpointTop σ)) :=
      congrArg₂ (fun a b : rationalCoefficient.{u} ⟶ C.X 0 => a + b) hdL hdR
    _ = I0 (precompSimplex E0 σ) - I0 (precompSimplex E1 σ) :=
      hcancel (I0 (precompSimplex E1 σ)) (I0 (precompSimplex midpointTop σ))
        (I0 (precompSimplex E0 σ))
    _ = I1 σ ≫ C.d 1 0 := (hd σ).symm

/-- The actual filling boundary is subdivision minus the original chain.
The degree-zero homotopy component may therefore be zero. -/
theorem h1_boundary (X : TopCat.{u}) :
    h1 X ≫ (rationalSingularChains X).d 2 1 =
      sd1 X - 𝟙 ((rationalSingularChains X).X 1) := by
  let SX := TopCat.toSSet.obj X
  let C := SX.chainComplex rationalCoefficient.{u}
  let I1 (τ : singularSimplex X 1) : rationalCoefficient.{u} ⟶ C.X 1 :=
    SX.ιChainComplex (R := rationalCoefficient.{u}) τ
  let I2 (τ : singularSimplex X 2) : rationalCoefficient.{u} ⟶ C.X 2 :=
    SX.ιChainComplex (R := rationalCoefficient.{u}) τ
  let E0 := SimplexCategory.toTop.{u}.map (SimplexCategory.δ (0 : Fin 3))
  let E1 := SimplexCategory.toTop.{u}.map (SimplexCategory.δ (1 : Fin 3))
  let E2 := SimplexCategory.toTop.{u}.map (SimplexCategory.δ (2 : Fin 3))
  let s : C.X 1 ⟶ C.X 1 := sd1 X
  let h : C.X 1 ⟶ C.X 2 := h1 X
  have hs (σ : singularSimplex X 1) :
      I1 σ ≫ s = I1 (precompSimplex leftTop σ) + I1 (precompSimplex rightTop σ) := by
    exact ι_sd1 X σ
  have hh (σ : singularSimplex X 1) :
      I1 σ ≫ h = I2 (precompSimplex triangleTop σ) := by
    exact ι_h1 X σ
  have hfinite (g : Fin 3 → (rationalCoefficient.{u} ⟶ C.X 1)) :
      (∑ i : Fin 3, (-1 : ℤ) ^ i.val • g i) = g 0 - g 1 + g 2 := by
    simp [Fin.sum_univ_three, sub_eq_add_neg]
  have hd (τ : singularSimplex X 2) :
      I2 τ ≫ C.d 2 1 = I1 (precompSimplex E0 τ) -
        I1 (precompSimplex E1 τ) + I1 (precompSimplex E2 τ) := by
    have hsum :
        (∑ i : Fin 3, (-1 : ℤ) ^ i.val • I1 (SX.δ i τ)) =
          ∑ i : Fin 3, (-1 : ℤ) ^ i.val •
            I1 (precompSimplex (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) τ) :=
      Finset.sum_congr rfl (fun i _ =>
        congrArg
          (fun k : rationalCoefficient.{u} ⟶ C.X 1 => (-1 : ℤ) ^ i.val • k)
          (congrArg I1 (face_eq_precompSimplex i τ)))
    exact (SSet.ιChainComplex_d (X := SX) (R := rationalCoefficient.{u})
      (n := 1) τ).trans (hsum.trans (hfinite (fun i =>
        I1 (precompSimplex (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) τ))))
  have hpermute (a b c : rationalCoefficient.{u} ⟶ C.X 1) :
      c - a + b = b + c - a := by
    abel
  change h ≫ C.d 2 1 = s - 𝟙 (C.X 1)
  apply SX.chainComplex_hom_ext (R := rationalCoefficient.{u})
  intro σ
  change singularSimplex X 1 at σ
  change I1 σ ≫ (h ≫ C.d 2 1) = I1 σ ≫ (s - 𝟙 (C.X 1))
  have h0 : precompSimplex E0 (precompSimplex triangleTop σ) =
      precompSimplex rightTop σ :=
    (precompSimplex_comp E0 triangleTop σ).trans
      (congrArg
        (fun a : SimplexCategory.toTop.{u}.obj ⦋1⦌ ⟶
          SimplexCategory.toTop.{u}.obj ⦋1⦌ => precompSimplex a σ)
        face0_triangleTop)
  have h1 : precompSimplex E1 (precompSimplex triangleTop σ) = σ :=
    (precompSimplex_comp E1 triangleTop σ).trans
      ((congrArg
        (fun a : SimplexCategory.toTop.{u}.obj ⦋1⦌ ⟶
          SimplexCategory.toTop.{u}.obj ⦋1⦌ => precompSimplex a σ)
        face1_triangleTop).trans (precompSimplex_id σ))
  have h2 : precompSimplex E2 (precompSimplex triangleTop σ) =
      precompSimplex leftTop σ :=
    (precompSimplex_comp E2 triangleTop σ).trans
      (congrArg
        (fun a : SimplexCategory.toTop.{u}.obj ⦋1⦌ ⟶
          SimplexCategory.toTop.{u}.obj ⦋1⦌ => precompSimplex a σ)
        face2_triangleTop)
  have hdΓ : I2 (precompSimplex triangleTop σ) ≫ C.d 2 1 =
      I1 (precompSimplex rightTop σ) - I1 σ + I1 (precompSimplex leftTop σ) :=
    (hd (precompSimplex triangleTop σ)).trans
      (congrArg₂
        (fun a : rationalCoefficient.{u} ⟶ C.X 1 =>
          fun b : singularSimplex X 1 => a + I1 b)
        (congrArg₂ (fun a b : singularSimplex X 1 => I1 a - I1 b) h0 h1) h2)
  have hc : I1 σ ≫ (s - 𝟙 (C.X 1)) = I1 σ ≫ s - I1 σ :=
    (Preadditive.comp_sub (I1 σ) s (𝟙 (C.X 1))).trans
      (congrArg (fun k : rationalCoefficient.{u} ⟶ C.X 1 => I1 σ ≫ s - k)
        (Category.comp_id (I1 σ)))
  calc
    I1 σ ≫ (h ≫ C.d 2 1) = (I1 σ ≫ h) ≫ C.d 2 1 :=
      (Category.assoc (I1 σ) h (C.d 2 1)).symm
    _ = I2 (precompSimplex triangleTop σ) ≫ C.d 2 1 :=
      congrArg (fun k : rationalCoefficient.{u} ⟶ C.X 2 => k ≫ C.d 2 1) (hh σ)
    _ = I1 (precompSimplex rightTop σ) - I1 σ + I1 (precompSimplex leftTop σ) := hdΓ
    _ = I1 (precompSimplex leftTop σ) + I1 (precompSimplex rightTop σ) - I1 σ :=
      hpermute (I1 σ) (I1 (precompSimplex leftTop σ)) (I1 (precompSimplex rightTop σ))
    _ = I1 σ ≫ s - I1 σ :=
      congrArg (fun k : rationalCoefficient.{u} ⟶ C.X 1 => k - I1 σ) (hs σ).symm
    _ = I1 σ ≫ (s - 𝟙 (C.X 1)) := hc.symm

/-- Naturality under the actual singular-chain map of a continuous map. -/
theorem sd1_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    sd1 X ≫ (rationalSingularChainMap f).f 1 =
      (rationalSingularChainMap f).f 1 ≫ sd1 Y := by
  let SX := TopCat.toSSet.obj X
  let SY := TopCat.toSSet.obj Y
  let C := SX.chainComplex rationalCoefficient.{u}
  let D := SY.chainComplex rationalCoefficient.{u}
  let sX : C.X 1 ⟶ C.X 1 := sd1 X
  let sY : D.X 1 ⟶ D.X 1 := sd1 Y
  let F₁ : C.X 1 ⟶ D.X 1 :=
    (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient.{u}).f 1
  have hsX (σ : singularSimplex X 1) :
      SX.ιChainComplex (R := rationalCoefficient.{u}) σ ≫ sX =
        SX.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex leftTop σ) +
          SX.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex rightTop σ) := by
    exact ι_sd1 X σ
  have hsY (τ : singularSimplex Y 1) :
      SY.ιChainComplex (R := rationalCoefficient.{u}) τ ≫ sY =
        SY.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex leftTop τ) +
          SY.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex rightTop τ) := by
    exact ι_sd1 Y τ
  have hF₁ (τ : singularSimplex X 1) :
      SX.ιChainComplex (R := rationalCoefficient.{u}) τ ≫ F₁ =
        SY.ιChainComplex (R := rationalCoefficient.{u})
          ((TopCat.toSSet.map f).app (op ⦋1⦌) τ) := by
    exact SSet.ι_chainComplexMap_f (X := SX) (Y := SY)
      (f := TopCat.toSSet.map f) (R := rationalCoefficient.{u}) τ
  change sX ≫ F₁ = F₁ ≫ sY
  apply SX.chainComplex_hom_ext (R := rationalCoefficient.{u})
  intro σ
  change singularSimplex X 1 at σ
  calc
    _ = (SX.ιChainComplex (R := rationalCoefficient.{u}) σ ≫ sX) ≫ F₁ := (Category.assoc _ _ _).symm
    _ = (SX.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex leftTop σ) +
          SX.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex rightTop σ)) ≫ F₁ :=
      congrArg (fun k : rationalCoefficient.{u} ⟶ C.X 1 => k ≫ F₁) (hsX σ)
    _ = SX.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex leftTop σ) ≫ F₁ +
          SX.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex rightTop σ) ≫ F₁ := by
      rw [Preadditive.add_comp]
    _ = SY.ιChainComplex (R := rationalCoefficient.{u}) ((TopCat.toSSet.map f).app (op ⦋1⦌)
          (precompSimplex leftTop σ)) +
          SY.ιChainComplex (R := rationalCoefficient.{u}) ((TopCat.toSSet.map f).app (op ⦋1⦌)
            (precompSimplex rightTop σ)) :=
      congrArg₂ (fun a b => a + b)
        (hF₁ (precompSimplex leftTop σ)) (hF₁ (precompSimplex rightTop σ))
    _ = SY.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex leftTop
          ((TopCat.toSSet.map f).app (op ⦋1⦌) σ)) +
          SY.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex rightTop
            ((TopCat.toSSet.map f).app (op ⦋1⦌) σ)) := by
      exact congrArg₂
        (fun τ₀ τ₁ : singularSimplex Y 1 =>
          SY.ιChainComplex (R := rationalCoefficient.{u}) τ₀ +
            SY.ιChainComplex (R := rationalCoefficient.{u}) τ₁)
        (precompSimplex_map (f := f) (a := leftTop) (σ := σ)).symm
        (precompSimplex_map (f := f) (a := rightTop) (σ := σ)).symm
    _ = SY.ιChainComplex (R := rationalCoefficient.{u}) ((TopCat.toSSet.map f).app (op ⦋1⦌) σ) ≫ sY :=
      (hsY ((TopCat.toSSet.map f).app (op ⦋1⦌) σ)).symm
    _ = (SX.ιChainComplex (R := rationalCoefficient.{u}) σ ≫ F₁) ≫ sY :=
      congrArg (fun k : rationalCoefficient.{u} ⟶ D.X 1 => k ≫ sY) (hF₁ σ).symm
    _ = SX.ιChainComplex (R := rationalCoefficient.{u}) σ ≫ (F₁ ≫ sY) := Category.assoc _ _ _

/-- The filling is natural under the same actual continuous map. -/
theorem h1_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) :
    h1 X ≫ (rationalSingularChainMap f).f 2 =
      (rationalSingularChainMap f).f 1 ≫ h1 Y := by
  let SX := TopCat.toSSet.obj X
  let SY := TopCat.toSSet.obj Y
  let C := SX.chainComplex rationalCoefficient.{u}
  let D := SY.chainComplex rationalCoefficient.{u}
  let hX : C.X 1 ⟶ C.X 2 := h1 X
  let hY : D.X 1 ⟶ D.X 2 := h1 Y
  let F₁ : C.X 1 ⟶ D.X 1 :=
    (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient.{u}).f 1
  let F₂ : C.X 2 ⟶ D.X 2 :=
    (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient.{u}).f 2
  have hhX (σ : singularSimplex X 1) :
      SX.ιChainComplex (R := rationalCoefficient.{u}) σ ≫ hX =
        SX.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex triangleTop σ) := by
    exact ι_h1 X σ
  have hhY (τ : singularSimplex Y 1) :
      SY.ιChainComplex (R := rationalCoefficient.{u}) τ ≫ hY =
        SY.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex triangleTop τ) := by
    exact ι_h1 Y τ
  have hF₁ (τ : singularSimplex X 1) :
      SX.ιChainComplex (R := rationalCoefficient.{u}) τ ≫ F₁ =
        SY.ιChainComplex (R := rationalCoefficient.{u})
          ((TopCat.toSSet.map f).app (op ⦋1⦌) τ) := by
    exact SSet.ι_chainComplexMap_f (X := SX) (Y := SY)
      (f := TopCat.toSSet.map f) (R := rationalCoefficient.{u}) τ
  have hF₂ (τ : singularSimplex X 2) :
      SX.ιChainComplex (R := rationalCoefficient.{u}) τ ≫ F₂ =
        SY.ιChainComplex (R := rationalCoefficient.{u})
          ((TopCat.toSSet.map f).app (op ⦋2⦌) τ) := by
    exact SSet.ι_chainComplexMap_f (X := SX) (Y := SY)
      (f := TopCat.toSSet.map f) (R := rationalCoefficient.{u}) τ
  change hX ≫ F₂ = F₁ ≫ hY
  apply SX.chainComplex_hom_ext (R := rationalCoefficient.{u})
  intro σ
  change singularSimplex X 1 at σ
  calc
    _ = (SX.ιChainComplex (R := rationalCoefficient.{u}) σ ≫ hX) ≫ F₂ := (Category.assoc _ _ _).symm
    _ = SX.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex triangleTop σ) ≫ F₂ :=
      congrArg (fun k : rationalCoefficient.{u} ⟶ C.X 2 => k ≫ F₂) (hhX σ)
    _ = SY.ιChainComplex (R := rationalCoefficient.{u}) ((TopCat.toSSet.map f).app (op ⦋2⦌)
          (precompSimplex triangleTop σ)) := hF₂ (precompSimplex triangleTop σ)
    _ = SY.ιChainComplex (R := rationalCoefficient.{u}) (precompSimplex triangleTop
          ((TopCat.toSSet.map f).app (op ⦋1⦌) σ)) := by
      exact congrArg
        (fun τ : singularSimplex Y 2 =>
          SY.ιChainComplex (R := rationalCoefficient.{u}) τ)
        (precompSimplex_map (f := f) (a := triangleTop) (σ := σ)).symm
    _ = SY.ιChainComplex (R := rationalCoefficient.{u}) ((TopCat.toSSet.map f).app (op ⦋1⦌) σ) ≫ hY :=
      (hhY ((TopCat.toSSet.map f).app (op ⦋1⦌) σ)).symm
    _ = (SX.ιChainComplex (R := rationalCoefficient.{u}) σ ≫ F₁) ≫ hY :=
      congrArg (fun k : rationalCoefficient.{u} ⟶ D.X 1 => k ≫ hY) (hF₁ σ).symm
    _ = SX.ιChainComplex (R := rationalCoefficient.{u}) σ ≫ (F₁ ≫ hY) := Category.assoc _ _ _

/-- Both generators in the actual subdivision remain in the original image. -/
theorem sd1_generator_ranges (X : TopCat.{u}) (σ : singularSimplex X 1) :
    (Set.range (precompSimplex leftTop σ).down ⊆ Set.range σ.down) ∧
      (Set.range (precompSimplex rightTop σ).down ⊆ Set.range σ.down) := by
  exact ⟨precompSimplex_range_subset leftTop σ, precompSimplex_range_subset rightTop σ⟩

/-- The actual filling generator also remains in that same image. -/
theorem h1_generator_range (X : TopCat.{u}) (σ : singularSimplex X 1) :
    Set.range (precompSimplex triangleTop σ).down ⊆ Set.range σ.down := by
  exact precompSimplex_range_subset triangleTop σ

end KnotHolonomy.ProofExecution20261021.Task0304SingularMidpointSubdivisionOne
