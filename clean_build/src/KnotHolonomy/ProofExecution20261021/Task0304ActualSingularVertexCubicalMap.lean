import KnotHolonomy.ProofExecution20261021.Task0304ActualLatticeWordCubicalMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Actual singular-to-cubical vertex maps in degrees zero through three.
All coefficient values of the actual singular coproduct are prescribed.
No openness, affine-simplex, smallness or geometric-filling premise is used.
SOURCE ONLY draft; no native/import/printer/probe has been executed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

namespace M740Internal
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj RQ
private abbrev chains (Y : TopCat.{u}) := chainFunctor.obj Y
private abbrev singular (Y : TopCat.{u}) := TopCat.toSSet.obj Y
private abbrev simplices (Y : TopCat.{u}) (n : ℕ) := (singular Y).obj (Opposite.op ⦋n⦌)
private abbrev L := Fin 3 → ℤ
private abbrev C0 := L →₀ ℚ
private abbrev C12 := (Fin 3 × L) →₀ ℚ
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 : Type u := ULift.{u} E3

/-- The coefficient map really takes arbitrary ULift-Q input and is Q-linear. -/
private def coefficientMap (V : Type) [AddCommGroup V] [Module ℚ V] (v : V) :
    RQ.{u} ⟶ (ModuleCat.of ℚ (ULift.{u} V) : ModuleCat.{u} ℚ) :=
  ModuleCat.ofHom {
    toFun := fun a => ULift.up (a.down • v)
    map_add' := by
      intro a b
      apply ULift.ext
      change (a.down + b.down) • v = a.down • v + b.down • v
      exact add_smul a.down b.down v
    map_smul' := by
      intro r a
      apply ULift.ext
      change (r * a.down) • v = r • (a.down • v)
      exact mul_smul r a.down v }

/-- Canonical descent in ModuleCat.u followed by linear down to Type0 V. -/
private def extendVertices (Y : TopCat.{u}) (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℚ V] (v : simplices Y n → V) :
    (chains Y).X n →ₗ[ℚ] V :=
  (ULift.moduleEquiv : ULift.{u} V ≃ₗ[ℚ] V).toLinearMap.comp
    ((Sigma.desc (fun σ : simplices Y n => coefficientMap V (v σ))).hom)

private theorem extendVertices_iota (Y : TopCat.{u}) (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℚ V] (v : simplices Y n → V)
    (σ : simplices Y n) (a : ULift.{u} ℚ) :
    extendVertices Y n V v (((singular Y).ιChainComplex (R := RQ) σ).hom a) =
      a.down • v σ := by
  have h : (singular Y).ιChainComplex (R := RQ) σ ≫
      Sigma.desc (fun τ : simplices Y n => coefficientMap V (v τ)) =
        coefficientMap V (v σ) := by
    simp only [SSet.ιChainComplex, Sigma.ι_comp_desc]
  have h' := congrArg
    (fun f : RQ ⟶ (ModuleCat.of ℚ (ULift.{u} V) : ModuleCat.{u} ℚ) =>
      (f.hom a).down) h
  exact h'

/-- Extensionality on every actual coefficient summand, with Type0 target. -/
private theorem linearMap_ext_iota (Y : TopCat.{u}) (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℚ V]
    (f g : (chains Y).X n →ₗ[ℚ] V)
    (h : ∀ (σ : simplices Y n) (a : ULift.{u} ℚ),
      f (((singular Y).ιChainComplex (R := RQ) σ).hom a) =
        g (((singular Y).ιChainComplex (R := RQ) σ).hom a)) : f = g := by
  let up : V →ₗ[ℚ] ULift.{u} V :=
    (ULift.moduleEquiv : ULift.{u} V ≃ₗ[ℚ] V).symm.toLinearMap
  let fl : (chains Y).X n ⟶ (ModuleCat.of ℚ (ULift.{u} V) : ModuleCat.{u} ℚ) :=
    ModuleCat.ofHom (up.comp f)
  let gl : (chains Y).X n ⟶ (ModuleCat.of ℚ (ULift.{u} V) : ModuleCat.{u} ℚ) :=
    ModuleCat.ofHom (up.comp g)
  have hfg : fl = gl := by
    apply SSet.chainComplex_hom_ext (X := singular Y) (R := RQ)
    intro σ
    apply ModuleCat.hom_ext
    ext a
    exact h σ a
  ext z
  exact congrArg (fun F : (chains Y).X n ⟶
    (ModuleCat.of ℚ (ULift.{u} V) : ModuleCat.{u} ℚ) => (F.hom z).down) hfg

private def evalAt (M : ModuleCat.{u} ℚ) (a : ULift.{u} ℚ) : (RQ ⟶ M) →+ M where
  toFun f := f.hom a
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evalAt_comp {M N : ModuleCat.{u} ℚ}
    (a : ULift.{u} ℚ) (f : RQ ⟶ M) (g : M ⟶ N) :
    evalAt N a (f ≫ g) = g.hom (evalAt M a f) := rfl

private theorem evalAt_apply (M : ModuleCat.{u} ℚ) (a : ULift.{u} ℚ) (f : RQ ⟶ M) :
    evalAt M a f = f.hom a := rfl

/-- The actual singular differential evaluated at arbitrary coefficients. -/
private theorem boundary_iota (Y : TopCat.{u}) (n : ℕ)
    (σ : simplices Y (n + 1)) (a : ULift.{u} ℚ) :
    ((chains Y).d (n + 1) n).hom
        (((singular Y).ιChainComplex (R := RQ) σ).hom a) =
      ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val •
        (((singular Y).ιChainComplex (R := RQ) ((singular Y).δ i σ)).hom a) := by
  change (((singular Y).chainComplex RQ).d (n + 1) n).hom
      (((singular Y).ιChainComplex (R := RQ) σ).hom a) =
    ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val •
      (((singular Y).ιChainComplex (R := RQ) ((singular Y).δ i σ)).hom a)
  have h := congrArg (evalAt (((singular Y).chainComplex RQ).X n) a)
    (SSet.ιChainComplex_d (X := singular Y) (R := RQ) σ)
  simp only [map_sum, map_zsmul, evalAt_comp] at h
  simp only [evalAt_apply] at h
  simpa only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

/-- The coproduct extension respects the actual singular boundary whenever
its literal vertex values respect all actual faces. -/
private theorem extendVertices_chain (Y : TopCat.{u}) (n : ℕ)
    (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (v : simplices Y (n + 1) → V) (w : simplices Y n → W) (d : V →ₗ[ℚ] W)
    (hface : ∀ σ : simplices Y (n + 1),
      d (v σ) = ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • w ((singular Y).δ i σ)) :
    d.comp (extendVertices Y (n + 1) V v) =
      (extendVertices Y n W w).comp (((chains Y).d (n + 1) n).hom) := by
  apply linearMap_ext_iota Y (n + 1) W
  intro σ a
  change d (extendVertices Y (n + 1) V v
      (((singular Y).ιChainComplex (R := RQ) σ).hom a)) =
    extendVertices Y n W w (((chains Y).d (n + 1) n).hom
      (((singular Y).ιChainComplex (R := RQ) σ).hom a))
  calc
    d (extendVertices Y (n + 1) V v
        (((singular Y).ιChainComplex (R := RQ) σ).hom a)) = a.down • d (v σ) := by
      rw [extendVertices_iota, map_smul]
    _ = ∑ i : Fin (n + 2), a.down • ((-1 : ℚ) ^ i.val • w ((singular Y).δ i σ)) := by
      rw [hface, Finset.smul_sum]
    _ = ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val • (a.down • w ((singular Y).δ i σ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact smul_comm _ _ _
    _ = extendVertices Y n W w (((chains Y).d (n + 1) n).hom
        (((singular Y).ιChainComplex (R := RQ) σ).hom a)) := by
      rw [boundary_iota, map_sum]
      simp only [map_smul]
      apply Finset.sum_congr rfl
      intro i hi
      exact congrArg (fun z : W => (-1 : ℚ) ^ i.val • z)
        (extendVertices_iota Y n W w ((singular Y).δ i σ) a).symm

private def vertexWord (O : Set X3.{u}) (δ : ℝ) (n : ℕ)
    (σ : simplices (TopCat.of ↥O) n) : Fin (n + 1) → L := fun i j =>
  Int.floor ((((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋n⦌) σ)
    (StdSimplex.single i)).val.down j) / δ)

private theorem vertexWord_face (O : Set X3.{u}) (δ : ℝ) (n : ℕ)
    (σ : simplices (TopCat.of ↥O) (n + 1)) (i : Fin (n + 2)) :
    vertexWord O δ n ((singular (TopCat.of ↥O)).δ i σ) =
      fun j => vertexWord O δ (n + 1) σ (i.succAbove j) := by
  funext j k
  have h := TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of ↥O) σ i
    (StdSimplex.single (R := ℝ) j)
  have h' := congrArg (fun x : ↥O => Int.floor (x.val.down k / δ)) h
  simpa only [vertexWord, singular, StdSimplex.map_single] using h'

private def vertexQ0 (v : Fin 1 → L) : C0 := Finsupp.single (v 0) (1 : ℚ)

private theorem vertexQ0_faces (v : Fin 2 → L) :
    Finsupp.single (v 1) (1 : ℚ) - Finsupp.single (v 0) (1 : ℚ) =
      ∑ i : Fin 2, (-1 : ℚ) ^ i.val • vertexQ0 (fun j : Fin 1 => v (i.succAbove j)) := by
  norm_num [vertexQ0, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succAbove] <;> abel

end M740Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSingularVertexCubicalMap
open M740Internal

/-- ONE actual cubical package, with actual singular vertex chain maps and
zero cubical image of each actual singular three-cycle. -/
theorem actual_singular_vertex_cubical_map :
  let L := Fin 3 → ℤ
  ∃ d3 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
    (∀ (c : L →₀ ℚ) (i : Fin 3) (k : L),
      d3 c (i, k) = (-1 : ℚ) ^ i.val *
        (c (k - Pi.single i 1) - c k)) ∧
    Function.Injective d3 ∧
    ∃ d2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ),
      (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
        d2 f (0, k) = -(f (1, k - Pi.single (2 : Fin 3) 1) - f (1, k))
          - (f (2, k - Pi.single (1 : Fin 3) 1) - f (2, k))) ∧
      (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
        d2 f (1, k) = -(f (0, k - Pi.single (2 : Fin 3) 1) - f (0, k))
          + (f (2, k - Pi.single (0 : Fin 3) 1) - f (2, k))) ∧
      (∀ (f : (Fin 3 × L) →₀ ℚ) (k : L),
        d2 f (2, k) = (f (0, k - Pi.single (1 : Fin 3) 1) - f (0, k))
          + (f (1, k - Pi.single (0 : Fin 3) 1) - f (1, k))) ∧
      ∃ d1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ),
        (∀ (e : (Fin 3 × L) →₀ ℚ) (k : L),
          d1 e k = ∑ i : Fin 3, (e (i, k - Pi.single i 1) - e (i, k))) ∧
        d2.comp d3 = 0 ∧ d1.comp d2 = 0 ∧
        (∀ a : L,
        ∃ (H0 : (L →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
          (H1 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
          (H2 : ((Fin 3 × L) →₀ ℚ) →ₗ[ℚ] (L →₀ ℚ)),
          (∀ c : L →₀ ℚ,
            d1 (H0 c) = c - (c.sum (fun _ q => q)) • Finsupp.single a (1 : ℚ)) ∧
          d2.comp H1 + H0.comp d1 = LinearMap.id ∧
          d3.comp H2 + H1.comp d2 = LinearMap.id ∧
          H2.comp d3 = LinearMap.id ∧
          ∀ b : L, (∀ j : Fin 3, a j ≤ b j) →
            (∀ c : L →₀ ℚ,
              (∀ k ∈ c.support, ∀ j : Fin 3, a j ≤ k j ∧ k j ≤ b j) →
              ∀ e ∈ (H0 c).support, ∀ j : Fin 3,
                a j ≤ e.2 j ∧ e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ b j) ∧
            (∀ e : (Fin 3 × L) →₀ ℚ,
              (∀ k ∈ e.support, ∀ j : Fin 3,
                a j ≤ k.2 j ∧ k.2 j + (if j = k.1 then (1 : ℤ) else 0) ≤ b j) →
              ∀ f ∈ (H1 e).support, ∀ j : Fin 3,
                a j ≤ f.2 j ∧ f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ b j) ∧
            (∀ f : (Fin 3 × L) →₀ ℚ,
              (∀ k ∈ f.support, ∀ j : Fin 3,
                a j ≤ k.2 j ∧ k.2 j + (if j ≠ k.1 then (1 : ℤ) else 0) ≤ b j) →
              ∀ k ∈ (H2 f).support, ∀ j : Fin 3,
                a j ≤ k j ∧ k j + 1 ≤ b j)) ∧
        let lower : (n : ℕ) → (Fin (n + 1) → L) → L := fun n v j =>
          (Finset.univ : Finset (Fin (n + 1))).inf'
            ⟨0, Finset.mem_univ 0⟩ (fun i => v i j)
        let upper : (n : ℕ) → (Fin (n + 1) → L) → L := fun n v j =>
          (Finset.univ : Finset (Fin (n + 1))).sup'
            ⟨0, Finset.mem_univ 0⟩ (fun i => v i j)
        ∃ (q1 : (Fin 2 → L) → ((Fin 3 × L) →₀ ℚ))
          (q2 : (Fin 3 → L) → ((Fin 3 × L) →₀ ℚ))
          (q3 : (Fin 4 → L) → (L →₀ ℚ)),
          (∀ v : Fin 2 → L,
            d1 (q1 v) = Finsupp.single (v 1) (1 : ℚ) -
              Finsupp.single (v 0) (1 : ℚ)) ∧
          (∀ v : Fin 3 → L,
            d2 (q2 v) = ∑ i : Fin 3, (-1 : ℚ) ^ i.val •
              q1 (fun j : Fin 2 => v (i.succAbove j))) ∧
          (∀ v : Fin 4 → L,
            d3 (q3 v) = ∑ i : Fin 4, (-1 : ℚ) ^ i.val •
              q2 (fun j : Fin 3 => v (i.succAbove j))) ∧
          (∀ v : Fin 5 → L,
            ∑ i : Fin 5, (-1 : ℚ) ^ i.val •
              q3 (fun j : Fin 4 => v (i.succAbove j)) = 0) ∧
          (∀ (v : Fin 2 → L) (e : Fin 3 × L), e ∈ (q1 v).support →
            ∀ j : Fin 3, lower 1 v j ≤ e.2 j ∧
              e.2 j + (if j = e.1 then (1 : ℤ) else 0) ≤ upper 1 v j) ∧
          (∀ (v : Fin 3 → L) (f : Fin 3 × L), f ∈ (q2 v).support →
            ∀ j : Fin 3, lower 2 v j ≤ f.2 j ∧
              f.2 j + (if j ≠ f.1 then (1 : ℤ) else 0) ≤ upper 2 v j) ∧
          (∀ (v : Fin 4 → L) (k : L), k ∈ (q3 v).support →
            ∀ j : Fin 3, lower 3 v j ≤ k j ∧ k j + 1 ≤ upper 3 v j) ∧
          let E := EuclideanSpace ℝ (Fin 3)
          let X : Type u := ULift.{u} E
          let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
          let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
            (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
          ∀ (O : Set X),
          let Y : TopCat.{u} := TopCat.of ↥O
          let Sing := TopCat.toSSet.obj Y
          ∀ (δ : ℝ), 0 < δ →
          let word : (n : ℕ) → Sing.obj (Opposite.op ⦋n⦌) → (Fin (n + 1) → L) :=
            fun n σ i j => Int.floor
              ((((Y.toSSetObjEquiv (Opposite.op ⦋n⦌) σ)
                (Convexity.StdSimplex.single i)).val.down j) / δ)
          ∃ (Q0 : (C.obj Y).X 0 →ₗ[ℚ] (L →₀ ℚ))
            (Q1 : (C.obj Y).X 1 →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
            (Q2 : (C.obj Y).X 2 →ₗ[ℚ] ((Fin 3 × L) →₀ ℚ))
            (Q3 : (C.obj Y).X 3 →ₗ[ℚ] (L →₀ ℚ)),
            (∀ (σ : Sing.obj (Opposite.op ⦋0⦌)) (a : ULift.{u} ℚ),
              Q0 ((Sing.ιChainComplex (R := R) σ).hom a) =
                a.down • Finsupp.single (word 0 σ 0) (1 : ℚ)) ∧
            (∀ (σ : Sing.obj (Opposite.op ⦋1⦌)) (a : ULift.{u} ℚ),
              Q1 ((Sing.ιChainComplex (R := R) σ).hom a) = a.down • q1 (word 1 σ)) ∧
            (∀ (σ : Sing.obj (Opposite.op ⦋2⦌)) (a : ULift.{u} ℚ),
              Q2 ((Sing.ιChainComplex (R := R) σ).hom a) = a.down • q2 (word 2 σ)) ∧
            (∀ (σ : Sing.obj (Opposite.op ⦋3⦌)) (a : ULift.{u} ℚ),
              Q3 ((Sing.ιChainComplex (R := R) σ).hom a) = a.down • q3 (word 3 σ)) ∧
            d1.comp Q1 = Q0.comp (((C.obj Y).d 1 0).hom) ∧
            d2.comp Q2 = Q1.comp (((C.obj Y).d 2 1).hom) ∧
            d3.comp Q3 = Q2.comp (((C.obj Y).d 3 2).hom) ∧
            ∀ (z : (C.obj Y).X 3), ((C.obj Y).d 3 2).hom z = 0 → Q3 z = 0 := by
  classical
  dsimp only
  have hParent :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualLatticeWordCubicalMap.actual_lattice_word_cubical_map
  dsimp only at hParent
  obtain ⟨d3, h3, hinj, d2, h20, h21, h22, d1, h1, h23zero, h12zero, hFill,
    q1, q2, q3, hq1, hq2, hq3, hq4, hs1, hs2, hs3⟩ := hParent
  refine ⟨d3, h3, hinj, d2, h20, h21, h22, d1, h1, h23zero, h12zero, hFill,
    q1, q2, q3, hq1, hq2, hq3, hq4, hs1, hs2, hs3, ?_⟩
  intro O δ hδ
  let Y : TopCat.{u} := TopCat.of ↥O
  let v0 : simplices Y 0 → C0 := fun σ => vertexQ0 (vertexWord O δ 0 σ)
  let v1 : simplices Y 1 → C12 := fun σ => q1 (vertexWord O δ 1 σ)
  let v2 : simplices Y 2 → C12 := fun σ => q2 (vertexWord O δ 2 σ)
  let v3 : simplices Y 3 → C0 := fun σ => q3 (vertexWord O δ 3 σ)
  let Q0 := extendVertices Y 0 C0 v0
  let Q1 := extendVertices Y 1 C12 v1
  let Q2 := extendVertices Y 2 C12 v2
  let Q3 := extendVertices Y 3 C0 v3
  have hc1 : d1.comp Q1 = Q0.comp (((chains Y).d 1 0).hom) := by
    apply extendVertices_chain Y 0 C12 C0 v1 v0 d1
    intro σ
    change d1 (q1 (vertexWord O δ 1 σ)) =
      ∑ i : Fin 2, (-1 : ℚ) ^ i.val • vertexQ0
        (vertexWord O δ 0 ((singular Y).δ i σ))
    simpa only [Y, vertexWord_face] using
      (hq1 (vertexWord O δ 1 σ)).trans (vertexQ0_faces (vertexWord O δ 1 σ))
  have hc2 : d2.comp Q2 = Q1.comp (((chains Y).d 2 1).hom) := by
    apply extendVertices_chain Y 1 C12 C12 v2 v1 d2
    intro σ
    change d2 (q2 (vertexWord O δ 2 σ)) =
      ∑ i : Fin 3, (-1 : ℚ) ^ i.val • q1
        (vertexWord O δ 1 ((singular Y).δ i σ))
    simpa only [Y, vertexWord_face] using hq2 (vertexWord O δ 2 σ)
  have hc3 : d3.comp Q3 = Q2.comp (((chains Y).d 3 2).hom) := by
    apply extendVertices_chain Y 2 C0 C12 v3 v2 d3
    intro σ
    change d3 (q3 (vertexWord O δ 3 σ)) =
      ∑ i : Fin 4, (-1 : ℚ) ^ i.val • q2
        (vertexWord O δ 2 ((singular Y).δ i σ))
    simpa only [Y, vertexWord_face] using hq3 (vertexWord O δ 3 σ)
  refine ⟨Q0, Q1, Q2, Q3, ?_, ?_, ?_, ?_, hc1, hc2, hc3, ?_⟩
  · intro σ a
    exact extendVertices_iota Y 0 C0 v0 σ a
  · intro σ a
    exact extendVertices_iota Y 1 C12 v1 σ a
  · intro σ a
    exact extendVertices_iota Y 2 C12 v2 σ a
  · intro σ a
    exact extendVertices_iota Y 3 C0 v3 σ a
  · intro z hz
    have hz' : ((chains Y).d 3 2).hom z = 0 := hz
    apply hinj
    have h := LinearMap.congr_fun hc3 z
    simpa only [LinearMap.comp_apply, hz', map_zero] using h

end KnotHolonomy.ProofExecution20261021.Task0304ActualSingularVertexCubicalMap
