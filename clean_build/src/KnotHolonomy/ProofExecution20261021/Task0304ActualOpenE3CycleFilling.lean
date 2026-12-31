import KnotHolonomy.ProofExecution20261021.Task0304ActualFineControlledCycleLift
import KnotHolonomy.ProofExecution20261021.Task0304ActualFloorWordBoxMargin
import KnotHolonomy.ProofExecution20261021.Task0304ActualAffineWordComparison
import Mathlib.Topology.MetricSpace.Bounded
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual filling of every rational singular three-cycle in an open E3 subset.
This source consumes ONE coherent affine-word package and fine original cycles.
SOURCE ONLY draft; native/import/probe/printer awaits future registration and
actual M742 parent artifact. No global W class or Gauss assertion is made. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial

open private M729SubtypeChainRangeFragment.actualC
  M729SubtypeChainRangeFragment.actualGen
  M729SubtypeChainRangeFragment.actualSubsetChainMap
  M729SubtypeChainRangeFragment.actualSubtype_lift_iff
  M729SubtypeChainRangeFragment.actualSubtype_degree_injective
  from KnotHolonomy.ProofExecution20261021.Task0304ActualCubicalSingularRealization
open private M740Internal.vertexWord M740Internal.vertexWord_face
  from KnotHolonomy.ProofExecution20261021.Task0304ActualSingularVertexCubicalMap

namespace M747Internal
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 : Type u := ULift.{u} E3
private abbrev L := Fin 3 → ℤ
private abbrev C0 := L →₀ ℚ
private abbrev RQ : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev Δ (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev sing (Y : Type u) [TopologicalSpace Y] := TopCat.toSSet.obj (TopCat.of Y)
private abbrev chains (Y : Type u) [TopologicalSpace Y] : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  SSet.chainComplex (sing Y) RQ
private abbrev Cglob := chains X3.{u}
private abbrev incl (O : Set X3.{u}) : chains ↥O ⟶ Cglob :=
  M729SubtypeChainRangeFragment.actualSubsetChainMap X3 O
private def unit (A : SSet.{u}) (n : ℕ) (σ : A.obj (Opposite.op ⦋n⦌))
    (a : ULift.{u} ℚ) : (A.chainComplex RQ).X n :=
  (A.ιChainComplex (R := RQ) σ).hom a
private abbrev gen (n : ℕ) (σ : C(Δ n, X3.{u})) : Cglob.X n :=
  M729SubtypeChainRangeFragment.actualGen X3 n σ
private def supported (n : ℕ) (K : Set X3.{u}) : Submodule ℚ (Cglob.X n) :=
  Submodule.span ℚ ((gen n) '' Set.ofPred (fun σ : C(Δ n, X3) => Set.range σ ⊆ K))
private def lower (n : ℕ) (v : Fin (n + 1) → L) (j : Fin 3) : ℤ :=
  (Finset.univ : Finset (Fin (n + 1))).inf' ⟨0, Finset.mem_univ 0⟩ (fun i => v i j)
private def upper (n : ℕ) (v : Fin (n + 1) → L) (j : Fin 3) : ℤ :=
  (Finset.univ : Finset (Fin (n + 1))).sup' ⟨0, Finset.mem_univ 0⟩ (fun i => v i j)
private def wordBox (δ : ℝ) (n : ℕ) (v : Fin (n + 1) → L) : Set X3.{u} :=
  Set.ofPred (fun x => ∀ j : Fin 3,
    δ * (lower n v j : ℝ) ≤ x.down j ∧ x.down j ≤ δ * (upper n v j : ℝ))
private def word (O : Set X3.{u}) (S : (sing ↥O).Subcomplex) (δ : ℝ) (n : ℕ)
    (σ : S.toSSet.obj (Opposite.op ⦋n⦌)) : Fin (n + 1) → L :=
  M740Internal.vertexWord O δ n σ.val

private theorem word_face (O : Set X3.{u}) (S : (sing ↥O).Subcomplex) (δ : ℝ)
    (n : ℕ) (σ : S.toSSet.obj (Opposite.op ⦋n + 1⦌)) (i : Fin (n + 2)) :
    word O S δ n (S.toSSet.δ i σ) = fun j => word O S δ (n + 1) σ (i.succAbove j) := by
  exact M740Internal.vertexWord_face O δ n σ.val i

private theorem supported_mono (n : ℕ) {K T : Set X3.{u}} (h : K ⊆ T) :
    supported n K ≤ supported n T := by
  apply Submodule.span_mono
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨σ, fun x hx => h (hσ hx), rfl⟩

/-- All actual coefficient values are retained in the same-u coproduct descent. -/
private def coefficientMap (M : ModuleCat.{u} ℚ) (v : M) : RQ ⟶ M :=
  ModuleCat.ofHom {
    toFun := fun a => a.down • v
    map_add' := fun a b => add_smul a.down b.down v
    map_smul' := fun r a => mul_smul r a.down v }
private def extend (A : SSet.{u}) (n : ℕ) (M : ModuleCat.{u} ℚ)
    (v : A.obj (Opposite.op ⦋n⦌) → M) : (A.chainComplex RQ).X n →ₗ[ℚ] M :=
  (Sigma.desc (fun σ => coefficientMap M (v σ))).hom
private theorem extend_unit (A : SSet.{u}) (n : ℕ) (M : ModuleCat.{u} ℚ)
    (v : A.obj (Opposite.op ⦋n⦌) → M) (σ : A.obj (Opposite.op ⦋n⦌))
    (a : ULift.{u} ℚ) : extend A n M v (unit A n σ a) = a.down • v σ := by
  have h : A.ιChainComplex (R := RQ) σ ≫
      Sigma.desc (fun τ => coefficientMap M (v τ)) = coefficientMap M (v σ) := by
    simp only [SSet.ιChainComplex, Sigma.ι_comp_desc]
  exact congrArg (fun f : RQ ⟶ M => f.hom a) h
private theorem unit_scale (A : SSet.{u}) (n : ℕ) (σ : A.obj (Opposite.op ⦋n⦌))
    (a : ULift.{u} ℚ) : unit A n σ a = a.down • unit A n σ (ULift.up (1 : ℚ)) := by
  have ha : a = a.down • (ULift.up (1 : ℚ) : ULift.{u} ℚ) := by
    apply ULift.ext
    simp
  let f : RQ ⟶ (A.chainComplex RQ).X n := A.ιChainComplex (R := RQ) σ
  change f.hom a = a.down • f.hom (ULift.up (1 : ℚ))
  calc
    f.hom a = f.hom (a.down • (ULift.up (1 : ℚ) : ULift.{u} ℚ)) :=
      congrArg (fun b => f.hom b) ha
    _ = a.down • f.hom (ULift.up (1 : ℚ)) := map_smul f.hom a.down _
private theorem linear_ext_units (A : SSet.{u}) (n : ℕ) (M : ModuleCat.{u} ℚ)
    (f g : (A.chainComplex RQ).X n →ₗ[ℚ] M)
    (h : ∀ σ : A.obj (Opposite.op ⦋n⦌),
      f (unit A n σ (ULift.up (1 : ℚ))) = g (unit A n σ (ULift.up (1 : ℚ)))) : f = g := by
  have hm : (ModuleCat.ofHom f : (A.chainComplex RQ).X n ⟶ M) = ModuleCat.ofHom g := by
    apply SSet.chainComplex_hom_ext (X := A) (R := RQ)
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change f (unit A n σ a) = g (unit A n σ a)
    rw [unit_scale, map_smul, map_smul, h σ]
  exact congrArg ModuleCat.Hom.hom hm
private theorem unit_map {A B : SSet.{u}} (g : A ⟶ B) (n : ℕ)
    (σ : A.obj (Opposite.op ⦋n⦌)) (a : ULift.{u} ℚ) :
    ((SSet.chainComplexMap g RQ).f n).hom (unit A n σ a) =
      unit B n (g.app (Opposite.op ⦋n⦌) σ) a := by
  exact congrArg (fun f : RQ ⟶ (B.chainComplex RQ).X n => f.hom a)
    (SSet.ι_chainComplexMap_f A B g RQ σ)
private def evalAt (M : ModuleCat.{u} ℚ) (a : ULift.{u} ℚ) : (RQ ⟶ M) →+ M where
  toFun f := f.hom a
  map_zero' := rfl
  map_add' _ _ := rfl
private theorem evalAt_comp {M N : ModuleCat.{u} ℚ} (a : ULift.{u} ℚ)
    (f : RQ ⟶ M) (g : M ⟶ N) : evalAt N a (f ≫ g) = g.hom (evalAt M a f) := rfl
private theorem evalAt_apply (M : ModuleCat.{u} ℚ) (a : ULift.{u} ℚ) (f : RQ ⟶ M) :
    evalAt M a f = f.hom a := rfl
private theorem boundary_unit (A : SSet.{u}) (n : ℕ)
    (σ : A.obj (Opposite.op ⦋n + 1⦌)) :
    ((A.chainComplex RQ).d (n + 1) n).hom (unit A (n + 1) σ (ULift.up (1 : ℚ))) =
      ∑ i : Fin (n + 2), (-1 : ℚ) ^ i.val •
        unit A n (A.δ i σ) (ULift.up (1 : ℚ)) := by
  have h := congrArg (evalAt ((A.chainComplex RQ).X n) (ULift.up (1 : ℚ)))
    (SSet.ιChainComplex_d (X := A) (R := RQ) σ)
  simp only [map_sum, map_zsmul, evalAt_comp] at h
  simp only [evalAt_apply] at h
  simpa only [unit, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one] using h

private theorem simplex_vertex_cluster (O : Set X3.{u}) (σ : (sing ↥O).obj (Opposite.op ⦋3⦌))
    (η : ℝ)
    (hdiam : Metric.diam (Set.range (fun w : Δ 3 =>
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ) w).val.down)) ≤ η) :
    ∀ i : Fin 4,
      ‖((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ) (StdSimplex.single i)).val.down -
        ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ) (StdSimplex.single 0)).val.down‖ ≤ η := by
  let f : Δ 3 → E3 := fun w =>
    ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ) w).val.down
  have hc : Continuous f := continuous_uliftDown.comp
    (continuous_subtype_val.comp
      (TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ).continuous)
  have hb : Bornology.IsBounded (Set.range f) := (isCompact_range hc).isBounded
  intro i
  have hd := Metric.dist_le_diam_of_mem hb
    (Set.mem_range_self (StdSimplex.single i))
    (Set.mem_range_self (StdSimplex.single 0))
  simpa only [f, dist_eq_norm] using hd.trans hdiam

namespace GeometrySupport

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Positive scalar multiplication after the real cast preserves a finite
integer minimum. Both inequalities are proved on the actual extrema. -/
private theorem scaled_int_inf'_eq (δ : ℝ) (hδ : 0 ≤ δ) (f : Fin 4 → ℤ) :
    δ * ((Finset.univ.inf' Finset.univ_nonempty f : ℤ) : ℝ) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 4 => δ * (f i : ℝ)) := by
  apply le_antisymm
  · apply Finset.le_inf' Finset.univ_nonempty
      (fun i : Fin 4 => δ * (f i : ℝ))
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (Int.cast_le.mpr (Finset.inf'_le f hi)) hδ
  · obtain ⟨i, hi, heq⟩ :=
      Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty f
    calc
      Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin 4 => δ * (f k : ℝ)) ≤ δ * (f i : ℝ) :=
        Finset.inf'_le (fun k : Fin 4 => δ * (f k : ℝ)) hi
      _ = δ * ((Finset.univ.inf' Finset.univ_nonempty f : ℤ) : ℝ) := by
        rw [heq]

/-- Positive scalar multiplication after the real cast preserves a finite
integer maximum. In particular, repeated vertices and zero-width sides work. -/
private theorem scaled_int_sup'_eq (δ : ℝ) (hδ : 0 ≤ δ) (f : Fin 4 → ℤ) :
    δ * ((Finset.univ.sup' Finset.univ_nonempty f : ℤ) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 4 => δ * (f i : ℝ)) := by
  apply le_antisymm
  · obtain ⟨i, hi, heq⟩ :=
      Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty f
    calc
      δ * ((Finset.univ.sup' Finset.univ_nonempty f : ℤ) : ℝ) =
          δ * (f i : ℝ) := by rw [heq]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin 4 => δ * (f k : ℝ)) :=
        Finset.le_sup' (fun k : Fin 4 => δ * (f k : ℝ)) hi
  · apply Finset.sup'_le Finset.univ_nonempty
      (fun i : Fin 4 => δ * (f i : ℝ))
    intro i hi
    exact mul_le_mul_of_nonneg_left
      (Int.cast_le.mpr (Finset.le_sup' f hi)) hδ

/-- The actual M742 integer floor word box lies in the SAME O, using M736's
actual physical floor box theorem. No openness hypothesis on O is needed. -/
private theorem floor_word_box_subset
    (O : Set (ULift.{u} E3)) (δ : ℝ) (hδ : 0 < δ)
    (v : Fin 4 → E3) (c : E3) (r : ℝ)
    (hbound : ∀ i : Fin 4, ‖v i - c‖ ≤ r)
    (hcluster : ∀ i : Fin 4, ‖v i - v 0‖ ≤ δ / 4)
    (hClear : Metric.closedBall c (r + 3 * δ) ⊆
      (fun y : E3 => (ULift.up y : ULift.{u} E3)) ⁻¹' O) :
    (Set.ofPred (fun x : ULift.{u} E3 => ∀ j : Fin 3,
      δ * ((Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 4 => Int.floor (v i j / δ)) : ℤ) : ℝ) ≤ x.down j ∧
      x.down j ≤ δ * ((Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 4 => Int.floor (v i j / δ)) : ℤ) : ℝ))) ⊆ O := by
  have hMargin :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualFloorWordBoxMargin.actual_floor_word_box_margin
      δ hδ 3 v c r hbound hcluster
  dsimp only at hMargin
  intro x hx
  have hxPhysicalBox : x.down ∈ (Set.ofPred (fun y : E3 => ∀ j : Fin 3,
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 4 => δ * (Int.floor (v i j / δ) : ℝ)) ≤ y j ∧
      y j ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 4 => δ * (Int.floor (v i j / δ) : ℝ)))) := by
    intro j
    constructor
    · calc
        Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin 4 => δ * (Int.floor (v i j / δ) : ℝ)) =
            δ * ((Finset.univ.inf' Finset.univ_nonempty
              (fun i : Fin 4 => Int.floor (v i j / δ)) : ℤ) : ℝ) :=
          (scaled_int_inf'_eq δ hδ.le (fun i : Fin 4 => Int.floor (v i j / δ))).symm
        _ ≤ x.down j := (hx j).1
    · calc
        x.down j ≤ δ * ((Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin 4 => Int.floor (v i j / δ)) : ℤ) : ℝ) := (hx j).2
        _ = Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin 4 => δ * (Int.floor (v i j / δ) : ℝ)) :=
          scaled_int_sup'_eq δ hδ.le (fun i : Fin 4 => Int.floor (v i j / δ))
  have hxPhysical : x.down ∈
      (fun y : E3 => (ULift.up y : ULift.{u} E3)) ⁻¹' O :=
    (hMargin.2 ((fun y : E3 => (ULift.up y : ULift.{u} E3)) ⁻¹' O) hClear) hxPhysicalBox
  simpa only [Set.mem_preimage, ULift.up_down] using hxPhysical

end GeometrySupport

private theorem controlled_wordBox_subset
    (O : Set X3.{u}) (S : (sing ↥O).Subcomplex) (δ : ℝ) (hδ : 0 < δ)
    (σ : S.toSSet.obj (Opposite.op ⦋3⦌))
    (hS : ∃ (c : E3) (r : ℝ),
      (∀ w : Δ 3,
        ‖((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val) w).val.down - c‖ ≤ r) ∧
      Metric.closedBall c (r + 3 * δ) ⊆ (fun x : E3 => (ULift.up x : X3)) ⁻¹' O)
    (hdiam : Metric.diam (Set.range (fun w : Δ 3 =>
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val) w).val.down)) ≤ δ / 4) :
    wordBox δ 3 (word O S δ 3 σ) ⊆ O := by
  obtain ⟨c, r, hbound, hClear⟩ := hS
  let v : Fin 4 → E3 := fun i =>
    ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val) (StdSimplex.single i)).val.down
  have hv : ∀ i : Fin 4, ‖v i - c‖ ≤ r := fun i => hbound (StdSimplex.single i)
  have hcluster : ∀ i : Fin 4, ‖v i - v 0‖ ≤ δ / 4 :=
    simplex_vertex_cluster O σ.val (δ / 4) hdiam
  exact GeometrySupport.floor_word_box_subset O δ hδ v c r hv hcluster hClear

private abbrev inclTop (O : Set X3.{u}) : TopCat.of ↥O ⟶ TopCat.of X3 :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSubsetInclusion X3 O

/-- The literal M735 rounding formula determines the actual global affine simplex. -/
private theorem rounded_unit_affine (O : Set X3.{u}) (S : (sing ↥O).Subcomplex)
    (B : S.toSSet ⟶ sing ↥O) (δ : ℝ)
    (affine : (n : ℕ) → (Fin (n + 1) → L) → C(Δ n, X3.{u}))
    (hAffine : ∀ (n : ℕ) (v : Fin (n + 1) → L) (w : Δ n),
      (affine n v w).down = ∑ i : Fin (n + 1), w.weights i •
        WithLp.toLp 2 (fun j : Fin 3 => δ * (v i j : ℝ)))
    (hB : ∀ (σ : S.toSSet.obj (Opposite.op ⦋3⦌)) (w : Δ 3),
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌)
        (B.app (Opposite.op ⦋3⦌) σ)) w).val.down =
          ∑ i : Fin 4, w.weights i • WithLp.toLp 2 (fun j : Fin 3 =>
            δ * (Int.floor
              ((((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val)
                (StdSimplex.single i)).val.down j) / δ) : ℝ)))
    (σ : S.toSSet.obj (Opposite.op ⦋3⦌)) :
    ((incl O).f 3).hom (((SSet.chainComplexMap B RQ).f 3).hom
      (unit S.toSSet 3 σ (ULift.up (1 : ℚ)))) =
        gen 3 (affine 3 (word O S δ 3 σ)) := by
  let σO := B.app (Opposite.op ⦋3⦌) σ
  let σX := (TopCat.toSSet.map (inclTop O)).app (Opposite.op ⦋3⦌) σO
  have heq : σX =
      (TopCat.toSSetObjEquiv (TopCat.of X3) (Opposite.op ⦋3⦌)).symm
        (affine 3 (word O S δ 3 σ)) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of X3) (Opposite.op ⦋3⦌)).injective
    simp only [Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro w
    apply ULift.ext
    change ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σO) w).val.down = _
    rw [hB σ w, hAffine 3 (word O S δ 3 σ) w]
    rfl
  have hfirst : ((SSet.chainComplexMap B RQ).f 3).hom
      (unit S.toSSet 3 σ (ULift.up (1 : ℚ))) =
        unit (sing ↥O) 3 σO (ULift.up (1 : ℚ)) := unit_map B 3 σ _
  have hsecond : ((incl O).f 3).hom (unit (sing ↥O) 3 σO (ULift.up (1 : ℚ))) =
      unit (sing X3) 3 σX (ULift.up (1 : ℚ)) :=
    unit_map (TopCat.toSSet.map (inclTop O)) 3 σO _
  rw [hfirst, hsecond, heq]
  rfl

/-- All-coefficient coproduct extension of the selected M742 word comparison. -/
private theorem comparison_chain_identity
    (O : Set X3.{u}) (S : (sing ↥O).Subcomplex) (B : S.toSSet ⟶ sing ↥O) (δ : ℝ)
    (affine : (n : ℕ) → (Fin (n + 1) → L) → C(Δ n, X3.{u}))
    (hAffine : ∀ (n : ℕ) (v : Fin (n + 1) → L) (w : Δ n),
      (affine n v w).down = ∑ i : Fin (n + 1), w.weights i •
        WithLp.toLp 2 (fun j : Fin 3 => δ * (v i j : ℝ)))
    (hB : ∀ (σ : S.toSSet.obj (Opposite.op ⦋3⦌)) (w : Δ 3),
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌)
        (B.app (Opposite.op ⦋3⦌) σ)) w).val.down =
          ∑ i : Fin 4, w.weights i • WithLp.toLp 2 (fun j : Fin 3 =>
            δ * (Int.floor
              ((((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val)
                (StdSimplex.single i)).val.down j) / δ) : ℝ)))
    (q3 : (Fin 4 → L) → C0) (r3 : C0 →ₗ[ℚ] Cglob.X 3)
    (Q3 : (chains ↥O).X 3 →ₗ[ℚ] C0)
    (hQ3 : ∀ (σ : (sing ↥O).obj (Opposite.op ⦋3⦌)) (a : ULift.{u} ℚ),
      Q3 (unit (sing ↥O) 3 σ a) = a.down • q3 (M740Internal.vertexWord O δ 3 σ))
    (H2 : (Fin 3 → L) → Cglob.X 3) (H3 : (Fin 4 → L) → Cglob.X 4)
    (hH3 : ∀ v : Fin 4 → L,
      (Cglob.d 4 3).hom (H3 v) = gen 3 (affine 3 v) - r3 (q3 v) -
        ∑ i : Fin 4, (-1 : ℚ) ^ i.val • H2 (fun j => v (i.succAbove j))) :
    let E3map := extend S.toSSet 3 (Cglob.X 4) (fun σ => H3 (word O S δ 3 σ))
    let E2map := extend S.toSSet 2 (Cglob.X 3) (fun σ => H2 (word O S δ 2 σ))
    let iS : S.toSSet.chainComplex RQ ⟶ chains ↥O := SSet.chainComplexMap S.ι RQ
    ((Cglob.d 4 3).hom).comp E3map =
      ((incl O).f 3).hom.comp ((SSet.chainComplexMap B RQ).f 3).hom -
        r3.comp (Q3.comp (iS.f 3).hom) -
        E2map.comp ((S.toSSet.chainComplex RQ).d 3 2).hom := by
  dsimp only
  let E3map := extend S.toSSet 3 (Cglob.X 4) (fun σ => H3 (word O S δ 3 σ))
  let E2map := extend S.toSSet 2 (Cglob.X 3) (fun σ => H2 (word O S δ 2 σ))
  let iS : S.toSSet.chainComplex RQ ⟶ chains ↥O := SSet.chainComplexMap S.ι RQ
  apply linear_ext_units S.toSSet 3 (Cglob.X 3)
  intro σ
  have h3unit : E3map (unit S.toSSet 3 σ (ULift.up (1 : ℚ))) = H3 (word O S δ 3 σ) := by
    simpa only [E3map, ULift.down_up, one_smul] using
      extend_unit S.toSSet 3 (Cglob.X 4) (fun τ => H3 (word O S δ 3 τ)) σ (ULift.up (1 : ℚ))
  have hq : Q3 ((iS.f 3).hom (unit S.toSSet 3 σ (ULift.up (1 : ℚ)))) =
      q3 (word O S δ 3 σ) := by
    rw [unit_map]
    change Q3 (unit (sing ↥O) 3 σ.val (ULift.up (1 : ℚ))) = q3 (word O S δ 3 σ)
    simpa only [word, ULift.down_up, one_smul] using hQ3 σ.val (ULift.up (1 : ℚ))
  have hfaces : E2map (((S.toSSet.chainComplex RQ).d 3 2).hom
      (unit S.toSSet 3 σ (ULift.up (1 : ℚ)))) =
        ∑ i : Fin 4, (-1 : ℚ) ^ i.val • H2 (fun j => word O S δ 3 σ (i.succAbove j)) := by
    rw [boundary_unit, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul]
    have hiota := extend_unit S.toSSet 2 (Cglob.X 3)
      (fun τ => H2 (word O S δ 2 τ)) (S.toSSet.δ i σ) (ULift.up (1 : ℚ))
    simpa only [E2map, ULift.down_up, one_smul, word_face] using
      congrArg (fun x : Cglob.X 3 => (-1 : ℚ) ^ i.val • x) hiota
  simp only [LinearMap.comp_apply, LinearMap.sub_apply]
  rw [h3unit, hH3, rounded_unit_affine O S B δ affine hAffine hB σ, hq, hfaces]

/-- Range-span lifting and actual Mono reflect the global boundary into SAME O. -/
private theorem supported_boundary_lift (O : Set X3.{u})
    (z : (chains ↥O).X 3) (w : Cglob.X 4)
    (hw : w ∈ supported 4 O)
    (hd : (Cglob.d 4 3).hom w = ((incl O).f 3).hom z) :
    ∃ wO : (chains ↥O).X 4, ((chains ↥O).d 4 3).hom wO = z := by
  obtain ⟨wO, hwO⟩ :=
    (M729SubtypeChainRangeFragment.actualSubtype_lift_iff X3 O 4 w).mpr hw
  refine ⟨wO, ?_⟩
  apply M729SubtypeChainRangeFragment.actualSubtype_degree_injective X3 O 3
  have h := congrArg
    (fun f : (chains ↥O).X 4 ⟶ Cglob.X 3 => f.hom wO) ((incl O).comm 4 3)
  calc
    ((incl O).f 3).hom (((chains ↥O).d 4 3).hom wO) =
        (Cglob.d 4 3).hom (((incl O).f 4).hom wO) := h.symm
    _ = (Cglob.d 4 3).hom w := by rw [hwO]
    _ = ((incl O).f 3).hom z := hd

end M747Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3CycleFilling
open M747Internal

/-- Every actual rational singular three-cycle in an open physical E3 subset
bounds an actual four-chain in that SAME open subset. -/
theorem actual_open_e3_cycle_filling :
  let E := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  ∀ (O : Set X), IsOpen O →
    ∀ (z : (C.obj (TopCat.of ↥O)).X 3),
      ((C.obj (TopCat.of ↥O)).d 3 2).hom z = 0 →
        ∃ b4 : (C.obj (TopCat.of ↥O)).X 4,
          ((C.obj (TopCat.of ↥O)).d 4 3).hom b4 = z := by
  classical
  dsimp only
  change ∀ (O : Set X3.{u}), IsOpen O → ∀ (z : (chains ↥O).X 3),
    ((chains ↥O).d 3 2).hom z = 0 →
      ∃ b4 : (chains ↥O).X 4, ((chains ↥O).d 4 3).hom b4 = z
  intro O hO z hz
  obtain ⟨F, ε, hε, hzF, hClear, S, B, hS, hB, P, hRound, hOldLift, hFine⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualFineControlledCycleLift.actual_fine_controlled_cycle_lift.{u} O hO z
  let δ : ℝ := ε / 12
  have hδ : 0 < δ := div_pos hε (by norm_num)
  let η : ℝ := δ / 4
  have hη : 0 < η := div_pos hδ (by norm_num)
  obtain ⟨zS, hzS, G, hzG, hDiam, bOriginal, hbOriginal⟩ := hFine η hη hz
  obtain ⟨bRound, hbRound⟩ := hRound zS hzS
  have hPackage :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualAffineWordComparison.actual_affine_word_comparison.{u}
  dsimp only at hPackage
  obtain ⟨d3, hd3, hd3inj, d2, hd20, hd21, hd22, d1, hd1, hdd23, hdd12, hContract,
    q1, q2, q3, hq1, hq2, hq3, hq4, hq1support, hq2support, hq3support, hQall, hRealall⟩ := hPackage
  have hQt := hQall O δ hδ
  obtain ⟨Q0, Q1, Q2, Q3Raw, hQ0, hQ1, hQ2, hQ3, hc1, hc2, hc3, hQcycle⟩ := hQt
  let Q3 : (chains ↥O).X 3 →ₗ[ℚ] C0 := Q3Raw
  have hRt := hRealall δ hδ
  obtain ⟨r0, r1, r2, r3Raw, hr0, hr1, hr10, hr21, hr32,
    hr0support, hr1support, hr2support, hr3support,
    affine, hAffine, hA0, hAboundary, hAsupport,
    H0, H1, H2Raw, H3Raw, hH0, hH1, hH2, hH3, hHs0, hHs1, hHs2, hHs3⟩ := hRt
  let r3 : C0 →ₗ[ℚ] Cglob.X 3 := r3Raw
  let H2 : (Fin 3 → L) → Cglob.X 3 := H2Raw
  let H3 : (Fin 4 → L) → Cglob.X 4 := H3Raw
  let iS : S.toSSet.chainComplex RQ ⟶ chains ↥O := SSet.chainComplexMap S.ι RQ
  let bS : S.toSSet.chainComplex RQ ⟶ chains ↥O := SSet.chainComplexMap B RQ
  let E3map : (S.toSSet.chainComplex RQ).X 3 →ₗ[ℚ] Cglob.X 4 :=
    extend S.toSSet 3 (Cglob.X 4) (fun σ => H3 (word O S δ 3 σ))
  let E2map : (S.toSSet.chainComplex RQ).X 2 →ₗ[ℚ] Cglob.X 3 :=
    extend S.toSSet 2 (Cglob.X 3) (fun σ => H2 (word O S δ 2 σ))
  have hB3 : ∀ (σ : S.toSSet.obj (Opposite.op ⦋3⦌)) (w : Δ 3),
      ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌)
        (B.app (Opposite.op ⦋3⦌) σ)) w).val.down =
          ∑ i : Fin 4, w.weights i • WithLp.toLp 2 (fun j : Fin 3 =>
            δ * (Int.floor
              ((((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val)
                (StdSimplex.single i)).val.down j) / δ) : ℝ)) := by
    intro σ w
    simpa only [δ] using hB 3 σ w
  have hComparison : ((Cglob.d 4 3).hom).comp E3map =
      ((incl O).f 3).hom.comp (bS.f 3).hom - r3.comp (Q3.comp (iS.f 3).hom) -
        E2map.comp ((S.toSSet.chainComplex RQ).d 3 2).hom :=
    comparison_chain_identity O S B δ affine hAffine hB3 q3 r3 Q3 hQ3 H2 H3 hH3
  have hInclCycle : ((chains ↥O).d 3 2).hom ((iS.f 3).hom zS) = 0 := by
    have h := congrArg
      (fun f : (S.toSSet.chainComplex RQ).X 3 ⟶ (chains ↥O).X 2 => f.hom zS) (iS.comm 3 2)
    change ((chains ↥O).d 3 2).hom ((iS.f 3).hom zS) =
      (iS.f 2).hom (((S.toSSet.chainComplex RQ).d 3 2).hom zS) at h
    rw [hzS, map_zero] at h
    exact h
  have hQzero : Q3 ((iS.f 3).hom zS) = 0 := hQcycle ((iS.f 3).hom zS) hInclCycle
  have hGlobal : (Cglob.d 4 3).hom (E3map zS) =
      ((incl O).f 3).hom ((bS.f 3).hom zS) := by
    have h := LinearMap.congr_fun hComparison zS
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, hQzero, hzS,
      map_zero, sub_zero] using h
  have hSupportSpan : Submodule.span ℚ
      ((fun σ : S.toSSet.obj (Opposite.op ⦋3⦌) =>
        unit S.toSSet 3 σ (ULift.up (1 : ℚ))) ''
          (G : Set (S.toSSet.obj (Opposite.op ⦋3⦌)))) ≤
      (supported 4 O).comap E3map := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    have hCarrier : ∃ (c : E3) (r : ℝ),
        (∀ w : Δ 3,
          ‖((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val) w).val.down - c‖ ≤ r) ∧
        Metric.closedBall c (r + 3 * δ) ⊆ (fun x : E3 => (ULift.up x : X3)) ⁻¹' O := by
      simpa only [δ] using (hS 3 σ.val).mp σ.property
    have hdiamσ : Metric.diam (Set.range (fun w : Δ 3 =>
        ((TopCat.toSSetObjEquiv (TopCat.of ↥O) (Opposite.op ⦋3⦌) σ.val) w).val.down)) ≤ δ / 4 :=
      hDiam ⟨σ, hσ⟩
    have hBox : wordBox δ 3 (word O S δ 3 σ) ⊆ O :=
      controlled_wordBox_subset O S δ hδ σ hCarrier hdiamσ
    have hWordSupport : H3 (word O S δ 3 σ) ∈ supported 4 O :=
      (supported_mono 4 hBox) (hHs3 (word O S δ 3 σ))
    change E3map (unit S.toSSet 3 σ (ULift.up (1 : ℚ))) ∈ supported 4 O
    have hValue : E3map (unit S.toSSet 3 σ (ULift.up (1 : ℚ))) = H3 (word O S δ 3 σ) := by
      simpa only [E3map, ULift.down_up, one_smul] using
        extend_unit S.toSSet 3 (Cglob.X 4) (fun τ => H3 (word O S δ 3 τ)) σ (ULift.up (1 : ℚ))
    rw [hValue]
    exact hWordSupport
  have hSupport : E3map zS ∈ supported 4 O := hSupportSpan hzG
  obtain ⟨bCompare, hbCompare⟩ :=
    supported_boundary_lift O ((bS.f 3).hom zS) (E3map zS) hSupport hGlobal
  let bOriginal' : (chains ↥O).X 4 := bOriginal
  let bRound' : (chains ↥O).X 4 := bRound
  have hbOriginal' : ((chains ↥O).d 4 3).hom bOriginal' =
      z - ((iS.f 3).hom zS) := hbOriginal
  have hbRound' : ((chains ↥O).d 4 3).hom bRound' =
      ((iS.f 3).hom zS) - ((bS.f 3).hom zS) := hbRound
  refine ⟨bOriginal' + bRound' + bCompare, ?_⟩
  rw [map_add, map_add, hbOriginal', hbRound', hbCompare]
  simp only [iS, bS, neg_one_smul]
  abel

end KnotHolonomy.ProofExecution20261021.Task0304ActualOpenE3CycleFilling
