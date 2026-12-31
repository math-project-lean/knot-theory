import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.Ring

/-! Actual singular filling in nonempty physical coordinate closed boxes.
All positive degrees are included; side lengths may be zero. The selected
straight-line homotopy induces id-minus-constant chain homotopy. This module
asserts actual cycle filling, not a full reduced Q-linear contraction operator.
The draft has not been elaborated or run before registration. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace M727Internal

private abbrev BoxE3 := EuclideanSpace ℝ (Fin 3)
private abbrev BoxX : Type u := ULift.{u} BoxE3

private def physicalBox (a b : BoxE3) : Set BoxX.{u} :=
  Set.ofPred (fun x => ∀ i : Fin 3, a i ≤ x.down i ∧ x.down i ≤ b i)

private def anchor (a b : BoxE3) (hab : ∀ i : Fin 3, a i ≤ b i) :
    ↥(physicalBox.{u} a b) :=
  ⟨ULift.up a, fun i => ⟨le_rfl, hab i⟩⟩

/-- Every coordinate of the actual segment remains between the SAME endpoints. -/
private theorem segment_mem_box (a b : BoxE3) (hab : ∀ i : Fin 3, a i ≤ b i)
    (t : unitInterval) (x : ↥(physicalBox.{u} a b)) :
    (ULift.up ((1 - (t : ℝ)) • x.val.down + (t : ℝ) • a) : BoxX.{u}) ∈
      physicalBox a b := by
  intro i
  have ht : 0 ≤ (t : ℝ) := t.property.1
  have ht' : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hxi := x.property i
  change a i ≤ (1 - (t : ℝ)) * x.val.down i + (t : ℝ) * a i ∧
    (1 - (t : ℝ)) * x.val.down i + (t : ℝ) * a i ≤ b i
  constructor
  · calc
      a i = (1 - (t : ℝ)) * a i + (t : ℝ) * a i := by ring
      _ ≤ (1 - (t : ℝ)) * x.val.down i + (t : ℝ) * a i :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.1 ht') (le_refl _)
  · calc
      (1 - (t : ℝ)) * x.val.down i + (t : ℝ) * a i ≤
          (1 - (t : ℝ)) * b i + (t : ℝ) * b i :=
        add_le_add (mul_le_mul_of_nonneg_left hxi.2 ht')
          (mul_le_mul_of_nonneg_left (hab i) ht)
      _ = b i := by ring

/-- Explicit straight-line contraction in the literal ULift/subtype topology. -/
private def boxContraction (a b : BoxE3) (hab : ∀ i : Fin 3, a i ≤ b i) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(physicalBox.{u} a b))
      (ContinuousMap.const ↥(physicalBox.{u} a b) (anchor a b hab)) where
  toFun tx :=
    ⟨ULift.up ((1 - (tx.1 : ℝ)) • tx.2.val.down + (tx.1 : ℝ) • a),
      segment_mem_box a b hab tx.1 tx.2⟩
  continuous_toFun := by
    have ht : Continuous
        (fun tx : unitInterval × ↥(physicalBox.{u} a b) => (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous
        (fun tx : unitInterval × ↥(physicalBox.{u} a b) => tx.2.val.down) :=
      continuous_uliftDown.comp (continuous_subtype_val.comp continuous_snd)
    apply Continuous.subtype_mk
    exact continuous_uliftUp.comp
      (((continuous_const.sub ht).smul hx).add (ht.smul continuous_const))
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp [anchor]

private theorem boxContraction_coordinate
    (a b : BoxE3) (hab : ∀ i : Fin 3, a i ≤ b i)
    (t : unitInterval) (x : ↥(physicalBox.{u} a b)) (i : Fin 3) :
    ((boxContraction a b hab) (t, x)).val.down i =
      (1 - (t : ℝ)) * x.val.down i + (t : ℝ) * a i := by
  rfl

/-- Actual point singular homology vanishes in positive degree; the constant
map is factored through that point, rather than set equal to zero on chains. -/
private theorem positiveHomology_isZero_of_actual_contraction
    (R : ModuleCat.{u} ℚ) (X : TopCat.{u}) (x : X)
    (H : ContinuousMap.Homotopy (ContinuousMap.id X)
      (ContinuousMap.const X x))
    (n : ℕ) (hn : n ≠ 0) :
    IsZero
      (((((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R).obj X)).homology n) := by
  classical
  let F : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
    (singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R
  change IsZero (F.obj X)
  letI : TopologicalSpace (PUnit.{u + 1}) := ⊥
  let point : TopCat.{u} := TopCat.of (PUnit.{u + 1})
  let p : X ⟶ point :=
    TopCat.ofHom (ContinuousMap.const X (PUnit.unit : PUnit.{u + 1}))
  let s : point ⟶ X :=
    TopCat.ofHom (ContinuousMap.const (PUnit.{u + 1}) x)
  let c : X ⟶ X := TopCat.ofHom (ContinuousMap.const X x)
  have hps : p ≫ s = c := by rfl
  have hpoint : IsZero (F.obj point) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} ℚ) n R point hn
  have Hcat : TopCat.Homotopy (𝟙 X) c := H
  have hmaps := Hcat.congr_homologyMap_singularChainComplexFunctor R n
  change F.map (𝟙 X) = F.map c at hmaps
  apply (IsZero.iff_id_eq_zero (F.obj X)).2
  calc
    𝟙 (F.obj X) = F.map (𝟙 X) := (F.map_id X).symm
    _ = F.map c := hmaps
    _ = F.map (p ≫ s) := congrArg (fun k : X ⟶ X => F.map k) hps.symm
    _ = F.map p ≫ F.map s := F.map_comp p s
    _ = 0 := by
      rw [hpoint.eq_zero_of_src (F.map s), comp_zero]

/-- ModuleCat exactness returns a literal chain in the SAME complex. -/
private theorem actual_cycle_filler_of_isZero_homology
    (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)
    (n : ℕ) (hn : n ≠ 0) (hzero : IsZero (C.homology n))
    (z : C.X n) (hz : (C.d n (n - 1)).hom z = 0) :
    ∃ w : C.X (n + 1), (C.d (n + 1) n).hom w = z := by
  have hExact : C.ExactAt n :=
    (C.exactAt_iff_isZero_homology n).mpr hzero
  have hnext : (ComplexShape.down ℕ).next n = n - 1 := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ k =>
        simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
          (ChainComplex.next_nat_succ k)
  have hsc : (C.sc' (n + 1) n (n - 1)).Exact :=
    (C.exactAt_iff' (n + 1) n (n - 1)
      (ChainComplex.prev ℕ n) hnext).mp hExact
  exact
    (CategoryTheory.ShortComplex.moduleCat_exact_iff
      (C.sc' (n + 1) n (n - 1))).mp hsc z hz

end M727Internal

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBoxContraction
open M727Internal

/-- Actual positive-degree rational singular filling inside any nonempty
physical coordinate closed box, with the actual straight-line homotopy. -/
theorem actual_singular_box_positive_cycle_filling :
  let E := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  ∀ (a b : E) (hab : ∀ i : Fin 3, a i ≤ b i),
  let B : Set X := Set.ofPred (fun x => ∀ i : Fin 3, a i ≤ x.down i ∧ x.down i ≤ b i)
  let Y : TopCat.{u} := TopCat.of ↥B
  let v : ↥B := ⟨ULift.up a, fun i => ⟨le_rfl, hab i⟩⟩
  ∃ H : ContinuousMap.Homotopy (ContinuousMap.id ↥B) (ContinuousMap.const ↥B v),
    (∀ (t : unitInterval) (x : ↥B) (i : Fin 3),
      (H (t, x)).val.down i = (1 - (t : ℝ)) * x.val.down i + (t : ℝ) * a i) ∧
    ∃ P : _root_.Homotopy (C.map (𝟙 Y))
        (C.map (TopCat.ofHom (ContinuousMap.const ↥B v))),
      ∀ (n : ℕ), n ≠ 0 →
        IsZero ((C.obj Y).homology n) ∧
        ∀ (z : (C.obj Y).X n), ((C.obj Y).d n (n - 1)).hom z = 0 →
          ∃ w : (C.obj Y).X (n + 1), ((C.obj Y).d (n + 1) n).hom w = z := by
  let E := EuclideanSpace ℝ (Fin 3)
  let X : Type u := ULift.{u} E
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
    (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
  dsimp only
  intro a b hab
  let B : Set X := Set.ofPred
    (fun x => ∀ i : Fin 3, a i ≤ x.down i ∧ x.down i ≤ b i)
  let Y : TopCat.{u} := TopCat.of ↥B
  let v : ↥B := ⟨ULift.up a, fun i => ⟨le_rfl, hab i⟩⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥B)
      (ContinuousMap.const ↥B v) := boxContraction a b hab
  refine ⟨H, ?_, ?_⟩
  · intro t x i
    exact boxContraction_coordinate a b hab t x i
  · let Hcat : TopCat.Homotopy (𝟙 Y)
        (TopCat.ofHom (ContinuousMap.const ↥B v)) := H
    refine ⟨Hcat.singularChainComplexFunctorObjMap R, ?_⟩
    intro n hn
    have hzero : IsZero ((C.obj Y).homology n) :=
      positiveHomology_isZero_of_actual_contraction R Y v H n hn
    refine ⟨hzero, ?_⟩
    intro z hz
    exact actual_cycle_filler_of_isZero_homology (C.obj Y) n hn hzero z hz

end KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBoxContraction
