import PlaneAdjoint

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

open Set
open scoped ContDiff BigOperators

namespace Knot036.Chart

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "V" => EuclideanSpace ℝ (Fin 12)
local notation "e" j:arg => EuclideanSpace.single j (1 : ℝ)
local notation "b" k:arg => EuclideanSpace.single k (1 : ℝ)

private theorem coordinate_sum {I W : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid W] [Module ℝ W]
    (D : EuclideanSpace ℝ I →ₗ[ℝ] W) (y : EuclideanSpace ℝ I) :
    (∑ j, y j • D (EuclideanSpace.single j (1 : ℝ))) = D y := by
  classical
  have hy : (∑ j, y j • EuclideanSpace.single j (1 : ℝ)) = y := by
    simpa only [PiLp.basisFun_repr, PiLp.basisFun_apply] using
      (PiLp.basisFun 2 ℝ I).sum_repr y
  calc
    _ = D (∑ j, y j • EuclideanSpace.single j (1 : ℝ)) := by simp only [map_sum, map_smul]
    _ = _ := congrArg D hy

private def assembleColumns (v : Fin 12 → V) : V →L[ℝ] V :=
  ∑ k, (EuclideanSpace.proj k).smulRight (v k)

private theorem assembleColumns_action (D : V →ₗ[ℝ] V) (v : V) :
    assembleColumns (fun k => D (b k)) v = D v := by
  calc
    _ = ∑ k, v k • D (b k) := by
      simp only [assembleColumns, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
    _ = _ := coordinate_sum D v

private theorem assembleColumns_smooth (U : Set E) (v : Fin 12 → E → V)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) U) :
    ContDiffOn ℝ ∞ (fun z => assembleColumns (fun k => v k z)) U := by
  apply ContDiffOn.sum
  intro k _
  exact (contDiffOn_const (c := (EuclideanSpace.proj k : V →L[ℝ] ℝ))).smulRight (hv k)

private def smoothFields (U : Set E) : Submodule ℝ (E → V) where
  carrier := {f | ContDiffOn ℝ ∞ f U}
  zero_mem' := contDiffOn_const
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

private def constantField (U : Set E) : V →ₗ[ℝ] ↥(smoothFields U) where
  toFun v := ⟨fun _ => v, contDiffOn_const⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def coordinateField (U : Set E) (j : Fin 4) : V →ₗ[ℝ] ↥(smoothFields U) where
  toFun v := ⟨fun y => y j • v, ((EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.contDiffOn).smul_const v⟩
  map_add' a c := by
    apply Subtype.ext
    funext y
    exact smul_add (y j) a c
  map_smul' c a := by
    apply Subtype.ext
    funext y
    change y j • (c • a) = c • (y j • a)
    simp only [smul_smul, mul_comm]

private def evalSmooth (U : Set E) (L : (E → V) → E → V)
    (hlin : ∀ f g, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      ∀ (c : ℝ) z, z ∈ U → L (fun y => f y + c • g y) z = L f z + c • L g z)
    (z : E) (hz : z ∈ U) : ↥(smoothFields U) →ₗ[ℝ] V where
  toFun f := L f.val z
  map_add' f g := by
    change L (fun y => f.val y + g.val y) z = L f.val z + L g.val z
    simpa only [one_smul] using hlin f.val g.val f.property g.property 1 z hz
  map_smul' c f := by
    have h := hlin (fun _ => (0 : V)) (fun _ => (0 : V)) contDiffOn_const contDiffOn_const 1 z hz
    have hSelf : L (fun _ => (0 : V)) z = L (fun _ => (0 : V)) z + L (fun _ => (0 : V)) z := by
      simpa only [one_smul, zero_add] using h
    have hZero : L (fun _ => (0 : V)) z = 0 :=
      add_left_cancel (hSelf.symm.trans (add_zero _).symm)
    change L (fun y => c • f.val y) z = c • L f.val z
    simpa only [zero_add, hZero] using hlin (fun _ => (0 : V)) f.val contDiffOn_const f.property c z hz

theorem represent_first (U : Set E) (hu : IsOpen U) (L : (E → V) → E → V)
    (hsm : ∀ f, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (L f) U)
    (hlin : ∀ f g, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      ∀ (c : ℝ) z, z ∈ U → L (fun y => f y + c • g y) z = L f z + c • L g z)
    (hloc : ∀ f g, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      ∀ z, z ∈ U → f z = g z → fderiv ℝ f z = fderiv ℝ g z → L f z = L g z) :
    ∃ (A : Fin 4 → E → V →L[ℝ] V) (B : E → V →L[ℝ] V),
      (∀ j, ContDiffOn ℝ ∞ (A j) U) ∧ ContDiffOn ℝ ∞ B U ∧
      ∀ f, ContDiffOn ℝ ∞ f U → ∀ z ∈ U, L f z = operate A B f z := by
  let B (z : E) := assembleColumns (fun k => L (fun _ => b k) z)
  let A (j : Fin 4) (z : E) := assembleColumns
    (fun k => L (fun y => y j • b k) z - z j • L (fun _ => b k) z)
  have hB : ContDiffOn ℝ ∞ B U :=
    assembleColumns_smooth U _ (fun k => hsm (fun _ => b k) contDiffOn_const)
  have hA (j : Fin 4) : ContDiffOn ℝ ∞ (A j) U := by
    apply assembleColumns_smooth
    intro k
    have hCoord : ContDiffOn ℝ ∞ (fun y : E => y j) U :=
      (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.contDiffOn
    exact (hsm (fun y => y j • b k) (hCoord.smul_const (b k))).sub
      (hCoord.smul (hsm (fun _ => b k) contDiffOn_const))
  refine ⟨A, B, hA, hB, ?_⟩
  intro f hf z hz
  let D := fderiv ℝ f z
  let M := evalSmooth U L hlin z hz
  let C : V →ₗ[ℝ] V := M.comp (constantField U)
  let J (j : Fin 4) : V →ₗ[ℝ] V := M.comp (coordinateField U j)
  have hBapply (v : V) : B z v = C v :=
    assembleColumns_action C v
  have hAapply (j : Fin 4) (v : V) : A j z v = J j v - z j • C v :=
    assembleColumns_action (J j - z j • C) v
  let aff : ↥(smoothFields U) := constantField U (f z - D z) +
    ∑ j : Fin 4, coordinateField U j (D (e j))
  have hAff : aff.val = fun y : E => f z - D z + D y := by
    funext y
    change (f z - D z) + ((∑ j : Fin 4, coordinateField U j (D (e j))) : E → V) y =
      (f z - D z) + D y
    apply congrArg (fun a : V => (f z - D z) + a)
    simp only [Submodule.coe_sum, Finset.sum_apply]
    exact coordinate_sum D.toLinearMap y
  have hVal : f z = aff.val z := by
    rw [hAff]
    exact (sub_add_cancel (f z) (D z)).symm
  have hDeriv : fderiv ℝ aff.val z = D := by
    rw [hAff, fderiv_const_add]
    exact D.fderiv
  have hJet := hloc f aff.val hf aff.property z hz hVal hDeriv.symm
  have hExpansion : L aff.val z = C (f z - D z) + ∑ j : Fin 4, J j (D (e j)) := by
    change M aff = _
    simp only [aff, map_add, map_sum, C, J, LinearMap.comp_apply]
  have hCancel : (∑ j : Fin 4, z j • C (D (e j))) = C (D z) :=
    coordinate_sum (C.comp D.toLinearMap) z
  change L f z = B z (f z) + ∑ j : Fin 4, A j z (D (e j))
  rw [hJet, hExpansion, hBapply]
  simp_rw [hAapply]
  rw [map_sub, Finset.sum_sub_distrib, hCancel]
  abel

#print axioms represent_first

end Knot036.Chart
end
