import P040CupOne44Ordinals

/-! Explicit degree-seven cup-one primitive for two closed rational
four-cochains, on the original unnormalised singular complex. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CupOne44
open DG01 DG01.RationalCap P040DG11 SC24

variable (S : SSet.{0})

def cupOne44 (a b : qCochain S 4) : qCochain S 7 :=
  operatorOfValues S 7 coeff (fun s => ULift.up (
    -(qValue S 4 a (qSelect S (left 0) s) * qValue S 4 b (qSelect S (right 0) s)) +
      qValue S 4 a (qSelect S (left 1) s) * qValue S 4 b (qSelect S (right 1) s) -
      qValue S 4 a (qSelect S (left 2) s) * qValue S 4 b (qSelect S (right 2) s) +
      qValue S 4 a (qSelect S (left 3) s) * qValue S 4 b (qSelect S (right 3) s)))

theorem cupOne44_value (a b : qCochain S 4) (s : S _⦋7⦌) :
    qValue S 7 (cupOne44 S a b) s =
    -(qValue S 4 a (qSelect S (left 0) s) * qValue S 4 b (qSelect S (right 0) s)) +
      qValue S 4 a (qSelect S (left 1) s) * qValue S 4 b (qSelect S (right 1) s) -
      qValue S 4 a (qSelect S (left 2) s) * qValue S 4 b (qSelect S (right 2) s) +
      qValue S 4 a (qSelect S (left 3) s) * qValue S 4 b (qSelect S (right 3) s) := by
  unfold qValue cupOne44
  rw [operatorOfValues_generator]
  rfl

theorem qCocycle_relation5 (a : qCochain S 4)
    (closed : (S.chainComplex coeff).d 5 4 ≫ a = 0) (s : S _⦋5⦌) :
    qValue S 4 a (qSelect S (SimplexCategory.δ (0:Fin 6)) s) -
    qValue S 4 a (qSelect S (SimplexCategory.δ (1:Fin 6)) s) +
    qValue S 4 a (qSelect S (SimplexCategory.δ (2:Fin 6)) s) -
    qValue S 4 a (qSelect S (SimplexCategory.δ (3:Fin 6)) s) +
    qValue S 4 a (qSelect S (SimplexCategory.δ (4:Fin 6)) s) -
    qValue S 4 a (qSelect S (SimplexCategory.δ (5:Fin 6)) s) = 0 := by
  have h := qValue_boundary S 4 a s
  rw [closed] at h
  change (0:ℚ) = _ at h
  norm_num [Fin.sum_univ_succ] at h
  linarith

theorem cupOne44_boundary_value (a b : qCochain S 4)
    (ha : (S.chainComplex coeff).d 5 4 ≫ a = 0)
    (hb : (S.chainComplex coeff).d 5 4 ≫ b = 0) (s : S _⦋8⦌) :
    qValue S 8 ((S.chainComplex coeff).d 8 7 ≫ cupOne44 S a b) s =
      qValue S 4 a (qSelect S face48_01234 s) * qValue S 4 b (qSelect S face48_45678 s) -
      qValue S 4 b (qSelect S face48_01234 s) * qValue S 4 a (qSelect S face48_45678 s) := by
  have A0 := qCocycle_relation5 S a ha (qSelect S (closureA 0) s)
  have A1 := qCocycle_relation5 S a ha (qSelect S (closureA 1) s)
  have A2 := qCocycle_relation5 S a ha (qSelect S (closureA 2) s)
  have A3 := qCocycle_relation5 S a ha (qSelect S (closureA 3) s)
  have A4 := qCocycle_relation5 S a ha (qSelect S (closureA 4) s)
  have B0 := qCocycle_relation5 S b hb (qSelect S (closureB 0) s)
  have B1 := qCocycle_relation5 S b hb (qSelect S (closureB 1) s)
  have B2 := qCocycle_relation5 S b hb (qSelect S (closureB 2) s)
  have B3 := qCocycle_relation5 S b hb (qSelect S (closureB 3) s)
  simp only [qSelect_comp,closureAFace_eq,closureBFace_eq] at A0 A1 A2 A3 A4 B0 B1 B2 B3
  norm_num [closureAFace,closureBFace] at A0 A1 A2 A3 A4 B0 B1 B2 B3
  rw [qValue_boundary]
  simp only [cupOne44_value,qSelect_comp,boundaryLeft_eq,boundaryRight_eq]
  norm_num [Fin.sum_univ_succ,boundaryLeft,boundaryRight]
  linear_combination (norm := ring_nf!)
    (qValue S 4 b (qSelect S face48_01234 s)) * A0 -
    (qValue S 4 b (qSelect S face48_12345 s)) * A1 +
    (qValue S 4 b (qSelect S face48_23456 s)) * A2 -
    (qValue S 4 b (qSelect S face48_34567 s)) * A3 +
    (qValue S 4 b (qSelect S face48_45678 s)) * A4 -
    (qValue S 4 a (qSelect S face48_05678 s)) * B0 -
    (qValue S 4 a (qSelect S face48_01678 s)) * B1 -
    (qValue S 4 a (qSelect S face48_01278 s)) * B2 -
    (qValue S 4 a (qSelect S face48_01238 s)) * B3

/-- The original actual AW cup commutator is this explicit coboundary. -/
theorem rationalCup44_commutator (X : TopCat.{0})
    (a b : qCochain (TopCat.toSSet.obj X) 4)
    (ha : (awQChains X).d 5 4 ≫ a = 0) (hb : (awQChains X).d 5 4 ≫ b = 0) :
    (awQChains X).d 8 7 ≫ cupOne44 (TopCat.toSSet.obj X) a b =
      rationalCup X 4 4 a b - rationalCup X 4 4 b a := by
  apply rationalCochain_ext_values X 8
  intro s
  have hs := cupOne44_boundary_value (TopCat.toSSet.obj X) a b ha hb s
  have hsub : qValue _ 8 (rationalCup X 4 4 a b - rationalCup X 4 4 b a) s =
      qValue _ 8 (rationalCup X 4 4 a b) s - qValue _ 8 (rationalCup X 4 4 b a) s :=
    map_sub rationalCoefficientValue _ _
  rw [hsub,rationalCup_value X 4 4 a b,rationalCup_value X 4 4 b a,front_eq,back_eq]
  exact hs

#print axioms cupOne44_boundary_value
#print axioms rationalCup44_commutator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040CupOne44
