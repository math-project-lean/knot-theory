import HilbertBlockEstimates

noncomputable section

open scoped ENNReal BigOperators

set_option autoImplicit false

namespace Knot036.Excision

abbrev Triple (H : Type*) (K : Bool → Type*) :=
  WithLp 2 (H × WithLp 2 (K false × K true))

variable {ι H : Type*} {J K : Bool → Type*}
  [AddCommGroup ι] [Module ℝ ι]
  [∀ s, AddCommGroup (J s)] [∀ s, Module ℝ (J s)]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [∀ s, NormedAddCommGroup (K s)] [∀ s, NormedSpace ℝ (K s)]

def triple (a : ι →ₗ[ℝ] H) (b : ∀ s, J s →ₗ[ℝ] K s) :
    (ι × (∀ s, J s)) →ₗ[ℝ] Triple H K where
  toFun x := WithLp.toLp 2 (a x.1, WithLp.toLp 2 (b false (x.2 false), b true (x.2 true)))
  map_add' x y := by
    apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    · exact a.map_add x.1 y.1
    · apply (WithLp.ext_iff 2).mpr
      exact Prod.ext ((b false).map_add (x.2 false) (y.2 false))
        ((b true).map_add (x.2 true) (y.2 true))
  map_smul' c x := by
    apply (WithLp.ext_iff 2).mpr
    apply Prod.ext
    · exact a.map_smul c x.1
    · apply (WithLp.ext_iff 2).mpr
      exact Prod.ext ((b false).map_smul c (x.2 false)) ((b true).map_smul c (x.2 true))

@[simp]
theorem triple_apply (a : ι →ₗ[ℝ] H) (b : ∀ s, J s →ₗ[ℝ] K s)
    (x : ι × (∀ s, J s)) :
    triple a b x = WithLp.toLp 2 (a x.1, WithLp.toLp 2 (b false (x.2 false), b true (x.2 true))) :=
  rfl

theorem triple_dense (a : ι →ₗ[ℝ] H) (b : ∀ s, J s →ₗ[ℝ] K s)
    (ha : DenseRange a) (hb : ∀ s, DenseRange (b s)) : DenseRange (triple a b) := by
  let inner : J false × J true → WithLp 2 (K false × K true) :=
    fun x => WithLp.toLp 2 (b false x.1, b true x.2)
  let innerEquiv := (WithLp.homeomorphProd 2 (K false) (K true)).symm
  have hInner : DenseRange inner :=
    innerEquiv.surjective.denseRange.comp ((hb false).prodMap (hb true)) innerEquiv.continuous
  let outerEquiv := (WithLp.homeomorphProd 2 H (WithLp 2 (K false × K true))).symm
  let combine : ι × (J false × J true) → ι × (∀ s, J s) :=
    fun x => (x.1, fun s => Bool.rec (motive := J) x.2.1 x.2.2 s)
  have hCombined : DenseRange (triple a b ∘ combine) :=
    outerEquiv.surjective.denseRange.comp (ha.prodMap hInner) outerEquiv.continuous
  exact hCombined.of_comp

theorem triple_norm_sq (a : ι →ₗ[ℝ] H) (b : ∀ s, J s →ₗ[ℝ] K s)
    (x : ι × (∀ s, J s)) :
    ‖triple a b x‖ ^ 2 = ‖a x.1‖ ^ 2 + ∑ s, ‖b s (x.2 s)‖ ^ 2 := by
  let inner := WithLp.toLp 2 (b false (x.2 false), b true (x.2 true))
  calc
    ‖triple a b x‖ ^ 2 = ‖a x.1‖ ^ 2 + ‖inner‖ ^ 2 := by
      rw [triple_apply]
      exact WithLp.prod_norm_sq_eq_of_L2 _
    _ = ‖a x.1‖ ^ 2 + (‖b false (x.2 false)‖ ^ 2 + ‖b true (x.2 true)‖ ^ 2) :=
      congrArg (fun r : ℝ => ‖a x.1‖ ^ 2 + r) (WithLp.prod_norm_sq_eq_of_L2 inner)
    _ = _ := by
      rw [Fintype.sum_bool, add_comm (‖b false (x.2 false)‖ ^ 2) (‖b true (x.2 true)‖ ^ 2)]

#print axioms triple
#print axioms triple_apply
#print axioms triple_dense
#print axioms triple_norm_sq

end Knot036.Excision

end
