import LocalPair

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set
open scoped BigOperators ContDiff

namespace Knot036.Chart

def Conjugates (V : Set Plane) (T : ZeroMatrix) (A : FirstMatrix) (B : ZeroMatrix)
    (a : FirstMatrix) (b : ZeroMatrix) : Prop :=
  (∀ z ∈ V, ∀ j v, A j z (T z v) = T z (a j z v)) ∧
  (∀ z ∈ V, ∀ v, operate A B (fun x => T x v) z = T z (b z v))

private theorem transform_support (T : ZeroMatrix) (f : Plane → Fibre) :
    tsupport (fun z => T z (f z)) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro z hz
  by_contra hn
  exact hz (by
    change T z (f z) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero])

theorem Conjugates.apply {V : Set Plane} {T : ZeroMatrix} {A : FirstMatrix}
    {B : ZeroMatrix} {a : FirstMatrix} {b : ZeroMatrix}
    (h : Conjugates V T A B a b) (hv : IsOpen V) (ht : ContDiffOn ℝ ∞ T V)
    (f : Plane → Fibre) (hf : TestIn V f) :
    operate A B (fun z => T z (f z)) = fun z => T z (operate a b f z) := by
  funext z
  by_cases hz : z ∈ V
  · let e (j : Fin 4) : Plane := EuclideanSpace.single j (1 : ℝ)
    have hT : DifferentiableAt ℝ T z :=
      (ht.contDiffAt (hv.mem_nhds hz)).differentiableAt (by simp)
    have hF : DifferentiableAt ℝ f z := hf.1.differentiable (by simp) z
    have hProduct (j : Fin 4) :
        fderiv ℝ (fun y => T y (f y)) z (e j) =
          T z (fderiv ℝ f z (e j)) + fderiv ℝ T z (e j) (f z) := by
      rw [fderiv_clm_apply hT hF] <;> rfl
    have hConst (j : Fin 4) :
        fderiv ℝ (fun y => T y (f z)) z (e j) = fderiv ℝ T z (e j) (f z) := by
      rw [fderiv_clm_apply hT (differentiableAt_const (f z))]
      simp
    have hZero :
        B z (T z (f z)) + ∑ j, A j z (fderiv ℝ T z (e j) (f z)) =
          T z (b z (f z)) := by
      calc
        _ = operate A B (fun y => T y (f z)) z := by
          unfold operate
          refine congrArg (fun v : Fibre => B z (T z (f z)) + v) (Finset.sum_congr rfl ?_)
          intro j _
          exact congrArg (A j z) (hConst j).symm
        _ = _ := h.2 z hz (f z)
    change B z (T z (f z)) + (∑ j, A j z (fderiv ℝ (fun y => T y (f y)) z (e j))) =
      T z (b z (f z) + ∑ j, a j z (fderiv ℝ f z (e j)))
    calc
      _ = B z (T z (f z)) +
          ∑ j, (T z (a j z (fderiv ℝ f z (e j))) + A j z (fderiv ℝ T z (e j) (f z))) := by
        refine congrArg (fun v : Fibre => B z (T z (f z)) + v) (Finset.sum_congr rfl ?_)
        intro j _
        rw [hProduct j, map_add, h.1 z hz j]
      _ = (B z (T z (f z)) + ∑ j, A j z (fderiv ℝ T z (e j) (f z))) +
            T z (∑ j, a j z (fderiv ℝ f z (e j))) := by
        rw [Finset.sum_add_distrib, map_sum]
        abel
      _ = _ := by rw [hZero, map_add]
  · have hOutside : z ∉ tsupport f := fun hmem => hz (hf.2.2 hmem)
    have hLeft : operate A B (fun y => T y (f y)) z = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hmem => hOutside (transform_support T f (operate_support A B _ hmem)))
    have hRight : operate a b f z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hmem => hOutside (operate_support a b f hmem))
    change operate A B (fun y => T y (f y)) z = T z (operate a b f z)
    rw [hLeft, hRight, map_zero]

theorem Conjugates.twice {V : Set Plane} {T : ZeroMatrix} {A : FirstMatrix}
    {B : ZeroMatrix} {a : FirstMatrix} {b : ZeroMatrix}
    {C : FirstMatrix} {D : ZeroMatrix} {c : FirstMatrix} {e : ZeroMatrix}
    (h : Conjugates V T A B a b) (g : Conjugates V T C D c e)
    (hv : IsOpen V) (ht : ContDiffOn ℝ ∞ T V)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) V) (he : ContDiffOn ℝ ∞ e V)
    (f : Plane → Fibre) (hf : TestIn V f) :
    operate A B (operate C D (fun z => T z (f z))) =
      fun z => T z (operate a b (operate c e f) z) := by
  calc
    _ = operate A B (fun z => T z (operate c e f z)) :=
      congrArg (operate A B) (g.apply hv ht f hf)
    _ = _ := h.apply hv ht (operate c e f) (hf.forward c e hv hc he)

#print axioms Conjugates.apply
#print axioms Conjugates.twice

end Knot036.Chart
