import HSPair

/-! A short-scale index identity. The middle map X may be a closed
differential applied to a smoothing approximation. The proof uses only
bounded maps and two cyclic summations. No exponential is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 410000
set_option maxRecDepth 6144
set_option linter.unusedSectionVars false
open Filter Topology
open scoped RealInnerProductSpace BigOperators InnerProductSpace
namespace Knot036.ShortIndex
open ContinuousLinearMap

variable {ι κ H K M : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]


def projSum {p : ℕ} (v : Fin p → H) (x : H) : H :=
  ∑ i, ⟪v i, x⟫_ℝ • v i

def modes {p : ℕ} (v : Fin p → H) (A : H →L[ℝ] H) : ℝ :=
  ∑ i, ⟪v i, A (A (v i))⟫_ℝ

theorem finite_pair {p : ℕ} (e : HilbertBasis ι ℝ H) (v : Fin p → H)
    (L R : H →L[ℝ] H) :
    HasSum (fun i => ⟪L (projSum v (R (e i))), e i⟫_ℝ)
      (∑ j, ⟪v j, R (L (v j))⟫_ℝ) := by
  have h (j : Fin p) :
      HasSum (fun i => ⟪v j, R (e i)⟫_ℝ * ⟪L (v j), e i⟫_ℝ)
        ⟪v j, R (L (v j))⟫_ℝ := by
    have u := e.hasSum_inner_mul_inner (adjoint R (v j)) (L (v j))
    simp only [adjoint_inner_left] at u
    exact u.congr_fun (fun i => by rw [real_inner_comm (e i) (L (v j))])
  simp only [projSum,map_sum,map_smul,sum_inner,real_inner_smul_left]
  exact hasSum_sum (fun j _ => h j)

theorem trace_balance (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    {p q : ℕ} (v : Fin p → H) (w : Fin q → K)
    (G : K →L[ℝ] H) (A : H →L[ℝ] H) (B : K →L[ℝ] K)
    (X C : H →L[ℝ] K) {a b r c : ℝ}
    (hA : HSBound e A a) (hB : HSBound f B b) (hX : HSBound e X r) (hC : HSBound e C c)
    (h₁ : ∀ z, G (X z) = A z - projSum v (A z))
    (h₂ : ∀ y, X (G y) = B (y - projSum w y) + C (G y))
    (h₃ : ∀ z, X (A z) = B (X z) + C (A z)) :
    tr e (A.comp A) - tr f (B.comp B) =
      modes v A - modes w B + tr f (C.comp (A.comp G)) + tr f (B.comp (C.comp G)) := by
  have hAG := hA.comp_right e f G
  have hCG := hC.comp_right f f G
  have hAX := pair hX hAG
  have hCA := (pair hAG hC).1
  have hBC := (pair hCG hB).1
  have hAA := (pair hA hA).1
  have hBB := (pair hB hB).1
  have hV := finite_pair e v A A
  have hW := finite_pair f w (B.comp B) (ContinuousLinearMap.id ℝ K)
  have he : tr e (A.comp A) =
      tr e ((A.comp G).comp X) + modes v A := by
    apply hAA.unique
    apply (hAX.1.add hV).congr_fun
    intro i
    simp only [diag,comp_apply,h₁,map_sub,inner_sub_left]
    ring
  have hk : tr f (X.comp (A.comp G)) =
      tr f (B.comp B) - modes w B + tr f (B.comp (C.comp G)) + tr f (C.comp (A.comp G)) := by
    apply (pair hAG hX).1.unique
    apply (((hBB.sub hW).add hBC).add hCA).congr_fun
    intro i
    simp only [diag,comp_apply,id_apply,h₃,h₂,map_add,map_sub,inner_add_left,inner_sub_left]
  rw [he,hAX.2.1,hk]
  ring

theorem trace_error (e : HilbertBasis ι ℝ H) (f : HilbertBasis κ ℝ K)
    {p q : ℕ} (v : Fin p → H) (w : Fin q → K)
    (G : K →L[ℝ] H) (A : H →L[ℝ] H) (B : K →L[ℝ] K)
    (X C : H →L[ℝ] K) {a b r c : ℝ}
    (hA : HSBound e A a) (hB : HSBound f B b) (hX : HSBound e X r) (hC : HSBound e C c)
    (h₁ : ∀ z, G (X z) = A z - projSum v (A z))
    (h₂ : ∀ y, X (G y) = B (y - projSum w y) + C (G y))
    (h₃ : ∀ z, X (A z) = B (X z) + C (A z)) :
    |(tr e (A.comp A) - tr f (B.comp B)) - (modes v A - modes w B)| ≤
      ‖G‖ * (c * (a+b)) := by
  have h := trace_balance e f v w G A B X C hA hB hX hC h₁ h₂ h₃
  have hCA := (pair (hA.comp_right e f G) hC).2.2
  have hBC := (pair (hC.comp_right f f G) hB).2.2
  rw [h,add_assoc,add_sub_cancel_left]
  exact (abs_add_le _ _).trans ((add_le_add hCA hBC).trans_eq (by ring))

#print axioms finite_pair
#print axioms trace_balance
#print axioms trace_error
end Knot036.ShortIndex
end
