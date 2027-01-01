import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11CartanAlternation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11RectangleAndEvaluation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
open ContinuousAlternatingMap
#check AlternatingMap.map_eq_zero_of_eq
#check ContinuousAlternatingMap.compContinuousLinearMapCLM
def restrictBase (a : FibreForm X k) := a.compContinuousLinearMap (ContinuousLinearMap.inl ℝ X ℝ)
def pullBase (a : ContinuousAlternatingMap ℝ X ℂ (Fin k)) := a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ X ℝ)
theorem insertion_horizontal (a : FibreForm X (k+1)) : pullBase (restrictBase (insertT a)) = insertT a := by
  apply ContinuousAlternatingMap.ext; intro v
  let e : X × ℝ := (0,1)
  let w := fun (S : Finset (Fin k)) (j : Fin k) => if j ∈ S then ((v j).1,0) else v j
  have hz (u : Fin k → X × ℝ) (i : Fin k) : insertT a (Function.update u i e) = 0 := by
    rw [insertT_eval]
    apply a.toAlternatingMap.map_eq_zero_of_eq _ (i := 0) (j := i.succ)
    · simp [e]
    · exact (Fin.succ_ne_zero i).symm
  have hp (S : Finset (Fin k)) : insertT a (w S) = insertT a v := by
    induction S using Finset.induction_on with
    | empty => simp [w]
    | @insert i S hi ih =>
      let u := w S
      let b : X × ℝ := ((v i).1,0)
      have he : w (insert i S) = Function.update u i b := by
        funext j; by_cases hj : j = i
        · subst j; simp [w,b]
        · simp [w,u,hj,Function.update_of_ne]
      rw [he,← ih]
      change insertT a (Function.update u i b) = insertT a u
      have hvi : u i = b + (v i).2 • e := by ext <;> simp [u,w,hi,b,e]
      have hself : Function.update u i (u i) = u := Function.update_eq_self _ _
      conv_rhs => rw [← hself,hvi]
      change _ = (insertT a).toAlternatingMap (Function.update u i (b + (v i).2 • e))
      rw [(insertT a).toAlternatingMap.map_update_add,(insertT a).toAlternatingMap.map_update_smul]
      change _ = _ + (v i).2 • insertT a (Function.update u i e)
      rw [hz]
      simp
  have hr := hp Finset.univ
  simpa [w,pullBase,restrictBase,Function.comp_def] using hr
#print axioms insertion_horizontal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
