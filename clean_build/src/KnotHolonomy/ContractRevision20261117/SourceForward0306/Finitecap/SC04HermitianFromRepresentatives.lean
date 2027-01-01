import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04RightPrecomposition
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04

theorem hermitian_from_representatives {E H : Type*} (q : E → H) (hs : Function.Surjective q)
    (Q : H → H → ℂ) (h : ∀ a b, Q (q b) (q a) = star (Q (q a) (q b))) :
    ∀ a b, Q b a = star (Q a b) := by
  intro a b
  obtain ⟨aa,rfl⟩ := hs a
  obtain ⟨bb,rfl⟩ := hs b
  exact h aa bb

theorem hermitian_real_scale (s a b : ℂ) (hs : star s = s) (h : b = star a) :
    s*b = star (s*a) := by
  change s*b = (starRingEnd ℂ) (s*a)
  rw [map_mul, h]
  exact congrArg (fun z => z * star a) hs.symm

#print axioms hermitian_from_representatives
#print axioms hermitian_real_scale
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
