import GG02DeckIterateIntrinsic
import FullCapPhysicalEMetric
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {M : Type*}
def finiteDeckDistance (n : ℕ) (D : M → M) (ρ : M → M → ENNReal) (a b : M) : ENNReal :=
  ⨅ j : Fin n, ρ a (D^[j.val] b)
theorem finiteDeckDistance_attained (n : ℕ) (hn : 0<n) (D : M → M) (ρ : M → M → ENNReal) (a b : M) :
    ∃ j : Fin n, finiteDeckDistance n D ρ a b=ρ a (D^[j.val] b) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,hj⟩ := Finite.exists_min (fun j : Fin n => ρ a (D^[j.val] b))
  exact ⟨j,le_antisymm (iInf_le _ j) (le_iInf hj)⟩
theorem periodic_iterate_mod (D : M → M) (n : ℕ) (period : ∀ a,D^[n] a=a) (k : ℕ) (a : M) :
    D^[k%n] a=D^[k] a := by
  have mult (j : ℕ) (q : M) : D^[n*j] q=q := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, Function.iterate_add_apply, period, ih]
  conv_rhs => rw [← Nat.mod_add_div k n,Function.iterate_add_apply,mult]
theorem finiteDeckDistance_le_iterate (n : ℕ) (hn : 0<n) (D : M → M) (period : ∀ a,D^[n] a=a)
    (ρ : M → M → ENNReal) (a b : M) (k : ℕ) : finiteDeckDistance n D ρ a b ≤ ρ a (D^[k] b) := by
  have h := iInf_le (fun j : Fin n => ρ a (D^[j.val] b)) ⟨k%n,Nat.mod_lt k hn⟩
  simpa only [finiteDeckDistance,periodic_iterate_mod D n period k b] using h
theorem finiteDeckDistance_zero_iff (n : ℕ) (hn : 0<n) (D : M → M) (ρ : M → M → ENNReal)
    (zero : ∀ a b,ρ a b=0 ↔ a=b) (a b : M) :
    finiteDeckDistance n D ρ a b=0 ↔ ∃ j : Fin n,a=D^[j.val] b := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := finiteDeckDistance_attained n hn D ρ a b
    exact ⟨j,(zero _ _).mp (hj.symm.trans h)⟩
  · rintro ⟨j,hj⟩
    apply le_antisymm _ (zero_le)
    exact (iInf_le _ j).trans ((zero _ _).mpr hj).le

theorem finiteDeckDistance_symm (n : ℕ) (hn : 0<n) (D : M → M) (period : ∀ a,D^[n] a=a)
    (ρ : M → M → ENNReal) (sym : ∀ a b,ρ a b=ρ b a)
    (inv : ∀ k a b,ρ (D^[k] a) (D^[k] b)=ρ a b) (a b : M) :
    finiteDeckDistance n D ρ a b=finiteDeckDistance n D ρ b a := by
  have one (a b : M) : finiteDeckDistance n D ρ b a ≤ finiteDeckDistance n D ρ a b := by
    obtain ⟨j,hj⟩ := finiteDeckDistance_attained n hn D ρ a b
    rw [hj]
    have back : D^[j.val] (D^[n-j.val] a)=a := by
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le j.isLt.le,period]
    calc
      finiteDeckDistance n D ρ b a ≤ ρ b (D^[n-j.val] a) := finiteDeckDistance_le_iterate n hn D period ρ b a _
      _ = ρ (D^[j.val] b) (D^[j.val] (D^[n-j.val] a)) := (inv _ _ _).symm
      _ = ρ a (D^[j.val] b) := by rw [back,sym]
  exact le_antisymm (one b a) (one a b)
theorem finiteDeckDistance_triangle (n : ℕ) (hn : 0<n) (D : M → M) (period : ∀ a,D^[n] a=a)
    (ρ : M → M → ENNReal) (tri : ∀ a b c,ρ a c≤ρ a b+ρ b c)
    (inv : ∀ k a b,ρ (D^[k] a) (D^[k] b)=ρ a b) (a b c : M) :
    finiteDeckDistance n D ρ a c ≤ finiteDeckDistance n D ρ a b+finiteDeckDistance n D ρ b c := by
  obtain ⟨j,hj⟩ := finiteDeckDistance_attained n hn D ρ a b
  obtain ⟨k,hk⟩ := finiteDeckDistance_attained n hn D ρ b c
  rw [hj,hk]
  calc
    finiteDeckDistance n D ρ a c ≤ ρ a (D^[j.val+k.val] c) := finiteDeckDistance_le_iterate n hn D period ρ a c _
    _ ≤ ρ a (D^[j.val] b)+ρ (D^[j.val] b) (D^[j.val+k.val] c) := tri _ _ _
    _ = _ := by rw [Function.iterate_add_apply,inv]
#print axioms finiteDeckDistance_zero_iff
#print axioms finiteDeckDistance_symm
#print axioms finiteDeckDistance_triangle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
