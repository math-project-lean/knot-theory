import CorePiece

/-!
The finite-dimensional growth floor for the tail. A monotone family with a
finite-dimensional upper endpoint has a least attained dimension on the
positive interval. At smaller positive exponents its subspaces agree with
the subspace attaining that dimension.
-/

noncomputable section

namespace Knot036.Tail

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000

section Stabilization

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem stabilize_monotoneOn (P : ℝ → Submodule ℝ V) {b : ℝ} (hb : 0 < b)
    (hmono : MonotoneOn P (Set.Ioc 0 b)) (hfin : FiniteDimensional ℝ ↥(P b)) :
    ∃ e ∈ Set.Ioc 0 b, ∀ t ∈ Set.Ioc 0 e, P t = P e := by
  classical
  let : FiniteDimensional ℝ ↥(P b) := hfin
  have hbb : b ∈ Set.Ioc (0 : ℝ) b := ⟨hb, le_rfl⟩
  have hex : ∃ d : ℕ, ∃ t ∈ Set.Ioc 0 b, Module.finrank ℝ ↥(P t) = d :=
    ⟨Module.finrank ℝ ↥(P b), b, hbb, rfl⟩
  obtain ⟨e, he, hdim⟩ := Nat.find_spec hex
  have hefin : FiniteDimensional ℝ ↥(P e) :=
    Submodule.finiteDimensional_of_le (hmono he hbb he.2)
  let : FiniteDimensional ℝ ↥(P e) := hefin
  refine ⟨e, he, fun t ht => ?_⟩
  have htb : t ∈ Set.Ioc (0 : ℝ) b := ⟨ht.1, ht.2.trans he.2⟩
  apply Submodule.eq_of_le_of_finrank_le (hmono htb he ht.2)
  rw [hdim]
  exact Nat.find_min' hex ⟨t, htb, rfl⟩

end Stabilization

section Growth

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The linear subspace of inputs admitting a uniform exponential bound. -/
def growth (A : ℕ → V →ₗ[ℝ] H) (t : ℝ) : Submodule ℝ V where
  carrier := {x | ∃ C : ℝ, ∀ n : ℕ, ‖A n x‖ ≤ C * Real.exp (t * (n : ℝ))}
  zero_mem' := by
    refine ⟨0, fun n => ?_⟩
    simp
  add_mem' := by
    rintro x y ⟨Cx, hx⟩ ⟨Cy, hy⟩
    refine ⟨Cx + Cy, fun n => ?_⟩
    rw [(A n).map_add, add_mul]
    exact (norm_add_le (A n x) (A n y)).trans (add_le_add (hx n) (hy n))
  smul_mem' := by
    rintro a x ⟨C, hx⟩
    refine ⟨‖a‖ * C, fun n => ?_⟩
    rw [(A n).map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg a)

theorem mem_growth {A : ℕ → V →ₗ[ℝ] H} {t : ℝ} {x : V} :
    x ∈ growth A t ↔ ∃ C : ℝ, ∀ n : ℕ, ‖A n x‖ ≤ C * Real.exp (t * (n : ℝ)) :=
  Iff.rfl

theorem growth_mono (A : ℕ → V →ₗ[ℝ] H) : Monotone (growth A) := by
  intro s t hst x hx
  obtain ⟨C, hC⟩ := mem_growth.mp hx
  have hC0 : 0 ≤ C := (norm_nonneg (A 0 x)).trans (by simpa using hC 0)
  refine mem_growth.mpr ⟨C, fun n => (hC n).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg n))) hC0

theorem exists_growth_floor (A : ℕ → V →ₗ[ℝ] H) (S : Submodule ℝ V) {b : ℝ}
    (hb : 0 < b) (hfin : FiniteDimensional ℝ ↥(S ⊓ growth A b)) :
    ∃ e ∈ Set.Ioc 0 b, ∀ x ∈ S, x ∈ growth A e →
      ∀ r : ℝ, 1 < r → ∃ C : ℝ, ∀ n : ℕ, ‖A n x‖ ≤ C * r ^ n := by
  have hmono : Monotone (fun t : ℝ => S ⊓ growth A t) :=
    fun _ _ hst => inf_le_inf_left S (growth_mono A hst)
  obtain ⟨e, he, hstable⟩ :=
    stabilize_monotoneOn (fun t => S ⊓ growth A t) hb (hmono.monotoneOn _) hfin
  refine ⟨e, he, fun x hxS hxe r hr => ?_⟩
  let t : ℝ := min e (Real.log r)
  have ht : t ∈ Set.Ioc (0 : ℝ) e :=
    ⟨lt_min he.1 (Real.log_pos hr), min_le_left _ _⟩
  have hx : x ∈ S ⊓ growth A t := by
    rw [hstable t ht]
    exact ⟨hxS, hxe⟩
  have hxt : x ∈ growth A t := (Submodule.mem_inf.mp hx).2
  have hxlog : x ∈ growth A (Real.log r) :=
    growth_mono A (show t ≤ Real.log r from min_le_right _ _) hxt
  obtain ⟨C, hC⟩ := mem_growth.mp hxlog
  refine ⟨C, fun n => ?_⟩
  have hpow : Real.exp (Real.log r * (n : ℝ)) = r ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hr)]
  simpa only [hpow] using hC n

end Growth

section FiniteCap

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

theorem finiteDimensional_comap (D : X →ₗ[ℝ] Y) (P : Submodule ℝ Y)
    (hker : FiniteDimensional ℝ ↥(LinearMap.ker D)) (hP : FiniteDimensional ℝ ↥P) :
    FiniteDimensional ℝ ↥(P.comap D) := by
  let : FiniteDimensional ℝ ↥(LinearMap.ker D) := hker
  let : FiniteDimensional ℝ ↥P := hP
  infer_instance

theorem finiteDimensional_of_injective_to_comap (D : X →ₗ[ℝ] Y) (P : Submodule ℝ Y)
    (hker : FiniteDimensional ℝ ↥(LinearMap.ker D)) (hP : FiniteDimensional ℝ ↥P)
    (i : Z →ₗ[ℝ] X) (hi : Function.Injective i) (hiP : ∀ z : Z, D (i z) ∈ P) :
    FiniteDimensional ℝ Z := by
  let : FiniteDimensional ℝ ↥(P.comap D) := finiteDimensional_comap D P hker hP
  let j : Z →ₗ[ℝ] ↥(P.comap D) := LinearMap.codRestrict (P.comap D) i hiP
  exact FiniteDimensional.of_injective j (fun _ _ h => hi (congrArg Subtype.val h))

end FiniteCap

#print axioms stabilize_monotoneOn
#print axioms growth
#print axioms mem_growth
#print axioms growth_mono
#print axioms exists_growth_floor
#print axioms finiteDimensional_comap
#print axioms finiteDimensional_of_injective_to_comap

end Knot036.Tail
end
