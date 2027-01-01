import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SignedQuotientExact
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {A B C D V : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup V] [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module ℚ D] [Module ℚ V]
variable (a : A →ₗ[ℚ] B) (b : A →ₗ[ℚ] C) (u : B →ₗ[ℚ] D) (v : C →ₗ[ℚ] D) (j : D →ₗ[ℚ] V)

/-- The kernel assertion for a degree of the native pushout sequence yields the
intersection of the corresponding images in the ambient degree. -/
theorem signedPushout_ambient_range_inf (hj : Injective j)
    (hab : u.comp a = v.comp b)
    (he : ∀ y z, u y + v z = 0 → ∃ p, a p = y ∧ -b p = z) :
    LinearMap.range (j.comp (u.comp a)) =
      LinearMap.range (j.comp u) ⊓ LinearMap.range (j.comp v) := by
  ext w
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨⟨a p,rfl⟩,⟨b p,?_⟩⟩
    exact congrArg j (LinearMap.congr_fun hab p).symm
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    have eq : u y = v z := hj (hy.trans hz.symm)
    obtain ⟨p,hp,_⟩ := he y (-z) (by rw [map_neg,eq,add_neg_cancel])
    exact ⟨p,show j (u (a p)) = w from (congrArg (fun q => j (u q)) hp).trans hy⟩

theorem signedPushout_ambient_range_sup (hs : ∀ x, ∃ y z, u y + v z = x) :
    LinearMap.range j = LinearMap.range (j.comp u) ⊔ LinearMap.range (j.comp v) := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,z,h⟩ := hs x
    exact Submodule.mem_sup.mpr ⟨j (u y),⟨y,rfl⟩,j (v z),⟨z,rfl⟩,
      (j.map_add _ _).symm.trans (congrArg j h)⟩
  · intro h
    obtain ⟨s,hs,t,ht,h⟩ := Submodule.mem_sup.mp h
    obtain ⟨y,rfl⟩ := hs
    obtain ⟨z,rfl⟩ := ht
    exact ⟨u y + v z,(j.map_add _ _).trans h⟩

#print axioms signedPushout_ambient_range_inf
#print axioms signedPushout_ambient_range_sup
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
