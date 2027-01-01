import P023SelectedCochains

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedCohomology
open SC20Actual P023SelectedCochains

/-- The degree-zero kernel in the original cochain module. -/
def chainH0 (A : ChainComplex (ModuleCat.{0} ℚ) ℕ) :=
  {a : A.X 0 ⟶ complexCoeff // A.d 1 0 ≫ a = 0}

/-- Degree-zero transport is the restriction of the same inverse-chain
pullback used in every positive degree. -/
def chainH0Iso {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ} (e : A ≅ B) :
    chainH0 A ≃ chainH0 B where
  toFun a := ⟨cochainIso e 0 a.val, by
    rw [← cochainIso_d, a.property]
    exact (cochainIso e 1).map_zero⟩
  invFun a := ⟨(cochainIso e 0).symm a.val, by
    rw [← cochainIso_symm_d, a.property]
    exact (cochainIso e 1).symm.map_zero⟩
  left_inv a := by
    apply Subtype.ext
    exact (cochainIso e 0).symm_apply_apply a.val
  right_inv a := by
    apply Subtype.ext
    exact (cochainIso e 0).apply_symm_apply a.val

@[simp] theorem chainH0Iso_value {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (a : chainH0 A) :
    (chainH0Iso e a).val = cochainIso e 0 a.val := rfl

@[simp] theorem chainH0Iso_symm_value {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (a : chainH0 B) :
    ((chainH0Iso e).symm a).val = (cochainIso e 0).symm a.val := rfl

theorem positive_exact_of_iso {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (k : ℕ)
    (hA : ∀ a : A.X (k+1) ⟶ complexCoeff, A.d (k+2) (k+1) ≫ a = 0 →
      ∃ b : A.X k ⟶ complexCoeff, A.d (k+1) k ≫ b = a) :
    ∀ a : B.X (k+1) ⟶ complexCoeff, B.d (k+2) (k+1) ≫ a = 0 →
      ∃ b : B.X k ⟶ complexCoeff, B.d (k+1) k ≫ b = a := by
  intro a ha
  have hc : A.d (k+2) (k+1) ≫ (cochainIso e (k+1)).symm a = 0 := by
    rw [← cochainIso_symm_d, ha]
    exact (cochainIso e (k+2)).symm.map_zero
  obtain ⟨b,hb⟩ := hA ((cochainIso e (k+1)).symm a) hc
  refine ⟨cochainIso e k b, ?_⟩
  rw [← cochainIso_d, hb]
  exact (cochainIso e (k+1)).apply_symm_apply a

theorem positive_exact_iff_of_iso {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) (k : ℕ) :
    (∀ a : A.X (k+1) ⟶ complexCoeff, A.d (k+2) (k+1) ≫ a = 0 →
      ∃ b : A.X k ⟶ complexCoeff, A.d (k+1) k ≫ b = a) ↔
    (∀ a : B.X (k+1) ⟶ complexCoeff, B.d (k+2) (k+1) ≫ a = 0 →
      ∃ b : B.X k ⟶ complexCoeff, B.d (k+1) k ≫ b = a) :=
  ⟨positive_exact_of_iso e k, positive_exact_of_iso e.symm k⟩

theorem closed_zero_of_iso {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B)
    (hA : ∀ a : A.X 0 ⟶ complexCoeff, A.d 1 0 ≫ a = 0 → a = 0) :
    ∀ a : B.X 0 ⟶ complexCoeff, B.d 1 0 ≫ a = 0 → a = 0 := by
  intro a ha
  have hc : A.d 1 0 ≫ (cochainIso e 0).symm a = 0 := by
    rw [← cochainIso_symm_d, ha]
    exact (cochainIso e 1).symm.map_zero
  apply (cochainIso e 0).symm.injective
  rw [hA _ hc]
  exact (cochainIso e 0).symm.map_zero.symm

theorem closed_zero_iff_of_iso {A B : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : A ≅ B) :
    (∀ a : A.X 0 ⟶ complexCoeff, A.d 1 0 ≫ a = 0 → a = 0) ↔
    (∀ a : B.X 0 ⟶ complexCoeff, B.d 1 0 ≫ a = 0 → a = 0) :=
  ⟨closed_zero_of_iso e, closed_zero_of_iso e.symm⟩

#print axioms chainH0Iso
#print axioms positive_exact_of_iso
#print axioms positive_exact_iff_of_iso
#print axioms closed_zero_of_iso
#print axioms closed_zero_iff_of_iso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023SelectedCohomology
