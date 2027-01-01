import P013LocalContraction

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Cochain

open SC20Actual SC22

/-! Duals of the literal chain homotopy. No normalized-chain quotient is used. -/

def homotopyPrimitive {A : ChainComplex (ModuleCat.{0} ℚ) ℕ} {g : A ⟶ A}
    (H : Homotopy (𝟙 A) g) (k : ℕ) (a : A.X (k+1) ⟶ complexCoeff) :
    A.X k ⟶ complexCoeff := H.hom k (k+1) ≫ a

theorem homotopyPrimitive_d {A : ChainComplex (ModuleCat.{0} ℚ) ℕ} {g : A ⟶ A}
    (H : Homotopy (𝟙 A) g) (k : ℕ) (a : A.X (k+1) ⟶ complexCoeff)
    (ha : A.d (k+2) (k+1) ≫ a = 0) :
    A.d (k+1) k ≫ homotopyPrimitive H k a = a - g.f (k+1) ≫ a := by
  have h := congrArg (fun t => t ≫ a) (P013Local.identityHomotopy_degreeSucc H k)
  simpa only [homotopyPrimitive, Preadditive.add_comp, Preadditive.sub_comp,
    Category.assoc, ha, comp_zero, add_zero, Category.id_comp] using h

theorem contraction_positive_exact {A : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (H : Homotopy (𝟙 A) 0) (k : ℕ) (a : A.X (k+1) ⟶ complexCoeff)
    (ha : A.d (k+2) (k+1) ≫ a = 0) :
    ∃ b : A.X k ⟶ complexCoeff, A.d (k+1) k ≫ b = a := by
  refine ⟨homotopyPrimitive H k a, ?_⟩
  simpa only [HomologicalComplex.zero_f, zero_comp, sub_zero] using
    homotopyPrimitive_d H k a ha

theorem homotopy_closed_zero {A : ChainComplex (ModuleCat.{0} ℚ) ℕ} {g : A ⟶ A}
    (H : Homotopy (𝟙 A) g) (a : A.X 0 ⟶ complexCoeff)
    (ha : A.d 1 0 ≫ a = 0) : a = g.f 0 ≫ a := by
  have h := congrArg (fun t => t ≫ a) (P013Local.identityHomotopy_degreeZero H)
  have hz : (0 : A.X 0 ⟶ complexCoeff) = a - g.f 0 ≫ a := by
    simpa only [Category.assoc, ha, comp_zero, Preadditive.sub_comp, Category.id_comp] using h
  exact sub_eq_zero.mp hz.symm

theorem contraction_closed_zero {A : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (H : Homotopy (𝟙 A) 0) (a : A.X 0 ⟶ complexCoeff)
    (ha : A.d 1 0 ≫ a = 0) : a = 0 := by
  simpa only [HomologicalComplex.zero_f, zero_comp] using homotopy_closed_zero H a ha

/-! Values on the original rational generators and the alternating point complex. -/

def cochainValue (S : SSet.{0}) (k : ℕ) (a : Cochain S k) (s : S _⦋k⦌) : ℂ :=
  a.hom ((S.ιChainComplex (R := rationalCoeff) s).hom (ULift.up (1 : ℚ)))

theorem valueCoefficient_eta (a : rationalCoeff ⟶ complexCoeff) :
    valueCoefficient (a.hom (ULift.up (1 : ℚ))) = a := by
  ext q
  change q.down • a.hom (ULift.up (1 : ℚ)) = a.hom q
  rw [← map_smul]
  congr 1
  apply ULift.ext
  simp

theorem cochainOfValues_eta (S : SSet.{0}) (k : ℕ) (a : Cochain S k) :
    cochainOfValues S k (cochainValue S k a) = a := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [ι_cochainOfValues]
  exact valueCoefficient_eta (S.ιChainComplex s ≫ a)

@[simp] theorem cochainValue_ofValues (S : SSet.{0}) (k : ℕ)
    (a : S _⦋k⦌ → ℂ) (s : S _⦋k⦌) :
    cochainValue S k (cochainOfValues S k a) s = a s :=
  cochainOfValues_generator S k a s

@[simp] theorem cochainValue_zero (S : SSet.{0}) (k : ℕ) (s : S _⦋k⦌) :
    cochainValue S k 0 s = 0 := rfl

def alternatingSum (n : ℕ) : ℤ := ∑ i : Fin n, (-1 : ℤ)^i.val

theorem alternatingSum_adjacent (n : ℕ) :
    alternatingSum n + alternatingSum (n+1) = 1 := by
  unfold alternatingSum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ,
    mul_neg, mul_one, Finset.sum_neg_distrib]
  abel

def constantCochain (S : SSet.{0}) (k : ℕ) (z : ℂ) : Cochain S k :=
  cochainOfValues S k (fun _ => z)

theorem constantCochain_d (S : SSet.{0}) (k : ℕ) (z : ℂ) :
    cochainD S k (constantCochain S k z) =
      constantCochain S (k+1) (alternatingSum (k+2) • z) := by
  apply cochainOfValues_d
  intro s
  exact Finset.sum_smul

theorem cochainD_values (S : SSet.{0}) (k : ℕ) (a : Cochain S k) :
    cochainD S k a = cochainOfValues S (k+1)
      (fun s => ∑ i : Fin (k+2), (-1 : ℤ)^i.val • cochainValue S k a (S.δ i s)) := by
  calc
    cochainD S k a = cochainD S k (cochainOfValues S k (cochainValue S k a)) := by
      rw [cochainOfValues_eta]
    _ = _ := cochainOfValues_d S k _ _ (fun _ => rfl)

/-- Every positive constant-simplex correction remains in the unnormalized
complex. The adjacent alternating sums are complementary. -/
theorem closed_constant_value (S : SSet.{0}) (k : ℕ)
    (c : ∀ n : ℕ, S _⦋n⦌)
    (hc : ∀ (n : ℕ) (i : Fin (n+2)), S.δ i (c (n+1)) = c n)
    (a : Cochain S (k+1)) (ha : cochainD S (k+1) a = 0) :
    alternatingSum (k+2) • cochainValue S (k+1) a (c (k+1)) =
      cochainValue S (k+1) a (c (k+1)) := by
  have hz := congrArg (fun b => cochainValue S (k+2) b (c (k+2))) ha
  rw [cochainD_values, cochainValue_ofValues, cochainValue_zero] at hz
  simp only [hc] at hz
  rw [← Finset.sum_smul] at hz
  have hz' : alternatingSum (k+3) • cochainValue S (k+1) a (c (k+1)) = 0 := hz
  have h := congrArg (fun t : ℤ => t • cochainValue S (k+1) a (c (k+1)))
    (alternatingSum_adjacent (k+2))
  simpa only [add_smul, hz', add_zero, one_smul] using h

theorem constant_endpoint_pullback (S : SSet.{0}) (f : S ⟶ S)
    (c : ∀ n : ℕ, S _⦋n⦌)
    (hf : ∀ (n : ℕ) (s : S _⦋n⦌), f.app (op ⦋n⦌) s = c n)
    (k : ℕ) (a : Cochain S k) :
    (SSet.chainComplexMap f rationalCoeff).f k ≫ a =
      constantCochain S k (cochainValue S k a (c k)) := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  change S.ιChainComplex (f.app _ s) ≫ a =
    S.ιChainComplex s ≫ cochainOfValues S k (fun _ => cochainValue S k a (c k))
  rw [hf, ι_cochainOfValues]
  exact (valueCoefficient_eta (S.ιChainComplex (c k) ≫ a)).symm

/-- The same original prism plus a constant cochain corrects its endpoint.
For odd positive degree that endpoint value is zero; for even positive degree
the point differential is the identity. The unified formula covers both. -/
def absolutePrimitive (S : SSet.{0}) (f : S ⟶ S)
    (H : Homotopy (𝟙 (S.chainComplex rationalCoeff)) (SSet.chainComplexMap f rationalCoeff))
    (c : ∀ n : ℕ, S _⦋n⦌) (k : ℕ) (a : Cochain S (k+1)) : Cochain S k :=
  homotopyPrimitive H k a + constantCochain S k (cochainValue S (k+1) a (c (k+1)))

theorem absolutePrimitive_d (S : SSet.{0}) (f : S ⟶ S)
    (H : Homotopy (𝟙 (S.chainComplex rationalCoeff)) (SSet.chainComplexMap f rationalCoeff))
    (c : ∀ n : ℕ, S _⦋n⦌)
    (hc : ∀ (n : ℕ) (i : Fin (n+2)), S.δ i (c (n+1)) = c n)
    (hf : ∀ (n : ℕ) (s : S _⦋n⦌), f.app (op ⦋n⦌) s = c n)
    (k : ℕ) (a : Cochain S (k+1)) (ha : cochainD S (k+1) a = 0) :
    cochainD S k (absolutePrimitive S f H c k a) = a := by
  unfold absolutePrimitive
  change (S.chainComplex rationalCoeff).d (k+1) k ≫
    (homotopyPrimitive H k a + constantCochain S k (cochainValue S (k+1) a (c (k+1)))) = a
  rw [Preadditive.comp_add, homotopyPrimitive_d H k a ha,
    constant_endpoint_pullback S f c hf]
  change a - constantCochain S (k+1) (cochainValue S (k+1) a (c (k+1))) +
    cochainD S k (constantCochain S k (cochainValue S (k+1) a (c (k+1)))) = a
  rw [constantCochain_d, closed_constant_value S k c hc a ha, sub_add_cancel]

theorem absolute_positive_exact (S : SSet.{0}) (f : S ⟶ S)
    (H : Homotopy (𝟙 (S.chainComplex rationalCoeff)) (SSet.chainComplexMap f rationalCoeff))
    (c : ∀ n : ℕ, S _⦋n⦌)
    (hc : ∀ (n : ℕ) (i : Fin (n+2)), S.δ i (c (n+1)) = c n)
    (hf : ∀ (n : ℕ) (s : S _⦋n⦌), f.app (op ⦋n⦌) s = c n)
    (k : ℕ) (a : Cochain S (k+1)) (ha : cochainD S (k+1) a = 0) :
    ∃ b : Cochain S k, cochainD S k b = a :=
  ⟨absolutePrimitive S f H c k a, absolutePrimitive_d S f H c hc hf k a ha⟩

theorem absolute_closed_zero_constant (S : SSet.{0}) (f : S ⟶ S)
    (H : Homotopy (𝟙 (S.chainComplex rationalCoeff)) (SSet.chainComplexMap f rationalCoeff))
    (c : ∀ n : ℕ, S _⦋n⦌)
    (hf : ∀ (n : ℕ) (s : S _⦋n⦌), f.app (op ⦋n⦌) s = c n)
    (a : Cochain S 0) (ha : cochainD S 0 a = 0) :
    a = constantCochain S 0 (cochainValue S 0 a (c 0)) := by
  rw [← constant_endpoint_pullback S f c hf]
  exact homotopy_closed_zero H a ha

#print axioms contraction_positive_exact
#print axioms contraction_closed_zero
#print axioms absolute_positive_exact
#print axioms absolute_closed_zero_constant

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Cochain
