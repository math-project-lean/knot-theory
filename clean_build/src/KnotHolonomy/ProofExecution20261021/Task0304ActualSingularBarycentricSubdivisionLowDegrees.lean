import KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexBarycentricMaps
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.NatInt

/-!
Signed barycentric subdivision on the SAME actual singular chain objects.
Only degrees 0 through 3 are exported for the later degree-two comparison.
-/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicTopology Convexity
open scoped BigOperators Simplicial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBarycentricSubdivisionLowDegrees
open KnotHolonomy.ProofExecution20261021.Task0304ActualSimplexBarycentricMaps

private abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
private abbrev BarycentricFamily := ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Delta n, Delta n)
private abbrev Coeff : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev chainFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj Coeff.{u}
private abbrev chains (X : TopCat.{u}) := chainFunctor.obj X
private abbrev singSet (X : TopCat.{u}) := TopCat.toSSet.obj X
private abbrev Simplices (X : TopCat.{u}) (n : ℕ) := (singSet X) _⦋n⦌
private abbrev simplexEquiv (X : TopCat.{u}) (n : ℕ) :
    Simplices X n ≃ C(Delta n, X) := TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)

private def simplexFace (n : ℕ) (i : Fin (n + 2)) : C(Delta n, Delta (n + 1)) :=
  ⟨StdSimplex.map (R := ℝ) i.succAbove, StdSimplex.continuous_map ℝ i.succAbove⟩

private theorem decode_face (X : TopCat.{u}) {n : ℕ}
    (s : Simplices X (n + 1)) (i : Fin (n + 2)) :
    simplexEquiv X n ((singSet X).δ i s) =
      (simplexEquiv X (n + 1) s).comp (simplexFace n i) := by
  ext x
  rfl

private theorem decode_map {X Y : TopCat.{u}} (f : C(X, Y)) (n : ℕ)
    (s : Simplices X n) :
    simplexEquiv Y n ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s) =
      f.comp (simplexEquiv X n s) := by
  ext x
  rfl

private def subSimplex (β : BarycentricFamily) (X : TopCat.{u}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (s : Simplices X n) : Simplices X n :=
  (simplexEquiv X n).symm ((simplexEquiv X n s).comp (β n π))

private theorem subSimplex_encode (β : BarycentricFamily) (X : TopCat.{u}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : C(Delta n, X)) :
    subSimplex β X n π ((simplexEquiv X n).symm σ) =
      (simplexEquiv X n).symm (σ.comp (β n π)) := by
  simp only [subSimplex, Equiv.apply_symm_apply]

private theorem subSimplex_map (β : BarycentricFamily) {X Y : TopCat.{u}}
    (f : C(X, Y)) (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (s : Simplices X n) :
    subSimplex β Y n π ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s) =
      (TopCat.toSSet.map (TopCat.ofHom f)).app _ (subSimplex β X n π s) := by
  apply (simplexEquiv Y n).injective
  simp only [subSimplex, Equiv.apply_symm_apply, decode_map, ContinuousMap.comp_assoc]

private def lastDomainRotation (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  (finRotate (n + 2)).symm

private theorem lastDomainRotation_zero (n : ℕ) :
    lastDomainRotation n 0 = Fin.last (n + 1) := by
  apply (finRotate (n + 2)).symm_apply_eq.mpr
  exact (finRotate_last (n := n + 1)).symm

private theorem lastDomainRotation_succ (n : ℕ) (k : Fin (n + 1)) :
    lastDomainRotation n k.succ = k.castSucc := by
  apply (finRotate (n + 2)).symm_apply_eq.mpr
  exact (finRotate_of_lt (n := n + 1) k.is_lt).symm

private theorem lastDomainRotation_sign (n : ℕ) :
    (lastDomainRotation n).sign = (-1 : ℤˣ) ^ (n + 1) := by
  simp [lastDomainRotation, Equiv.Perm.sign_symm, sign_finRotate]

private theorem innerDomainSwap_sign {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 1)) :
    (σ * Equiv.swap a.castSucc a.succ).sign = -σ.sign := by
  rw [Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap a.castSucc_lt_succ.ne]
  simp

private theorem cofactor_sign_of_factor {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2)))
    (τ : Equiv.Perm (Fin (n + 1)))
    (hτ : ∀ k : Fin (n + 1),
      (σ (Fin.last (n + 1))).succAbove (τ k) = σ k.castSucc) :
    σ.sign * (-1 : ℤˣ) ^ (n + 1) =
      (-1 : ℤˣ) ^ (σ (Fin.last (n + 1))).val * τ.sign := by
  have hrec : Equiv.Perm.decomposeFin'Symm (σ (Fin.last (n + 1))) τ =
      σ * lastDomainRotation n := by
    apply Equiv.ext
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Equiv.Perm.decomposeFin'Symm_zero,
        Equiv.Perm.mul_apply, lastDomainRotation_zero]
    · simpa only [Equiv.Perm.decomposeFin'Symm_succ,
        Equiv.Perm.mul_apply, lastDomainRotation_succ] using hτ k
  have h := Equiv.Perm.sign_decomposeFin'Symm
    (σ (Fin.last (n + 1))) τ
  rw [hrec, Equiv.Perm.sign_mul, lastDomainRotation_sign] at h
  exact h

private def rightMultiplicationEquiv {G : Type*} [Group G] (r : G) : G ≃ G where
  toFun x := x * r
  invFun x := x * r⁻¹
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]

private def lastDomainDeletion (n : ℕ) :
    Equiv.Perm (Fin (n + 2)) ≃
      Fin (n + 2) × Equiv.Perm (Fin (n + 1)) :=
  (rightMultiplicationEquiv (lastDomainRotation n)).trans
    (Equiv.Perm.decomposeFin' (n := n))

private theorem lastDomainDeletion_reconstruct (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 2))) :
    Equiv.Perm.decomposeFin'Symm (lastDomainDeletion n σ).1
      (lastDomainDeletion n σ).2 = σ * lastDomainRotation n := by
  exact (Equiv.Perm.decomposeFin' (n := n)).symm_apply_apply
    (σ * lastDomainRotation n)

private theorem lastDomainDeletion_first (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 2))) :
    (lastDomainDeletion n σ).1 = σ (Fin.last (n + 1)) := by
  have h := congrArg (fun e : Equiv.Perm (Fin (n + 2)) => e 0)
    (lastDomainDeletion_reconstruct n σ)
  simpa only [Equiv.Perm.decomposeFin'Symm_zero,
    Equiv.Perm.mul_apply, lastDomainRotation_zero] using h

private theorem lastDomainDeletion_factor (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 2))) (k : Fin (n + 1)) :
    (σ (Fin.last (n + 1))).succAbove ((lastDomainDeletion n σ).2 k) =
      σ k.castSucc := by
  have h := congrArg (fun e : Equiv.Perm (Fin (n + 2)) => e k.succ)
    (lastDomainDeletion_reconstruct n σ)
  simpa only [Equiv.Perm.decomposeFin'Symm_succ,
    Equiv.Perm.mul_apply, lastDomainRotation_succ,
    lastDomainDeletion_first] using h

private theorem factor_permutation_unique {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 2)))
    (τ υ : Equiv.Perm (Fin (n + 1)))
    (hτ : ∀ k : Fin (n + 1),
      (σ (Fin.last (n + 1))).succAbove (τ k) = σ k.castSucc)
    (hυ : ∀ k : Fin (n + 1),
      (σ (Fin.last (n + 1))).succAbove (υ k) = σ k.castSucc) :
    τ = υ := by
  apply Equiv.ext
  intro k
  exact (Fin.succAbove_right_injective
    (p := σ (Fin.last (n + 1)))) ((hτ k).trans (hυ k).symm)

private def zsign {n : ℕ} (π : Equiv.Perm (Fin n)) : ℤ := (π.sign : ℤ)

private theorem zsign_inner_swap {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (a : Fin (n + 1)) :
    zsign (π * Equiv.swap a.castSucc a.succ) = -zsign π := by
  have h := congrArg (fun ε : ℤˣ => (ε : ℤ)) (innerDomainSwap_sign π a)
  simpa [zsign] using h

private theorem zsign_cofactor {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (τ : Equiv.Perm (Fin (n + 1)))
    (hτ : ∀ k : Fin (n + 1),
      (π (Fin.last (n + 1))).succAbove (τ k) = π k.castSucc) :
    zsign π * (-1 : ℤ) ^ (n + 1) =
      (-1 : ℤ) ^ (π (Fin.last (n + 1))).val * zsign τ := by
  have h := congrArg (fun ε : ℤˣ => (ε : ℤ)) (cofactor_sign_of_factor π τ hτ)
  simpa [zsign] using h

private theorem inner_sum_zero {M : Type*} [AddCommGroup M] (n : ℕ)
    (a : Fin (n + 1)) (F : Equiv.Perm (Fin (n + 2)) → M)
    (hF : ∀ π, F (π * Equiv.swap a.castSucc a.succ) = F π) :
    (∑ π : Equiv.Perm (Fin (n + 2)),
      zsign π • (((-1 : ℤ) ^ a.val) • F π)) = 0 := by
  classical
  refine Finset.sum_involution (s := Finset.univ)
    (fun π _ => π * Equiv.swap a.castSucc a.succ) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · intro π hπ
    simp only [hF, zsign_inner_swap, neg_smul, add_neg_cancel]
  · intro π hπ hnonzero heq
    have hswap : Equiv.swap a.castSucc a.succ = 1 := by
      apply mul_left_cancel (a := π)
      simpa only [mul_one] using heq
    have h := congrArg
      (fun e : Equiv.Perm (Fin (n + 2)) => e a.castSucc) hswap
    have hbad : a.succ = a.castSucc := by
      simpa only [Equiv.swap_apply_left, Equiv.Perm.one_apply] using h
    exact a.castSucc_lt_succ.ne hbad.symm
  · intro π hπ
    ext i
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]

private theorem signed_boundary_sum {M : Type*} [AddCommGroup M] (n : ℕ)
    (F : Equiv.Perm (Fin (n + 2)) → Fin (n + 2) → M)
    (G : Fin (n + 2) → Equiv.Perm (Fin (n + 1)) → M)
    (hInner : ∀ (π : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 1)),
      F (π * Equiv.swap a.castSucc a.succ) a.castSucc = F π a.castSucc)
    (hLast : ∀ π, F π (Fin.last (n + 1)) =
      G (lastDomainDeletion n π).1 (lastDomainDeletion n π).2) :
    (∑ π : Equiv.Perm (Fin (n + 2)), zsign π •
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • F π i) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        ∑ τ : Equiv.Perm (Fin (n + 1)), zsign τ • G i τ := by
  classical
  have hinner :
      (∑ a : Fin (n + 1), ∑ π : Equiv.Perm (Fin (n + 2)),
        zsign π • (((-1 : ℤ) ^ a.val) • F π a.castSucc)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    exact inner_sum_zero n a (fun π => F π a.castSucc) (fun π => hInner π a)
  have houter :
      (∑ π : Equiv.Perm (Fin (n + 2)),
        (zsign π * (-1 : ℤ) ^ (n + 1)) • F π (Fin.last (n + 1))) =
      ∑ p : Fin (n + 2) × Equiv.Perm (Fin (n + 1)),
        ((-1 : ℤ) ^ p.1.val) • (zsign p.2 • G p.1 p.2) := by
    apply Fintype.sum_equiv (lastDomainDeletion n)
    intro π
    rw [hLast π]
    simp only [smul_smul, lastDomainDeletion_first]
    rw [zsign_cofactor π (lastDomainDeletion n π).2 (lastDomainDeletion_factor n π)]
  have hsplit (π : Equiv.Perm (Fin (n + 2))) :
      (∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • F π i) =
        (∑ a : Fin (n + 1), ((-1 : ℤ) ^ a.val) • F π a.castSucc) +
          ((-1 : ℤ) ^ (n + 1)) • F π (Fin.last (n + 1)) := by
    simpa only [Fin.val_castSucc, Fin.val_last] using
      (Fin.sum_univ_castSucc (fun i : Fin (n + 2) => ((-1 : ℤ) ^ i.val) • F π i))
  calc
    _ = (∑ a : Fin (n + 1), ∑ π : Equiv.Perm (Fin (n + 2)),
          zsign π • (((-1 : ℤ) ^ a.val) • F π a.castSucc)) +
        ∑ π : Equiv.Perm (Fin (n + 2)),
          (zsign π * (-1 : ℤ) ^ (n + 1)) • F π (Fin.last (n + 1)) := by
      simp only [hsplit, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]
      congr 1
      exact Finset.sum_comm
    _ = 0 + ∑ π : Equiv.Perm (Fin (n + 2)),
          (zsign π * (-1 : ℤ) ^ (n + 1)) • F π (Fin.last (n + 1)) := by rw [hinner]
    _ = _ := by
      rw [zero_add, houter, Fintype.sum_prod_type]
      simp only [Finset.smul_sum]

private theorem action_inner_face (β : BarycentricFamily)
    (hInner : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 2)))
      (a : Fin (n + 1)) (x : Delta n),
      β (n + 1) (π * Equiv.swap a.castSucc a.succ)
          (StdSimplex.map a.castSucc.succAbove x) =
        β (n + 1) π (StdSimplex.map a.castSucc.succAbove x))
    (X : TopCat.{u}) (n : ℕ) (s : Simplices X (n + 1))
    (π : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 1)) :
    (singSet X).δ a.castSucc
        (subSimplex β X (n + 1) (π * Equiv.swap a.castSucc a.succ) s) =
      (singSet X).δ a.castSucc (subSimplex β X (n + 1) π s) := by
  apply (simplexEquiv X n).injective
  simp only [decode_face, subSimplex, Equiv.apply_symm_apply]
  ext x
  exact congrArg (simplexEquiv X (n + 1) s) (hInner n π a x)

private theorem action_last_face (β : BarycentricFamily)
    (hLast : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 2))),
      ∃ τ : Equiv.Perm (Fin (n + 1)),
        (∀ k : Fin (n + 1),
          (π (Fin.last (n + 1))).succAbove (τ k) = π k.castSucc) ∧
        (∀ x : Delta n, β (n + 1) π (StdSimplex.map Fin.castSucc x) =
          StdSimplex.map (π (Fin.last (n + 1))).succAbove (β n τ x)))
    (X : TopCat.{u}) (n : ℕ) (s : Simplices X (n + 1))
    (π : Equiv.Perm (Fin (n + 2))) :
    (singSet X).δ (Fin.last (n + 1)) (subSimplex β X (n + 1) π s) =
      subSimplex β X n (lastDomainDeletion n π).2
        ((singSet X).δ (lastDomainDeletion n π).1 s) := by
  obtain ⟨τ, hτ, hgeom⟩ := hLast n π
  have ht : τ = (lastDomainDeletion n π).2 :=
    factor_permutation_unique π τ _ hτ (lastDomainDeletion_factor n π)
  have hf : (Fin.last (n + 1)).succAbove =
      (Fin.castSucc : Fin (n + 1) → Fin (n + 2)) := by
    funext k
    exact Fin.succAbove_last_apply k
  apply (simplexEquiv X n).injective
  simp only [decode_face, subSimplex, Equiv.apply_symm_apply]
  ext x
  change (simplexEquiv X (n + 1) s)
      (β (n + 1) π (StdSimplex.map (Fin.last (n + 1)).succAbove x)) =
    (simplexEquiv X (n + 1) s)
      (StdSimplex.map (lastDomainDeletion n π).1.succAbove
        (β n (lastDomainDeletion n π).2 x))
  rw [hf, lastDomainDeletion_first, ← ht]
  exact congrArg (simplexEquiv X (n + 1) s) (hgeom x)

/-- Canonical coproduct extension, on the actual singular degree object. -/
private def subdivisionHom (β : BarycentricFamily) (X : TopCat.{u}) (n : ℕ) :
    (chains X).X n ⟶ (chains X).X n :=
  Sigma.desc (fun s : Simplices X n =>
    ∑ π : Equiv.Perm (Fin (n + 1)),
      zsign π • (singSet X).ιChainComplex (R := Coeff.{u}) (subSimplex β X n π s))

private theorem iota_subdivisionHom (β : BarycentricFamily) (X : TopCat.{u}) (n : ℕ)
    (s : Simplices X n) :
    (singSet X).ιChainComplex (R := Coeff.{u}) s ≫ subdivisionHom β X n =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        zsign π • (singSet X).ιChainComplex (R := Coeff.{u}) (subSimplex β X n π s) := by
  simp [subdivisionHom, SSet.ιChainComplex]

private theorem iota_boundary (X : TopCat.{u}) (n : ℕ) (s : Simplices X (n + 1)) :
    (singSet X).ιChainComplex (R := Coeff.{u}) s ≫ (chains X).d (n + 1) n =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        (singSet X).ιChainComplex (R := Coeff.{u}) ((singSet X).δ i s) := by
  exact SSet.ιChainComplex_d (X := singSet X) (R := Coeff.{u}) s

private theorem iota_natural {X Y : TopCat.{u}} (f : C(X, Y)) (n : ℕ)
    (s : Simplices X n) :
    (singSet X).ιChainComplex (R := Coeff.{u}) s ≫
        (chainFunctor.map (TopCat.ofHom f)).f n =
      (singSet Y).ιChainComplex (R := Coeff.{u})
        ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s) := by
  exact SSet.ι_chainComplexMap_f (X := singSet X) (Y := singSet Y)
    (f := TopCat.toSSet.map (TopCat.ofHom f)) (R := Coeff.{u}) s

private theorem subdivision_zero (β : BarycentricFamily)
    (hZero : ∀ (π : Equiv.Perm (Fin 1)) (x : Delta 0), β 0 π x = x)
    (X : TopCat.{u}) : subdivisionHom β X 0 = 𝟙 _ := by
  classical
  letI : Unique (Equiv.Perm (Fin 1)) :=
    { default := 1, uniq := fun π => Subsingleton.elim _ _ }
  apply SSet.chainComplex_hom_ext (X := singSet X) (R := Coeff.{u})
  intro s
  have hs (π : Equiv.Perm (Fin 1)) : subSimplex β X 0 π s = s := by
    apply (simplexEquiv X 0).injective
    simp only [subSimplex, Equiv.apply_symm_apply]
    ext x
    exact congrArg (simplexEquiv X 0 s) (hZero π x)
  have hsum :
      (∑ π : Equiv.Perm (Fin 1), zsign π •
        (singSet X).ιChainComplex (R := Coeff.{u}) (subSimplex β X 0 π s)) =
        (singSet X).ιChainComplex (R := Coeff.{u}) s := by
    simp [hs, zsign]
  exact (iota_subdivisionHom β X 0 s).trans
    (hsum.trans (Category.comp_id ((singSet X).ιChainComplex (R := Coeff.{u}) s)).symm)

private theorem subdivision_natural (β : BarycentricFamily) {X Y : TopCat.{u}}
    (f : C(X, Y)) (n : ℕ) :
    subdivisionHom β X n ≫ (chainFunctor.map (TopCat.ofHom f)).f n =
      (chainFunctor.map (TopCat.ofHom f)).f n ≫ subdivisionHom β Y n := by
  classical
  apply SSet.chainComplex_hom_ext (X := singSet X) (R := Coeff.{u})
  intro s
  calc
    _ = ((singSet X).ιChainComplex (R := Coeff.{u}) s ≫ subdivisionHom β X n) ≫
        (chainFunctor.map (TopCat.ofHom f)).f n := (Category.assoc _ _ _).symm
    _ = (∑ π : Equiv.Perm (Fin (n + 1)), zsign π •
          (singSet X).ιChainComplex (R := Coeff.{u}) (subSimplex β X n π s)) ≫
        (chainFunctor.map (TopCat.ofHom f)).f n := by rw [iota_subdivisionHom]
    _ = ∑ π : Equiv.Perm (Fin (n + 1)), zsign π •
          (singSet Y).ιChainComplex (R := Coeff.{u})
            ((TopCat.toSSet.map (TopCat.ofHom f)).app _ (subSimplex β X n π s)) := by
      simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, iota_natural]
    _ = ∑ π : Equiv.Perm (Fin (n + 1)), zsign π •
          (singSet Y).ιChainComplex (R := Coeff.{u})
            (subSimplex β Y n π ((TopCat.toSSet.map (TopCat.ofHom f)).app _ s)) := by
      simp only [subSimplex_map]
    _ = _ := by
      rw [← Category.assoc, iota_natural, iota_subdivisionHom]

private theorem subdivision_boundary (β : BarycentricFamily)
    (hInner : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 2)))
      (a : Fin (n + 1)) (x : Delta n),
      β (n + 1) (π * Equiv.swap a.castSucc a.succ)
          (StdSimplex.map a.castSucc.succAbove x) =
        β (n + 1) π (StdSimplex.map a.castSucc.succAbove x))
    (hLast : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 2))),
      ∃ τ : Equiv.Perm (Fin (n + 1)),
        (∀ k : Fin (n + 1),
          (π (Fin.last (n + 1))).succAbove (τ k) = π k.castSucc) ∧
        (∀ x : Delta n, β (n + 1) π (StdSimplex.map Fin.castSucc x) =
          StdSimplex.map (π (Fin.last (n + 1))).succAbove (β n τ x)))
    (X : TopCat.{u}) (n : ℕ) :
    subdivisionHom β X (n + 1) ≫ (chains X).d (n + 1) n =
      (chains X).d (n + 1) n ≫ subdivisionHom β X n := by
  classical
  apply SSet.chainComplex_hom_ext (X := singSet X) (R := Coeff.{u})
  intro s
  calc
    _ = ∑ π : Equiv.Perm (Fin (n + 2)), zsign π •
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
          (singSet X).ιChainComplex (R := Coeff.{u})
            ((singSet X).δ i (subSimplex β X (n + 1) π s)) := by
      rw [← Category.assoc, iota_subdivisionHom]
      simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, iota_boundary]
    _ = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        ∑ τ : Equiv.Perm (Fin (n + 1)), zsign τ •
          (singSet X).ιChainComplex (R := Coeff.{u})
            (subSimplex β X n τ ((singSet X).δ i s)) := by
      apply signed_boundary_sum n
      · intro π a
        rw [action_inner_face β hInner]
      · intro π
        rw [action_last_face β hLast]
    _ = _ := by
      rw [← Category.assoc, iota_boundary]
      simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, iota_subdivisionHom]

private def evalCoefficient (M : ModuleCat.{u} ℚ) : (Coeff.{u} ⟶ M) →+ M where
  toFun f := f.hom (ULift.up (1 : ℚ))
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evalCoefficient_apply (M : ModuleCat.{u} ℚ) (f : Coeff.{u} ⟶ M) :
    evalCoefficient M f = f.hom (ULift.up (1 : ℚ)) := rfl

private theorem evalCoefficient_comp {M N : ModuleCat.{u} ℚ}
    (f : Coeff.{u} ⟶ M) (g : M ⟶ N) :
    evalCoefficient N (f ≫ g) = g.hom (evalCoefficient M f) := rfl

private def basis (X : TopCat.{u}) (n : ℕ) (σ : C(Delta n, X)) : (chains X).X n :=
  evalCoefficient _ ((singSet X).ιChainComplex (R := Coeff.{u}) ((simplexEquiv X n).symm σ))

private theorem basis_subdivision (β : BarycentricFamily) (X : TopCat.{u}) (n : ℕ)
    (σ : C(Delta n, X)) :
    (subdivisionHom β X n).hom (basis X n σ) =
      ∑ π : Equiv.Perm (Fin (n + 1)), ((zsign π : ℤ) : ℚ) • basis X n (σ.comp (β n π)) := by
  classical
  have h := congrArg (evalCoefficient ((chains X).X n))
    (iota_subdivisionHom β X n ((simplexEquiv X n).symm σ))
  rw [map_sum] at h
  simp only [map_zsmul, evalCoefficient_comp, subSimplex_encode] at h
  simp only [evalCoefficient_apply] at h
  have hz : (subdivisionHom β X n).hom (basis X n σ) =
      ∑ π : Equiv.Perm (Fin (n + 1)), zsign π • basis X n (σ.comp (β n π)) := by
    change (subdivisionHom β X n).hom (basis X n σ) =
      ∑ π : Equiv.Perm (Fin (n + 1)), zsign π • basis X n (σ.comp (β n π)) at h
    exact h
  simpa only [Int.cast_smul_eq_zsmul] using hz

/-- Actual signed subdivision, with the low degrees needed by the H2 comparison. -/
theorem actual_singular_barycentric_subdivision_low_degrees :
    let Δ : ℕ → Type := fun n => Convexity.StdSimplex ℝ (Fin (n + 1))
    let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let C : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj R
    let ι : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
        C(Δ n, X) → (C.obj (TopCat.of X)).X n :=
      fun X _ n σ =>
        (((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := R)
          ((TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).symm σ)).hom (ULift.up (1 : ℚ)))
    ∃ β : ∀ n : ℕ, Equiv.Perm (Fin (n + 1)) → C(Δ n, Δ n),
      (∀ (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x : Δ n),
        (β n π x).weights =
          ∑ k : Fin (n + 1), x.weights k •
            (((Finset.Iic k).image π).sum (fun v =>
              Finsupp.single v ((((Finset.Iic k).image π).card : ℝ)⁻¹)))) ∧
      ∃ B : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
          (C.obj (TopCat.of X)).X n →ₗ[ℚ] (C.obj (TopCat.of X)).X n,
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n ≤ 3 →
          ∀ σ : C(Δ n, X), B X n (ι X n σ) =
            ∑ π : Equiv.Perm (Fin (n + 1)),
              ((((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℚ)) • ι X n (σ.comp (β n π))) ∧
        (∀ (X : Type u) [TopologicalSpace X], B X 0 = LinearMap.id) ∧
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n < 3 →
          (((C.obj (TopCat.of X)).d (n + 1) n).hom).comp (B X (n + 1)) =
            (B X n).comp (((C.obj (TopCat.of X)).d (n + 1) n).hom)) ∧
        (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
            (f : C(X, Y)) (n : ℕ), n ≤ 3 →
          (((C.map (TopCat.ofHom f)).f n).hom).comp (B X n) =
            (B Y n).comp (((C.map (TopCat.ofHom f)).f n).hom)) ∧
        (∀ (X : Type u) [TopologicalSpace X] (S : Set X) (n : ℕ), n ≤ 3 →
          let j : C(↥S, X) := ⟨Subtype.val, continuous_subtype_val⟩
          let jn := ((C.map (TopCat.ofHom j)).f n).hom
          ∀ z, z ∈ LinearMap.range jn → B X n z ∈ LinearMap.range jn) ∧
        (∀ (X : Type u) [TopologicalSpace X] (n : ℕ), n ≤ 3 →
          ∀ (π : Equiv.Perm (Fin (n + 1))) (σ : C(Δ n, X)),
            Set.range (σ.comp (β n π)) ⊆ Set.range σ) := by
  dsimp only
  obtain ⟨β, hAffine, hWeights, hVertices, hZero, hFaces, hInner, hLast⟩ :=
    actual_simplex_barycentric_maps
  let B : ∀ (X : Type u) [TopologicalSpace X] (n : ℕ),
      (chains (TopCat.of X)).X n →ₗ[ℚ] (chains (TopCat.of X)).X n :=
    fun X _ n => (subdivisionHom β (TopCat.of X) n).hom
  refine ⟨β, hWeights, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X tX n hn σ
    change (subdivisionHom β (TopCat.of X) n).hom (basis (TopCat.of X) n σ) =
      ∑ π : Equiv.Perm (Fin (n + 1)), ((zsign π : ℤ) : ℚ) •
        basis (TopCat.of X) n (σ.comp (β n π))
    exact basis_subdivision β (TopCat.of X) n σ
  · intro X tX
    exact congrArg (fun f : (chains (TopCat.of X)).X 0 ⟶ (chains (TopCat.of X)).X 0 => f.hom)
      (subdivision_zero β hZero (TopCat.of X))
  · intro X tX n hn
    exact congrArg (fun f : (chains (TopCat.of X)).X (n + 1) ⟶ (chains (TopCat.of X)).X n => f.hom)
      (subdivision_boundary β hInner hLast (TopCat.of X) n)
  · intro X Y tX tY f n hn
    exact congrArg (fun g : (chains (TopCat.of X)).X n ⟶ (chains (TopCat.of Y)).X n => g.hom)
      (subdivision_natural β (X := TopCat.of X) (Y := TopCat.of Y) f n)
  · intro X tX S n hn
    intro z hz
    obtain ⟨y, rfl⟩ := hz
    refine ⟨(subdivisionHom β (TopCat.of ↥S) n).hom y, ?_⟩
    have h := congrArg
      (fun f : (chains (TopCat.of ↥S)).X n ⟶ (chains (TopCat.of X)).X n => f.hom y)
      (subdivision_natural β (X := TopCat.of ↥S) (Y := TopCat.of X)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, X)) n)
    exact h
  · intro X tX n hn π σ y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨β n π x, rfl⟩

end KnotHolonomy.ProofExecution20261021.Task0304ActualSingularBarycentricSubdivisionLowDegrees
