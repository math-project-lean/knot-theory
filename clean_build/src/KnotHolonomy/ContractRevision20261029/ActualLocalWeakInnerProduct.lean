import KnotHolonomy.ContractRevision20261029.ActualLocalWeakProductRule

/-! Rough Green pairing in the ORIGINAL finite fiber basis. The basis is
not assumed orthonormal: its full constant Gram matrix is retained.
Only genuine weak coordinate partials and their local L2 are required. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualLocalWeakInnerProduct
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open ActualLocalWeakProductRule

variable {n r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem actualBasis_inner_expansion (b : Module.Basis (Fin r) ℝ W) (x y : W) :
    inner ℝ x y = ∑ i : Fin r, ∑ j : Fin r,
      b.repr x i*b.repr y j*inner ℝ (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr x,← b.sum_repr y]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualLocalWeak_inner_product_rule
    (U : Set (Model n)) (hU : IsOpen U) (b : Module.Basis (Fin r) ℝ W)
    (f df g : Model n → W) (dg : Fin n → Model n → W) (i : Fin n)
    (hf : ∀ out, LocallyL2 U (fun z => b.repr (f z) out))
    (hdf : ∀ out, LocallyL2 U (fun z => b.repr (df z) out))
    (hg : ∀ out, LocallyL2 U (fun z => b.repr (g z) out))
    (hdg : ∀ d out, LocallyL2 U (fun z => b.repr (dg d z) out))
    (hwf : ∀ out (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, b.repr (df z) out*test z) =
        -(∫ z, b.repr (f z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)))
    (hwg : ∀ d out (test : Model n → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
      tsupport test ⊆ U → (∫ z, b.repr (dg d z) out*test z) =
        -(∫ z, b.repr (g z) out*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ d)))
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) :
    Integrable (fun z => chi z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))) ∧
      Integrable (fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*inner ℝ (f z) (g z)) ∧
      (∫ z, chi z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))) =
        -(∫ z, fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*inner ℝ (f z) (g z)) := by
  have h (j k : Fin r) := actualLocalWeak_product_rule U hU
    (fun z => b.repr (f z) j) (fun z => b.repr (df z) j) (fun z => b.repr (g z) k)
    (fun d z => b.repr (dg d z) k) i (hf j) (hdf j) (hg k) (fun d => hdg d k)
    (hwf j) (fun d => hwg d k) chi hchi hc hsub
  let L := fun (j k : Fin r) (z : Model n) => inner ℝ (b j) (b k)*
    (chi z*(b.repr (df z) j*b.repr (g z) k+b.repr (f z) j*b.repr (dg i z) k))
  let R := fun (j k : Fin r) (z : Model n) => inner ℝ (b j) (b k)*
    (fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*(b.repr (f z) j*b.repr (g z) k))
  have hL (j k : Fin r) : Integrable (L j k) := (h j k).1.const_mul _
  have hR (j k : Fin r) : Integrable (R j k) := (h j k).2.1.const_mul _
  have hpair (j k : Fin r) : (∫ z, L j k z) = -(∫ z, R j k z) := by
    dsimp only [L,R]
    rw [integral_const_mul,integral_const_mul,(h j k).2.2,mul_neg]
  have hleft : (fun z => chi z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))) =
      fun z => ∑ j : Fin r, ∑ k : Fin r, L j k z := by
    funext z
    rw [actualBasis_inner_expansion b (df z) (g z),actualBasis_inner_expansion b (f z) (dg i z)]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,L]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hright : (fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*inner ℝ (f z) (g z)) =
      fun z => ∑ j : Fin r, ∑ k : Fin r, R j k z := by
    funext z
    rw [actualBasis_inner_expansion b (f z) (g z)]
    simp only [Finset.mul_sum,R]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hleft,hright]
  refine ⟨integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hL j k)),
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hR j k)),?_⟩
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hL j k)),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hR j k))]
  simp_rw [integral_finsetSum _ (fun k _ => hL _ k),
    integral_finsetSum _ (fun k _ => hR _ k),hpair,Finset.sum_neg_distrib]

#print axioms actualBasis_inner_expansion
#print axioms actualLocalWeak_inner_product_rule
end KnotHolonomy.ContractRevision20261029.ActualLocalWeakInnerProduct
end
