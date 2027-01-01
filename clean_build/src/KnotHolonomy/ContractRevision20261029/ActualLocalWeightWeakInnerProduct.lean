import KnotHolonomy.ContractRevision20261029.ActualWeightedWeakInnerProduct

/-! The SAME genuine weak inner-product rule with a geometric weight
smooth only on its original open chart. Compact tests remove every
arbitrary off-chart value. The weight derivative and cutoff flux are
both retained, with their absolute L1 proved internally. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualLocalWeightWeakInnerProduct
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualWeightedWeakInnerProduct ActualLocalWeakInnerProduct

variable {n r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem actualLocalWeightWeak_inner_product_rule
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
    (k : Model n → ℝ) (hk : ContDiffOn ℝ ∞ k U)
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) :
    Integrable (fun z => chi z*(k z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))+
      fderiv ℝ k z (EuclideanSpace.basisFun (Fin n) ℝ i)*inner ℝ (f z) (g z))) ∧
      Integrable (fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*k z*inner ℝ (f z) (g z)) ∧
      (∫ z, chi z*(k z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))+
        fderiv ℝ k z (EuclideanSpace.basisFun (Fin n) ℝ i)*inner ℝ (f z) (g z))) =
        -(∫ z, fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*k z*inner ℝ (f z) (g z)) := by
  obtain ⟨hL,hR,he⟩ := actualLocalWeak_inner_product_rule U hU b f df g dg i hf hdf hg hdg hwf hwg
    (fun z => chi z*k z) (nativeLocalCutoff_contDiff U hU k hk chi hchi hsub) hc.mul_right (tsupport_mul_subset_left.trans hsub)
  let Dchi := fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)
  let Dk := fun z => fderiv ℝ k z (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hDc : ContDiff ℝ ∞ Dchi := (hchi.fderiv_right (by simp)).clm_apply contDiff_const
  have hDk : ContDiffOn ℝ ∞ Dk U := by
    intro z hz
    exact (((hk.contDiffAt (hU.mem_nhds hz)).fderiv_right (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hDcc : HasCompactSupport Dchi := hc.fderiv_apply (𝕜 := ℝ) _
  have hDcs : tsupport Dchi ⊆ U := (tsupport_fderiv_apply_subset ℝ _).trans hsub
  have hJ := actualLocalL2_inner_weight_integrable U b f g hf hg (fun z => chi z*Dk z)
    (nativeLocalCutoff_contDiff U hU Dk hDk chi hchi hsub).continuous hc.mul_right (tsupport_mul_subset_left.trans hsub)
  have hK := actualLocalL2_inner_weight_integrable U b f g hf hg (fun z => Dchi z*k z)
    (nativeLocalCutoff_contDiff U hU k hk Dchi hDc hDcs).continuous hDcc.mul_right (tsupport_mul_subset_left.trans hDcs)
  have hder (z : Model n) : fderiv ℝ (fun z => chi z*k z) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) = Dchi z*k z+chi z*Dk z := by
    by_cases hz : z ∈ U
    · rw [nativeLocalCutoff_fderiv U hU k hk chi hchi z hz]
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Dchi,Dk]
      ring
    · have hzs : z ∉ tsupport chi := fun h => hz (hsub h)
      rw [nativeLocalCutoff_fderiv_zero k chi z hzs,image_eq_zero_of_notMem_tsupport hzs]
      simp only [Dchi,fderiv_of_notMem_tsupport ℝ hzs,ContinuousLinearMap.zero_apply,
        zero_mul,add_zero]
  have hleft : (fun z => chi z*(k z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))+
      Dk z*inner ℝ (f z) (g z))) = fun z =>
      (chi z*k z)*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))+
        (chi z*Dk z)*inner ℝ (f z) (g z) := by funext z; ring
  have hright : (fun z => fderiv ℝ (fun z => chi z*k z) z
      (EuclideanSpace.basisFun (Fin n) ℝ i)*inner ℝ (f z) (g z)) = fun z =>
      (Dchi z*k z)*inner ℝ (f z) (g z)+(chi z*Dk z)*inner ℝ (f z) (g z) := by
    funext z
    rw [hder]
    ring
  change Integrable (fun z => chi z*(k z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))+
      Dk z*inner ℝ (f z) (g z))) ∧ Integrable (fun z => Dchi z*k z*inner ℝ (f z) (g z)) ∧ _
  rw [hleft]
  refine ⟨hL.add hJ,hK,?_⟩
  rw [hright,integral_add hK hJ] at he
  rw [integral_add hL hJ]
  linarith only [he]

#print axioms actualLocalWeightWeak_inner_product_rule
end KnotHolonomy.ContractRevision20261029.ActualLocalWeightWeakInnerProduct
end
