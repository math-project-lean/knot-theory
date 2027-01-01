import KnotHolonomy.ContractRevision20261029.ActualLocalWeakInnerProduct

/-! The rough inner-product Green rule with an actual smooth geometric
coefficient. The derivative of that coefficient and the spatial cutoff
are both retained, with absolute integrability supplied internally. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualWeightedWeakInnerProduct
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ActualLocalWeakInnerProduct ActualWeakFluxH1Tests

variable {n r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem actualLocalL2_inner_weight_integrable
    (U : Set (Model n)) (b : Module.Basis (Fin r) ℝ W) (f g : Model n → W)
    (hf : ∀ out, LocallyL2 U (fun z => b.repr (f z) out))
    (hg : ∀ out, LocallyL2 U (fun z => b.repr (g z) out))
    (weight : Model n → ℝ) (hw : Continuous weight) (hwc : HasCompactSupport weight)
    (hws : tsupport weight ⊆ U) :
    Integrable (fun z => weight z*inner ℝ (f z) (g z)) := by
  have hL (j : Fin r) : MemLp (fun z => weight z*b.repr (g z) j) 2 volume :=
    nativeLocallyL2_compact_mul_memLp U _ weight (hg j) (tsupport weight) hwc hws
      hw.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hs (j : Fin r) : support (fun z => weight z*b.repr (g z) j) ⊆ tsupport weight := by
    intro z hz
    apply subset_tsupport
    intro hh
    exact hz (by change weight z*b.repr (g z) j=0; rw [hh,zero_mul])
  have hI (i j : Fin r) : Integrable (fun z => inner ℝ (b i) (b j)*
      (b.repr (f z) i*(weight z*b.repr (g z) j))) :=
    (actualSupportedLocalL2_pairing_integrable (tsupport weight) (isClosed_tsupport weight).measurableSet
      (fun z => b.repr (f z) i) _ (hf i (tsupport weight) hwc hws) (hL j) (hs j)).const_mul _
  have he : (fun z => weight z*inner ℝ (f z) (g z)) = fun z =>
      ∑ i : Fin r, ∑ j : Fin r, inner ℝ (b i) (b j)*(b.repr (f z) i*(weight z*b.repr (g z) j)) := by
    funext z
    rw [actualBasis_inner_expansion b (f z) (g z)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))

theorem actualWeightedWeak_inner_product_rule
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
    (k : Model n → ℝ) (hk : ContDiff ℝ ∞ k)
    (chi : Model n → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi)
    (hsub : tsupport chi ⊆ U) :
    Integrable (fun z => chi z*(k z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))+
      fderiv ℝ k z (EuclideanSpace.basisFun (Fin n) ℝ i)*inner ℝ (f z) (g z))) ∧
      Integrable (fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*k z*inner ℝ (f z) (g z)) ∧
      (∫ z, chi z*(k z*(inner ℝ (df z) (g z)+inner ℝ (f z) (dg i z))+
        fderiv ℝ k z (EuclideanSpace.basisFun (Fin n) ℝ i)*inner ℝ (f z) (g z))) =
        -(∫ z, fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)*k z*inner ℝ (f z) (g z)) := by
  obtain ⟨hL,hR,he⟩ := actualLocalWeak_inner_product_rule U hU b f df g dg i hf hdf hg hdg hwf hwg
    (fun z => chi z*k z) (hchi.mul hk) hc.mul_right (tsupport_mul_subset_left.trans hsub)
  let Dchi := fun z => fderiv ℝ chi z (EuclideanSpace.basisFun (Fin n) ℝ i)
  let Dk := fun z => fderiv ℝ k z (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hDc : ContDiff ℝ ∞ Dchi := (hchi.fderiv_right (by simp)).clm_apply contDiff_const
  have hDk : ContDiff ℝ ∞ Dk := (hk.fderiv_right (by simp)).clm_apply contDiff_const
  have hDcc : HasCompactSupport Dchi := hc.fderiv_apply (𝕜 := ℝ) _
  have hDcs : tsupport Dchi ⊆ U := (tsupport_fderiv_apply_subset ℝ _).trans hsub
  have hJ := actualLocalL2_inner_weight_integrable U b f g hf hg (fun z => chi z*Dk z)
    (hchi.continuous.mul hDk.continuous) hc.mul_right (tsupport_mul_subset_left.trans hsub)
  have hK := actualLocalL2_inner_weight_integrable U b f g hf hg (fun z => Dchi z*k z)
    (hDc.continuous.mul hk.continuous) hDcc.mul_right (tsupport_mul_subset_left.trans hDcs)
  have hder (z : Model n) : fderiv ℝ (fun z => chi z*k z) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) = Dchi z*k z+chi z*Dk z := by
    rw [fderiv_fun_mul (hchi.differentiable (by simp) z) (hk.differentiable (by simp) z)]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Dchi,Dk]
    ring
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

#print axioms actualLocalL2_inner_weight_integrable
#print axioms actualWeightedWeak_inner_product_rule
end KnotHolonomy.ContractRevision20261029.ActualWeightedWeakInnerProduct
end
