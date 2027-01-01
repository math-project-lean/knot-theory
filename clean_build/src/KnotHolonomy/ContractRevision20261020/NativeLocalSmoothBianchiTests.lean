import KnotHolonomy.ContractRevision20261020.NativeSmoothWeakTests

/-! Compact-test integration of the literal scalar Bianchi equation.
Only differentiability on the actual open source is used; all integrands
are integrable before the three genuine integration-by-parts identities
are combined. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

theorem nativeLocalSmooth_bianchi_test_identity {n : ℕ}
    (U : Set (Model n)) (hU : IsOpen U)
    (f : Fin n → Fin n → Model n → ℝ)
    (g : Fin n → Fin n → Fin n → Model n → ℝ)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (f i j) U)
    (heq : ∀ (z : Model n), z ∈ U → ∀ (i j k : Fin n),
      fderiv ℝ (f j k) z (EuclideanSpace.basisFun (Fin n) ℝ i)-
        fderiv ℝ (f i k) z (EuclideanSpace.basisFun (Fin n) ℝ j)+
        fderiv ℝ (f i j) z (EuclideanSpace.basisFun (Fin n) ℝ k) = g i j k z)
    (i j k : Fin n) (test : Model n → ℝ)
    (htest : ContDiff ℝ ∞ test) (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ U) :
    -(∫ z, f j k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))+
      (∫ z, f i k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ j))-
      (∫ z, f i j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ k)) =
        ∫ z, g i j k z*test z := by
  let D : Fin n → Fin n → Fin n → Model n → ℝ := fun t u v z =>
    fderiv ℝ (f u v) z (EuclideanSpace.basisFun (Fin n) ℝ t)
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have hI (t u v : Fin n) : Integrable (fun z => D t u v z*test z) := by
    have hdC : ContinuousOn (D t u v) U :=
      ((hf u v).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
    have hdL : LocallyL2 U (D t u v) := by
      intro C hC hCU
      exact nativeContinuousOn_compact_memLp C hC _ (hdC.mono hCU)
    exact nativeLocalL2_testPairing_integrable U (D t u v) hdL (tsupport test)
      hsupp hsub test htest.continuous.continuousOn hzero
  have hIBP (t u v : Fin n) :
      (∫ z, D t u v z*test z) =
        -(∫ z, f u v z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ t)) :=
    nativeLocalSmooth_partial_test_identity U hU (f u v) (hf u v)
      (EuclideanSpace.basisFun (Fin n) ℝ t) test htest hsupp hsub
  have hsum :
      (∫ z, D i j k z*test z-D j i k z*test z+D k i j z*test z) =
        (∫ z, D i j k z*test z)-(∫ z, D j i k z*test z)+(∫ z, D k i j z*test z) := by
    calc
      _ = (∫ z, D i j k z*test z-D j i k z*test z)+(∫ z, D k i j z*test z) :=
        integral_add ((hI i j k).sub (hI j i k)) (hI k i j)
      _ = _ := by rw [integral_sub (hI i j k) (hI j i k)]
  calc
    _ = (∫ z, D i j k z*test z)-(∫ z, D j i k z*test z)+(∫ z, D k i j z*test z) := by
      rw [hIBP i j k,hIBP j i k,hIBP k i j]
      ring
    _ = (∫ z, D i j k z*test z-D j i k z*test z+D k i j z*test z) := hsum.symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      by_cases hz : z ∈ tsupport test
      · have hzEq : D i j k z-D j i k z+D k i j z = g i j k z := heq z (hsub hz) i j k
        calc
          _ = (D i j k z-D j i k z+D k i j z)*test z := by ring
          _ = _ := by rw [hzEq]
      · simp only [hzero z hz,mul_zero,sub_zero,add_zero]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
