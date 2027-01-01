import KnotHolonomy.ContractRevision20261020.NativeCompactTestConvergence

/-! The actual compact-test Bianchi equation is stable under convergence
of the same coefficient and source pairings. The derivative of a genuine
compact test vanishes outside that same test support. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem nativeCompactTestConvergence_bianchi_limit {n : ℕ}
    (U : Set (Model n))
    (fN : ℕ → Fin n → Fin n → Model n → ℝ)
    (f : Fin n → Fin n → Model n → ℝ)
    (gN : ℕ → Fin n → Fin n → Fin n → Model n → ℝ)
    (g : Fin n → Fin n → Fin n → Model n → ℝ)
    (hf : ∀ i j, nativeCompactTestConvergence U (fun N => fN N i j) (f i j))
    (hg : ∀ i j k, nativeCompactTestConvergence U (fun N => gN N i j k) (g i j k))
    (hN : ∀ (N : ℕ) (i j k : Fin n) (test : Model n → ℝ),
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ U →
      -(∫ z, fN N j k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))+
        (∫ z, fN N i k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ j))-
        (∫ z, fN N i j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ k)) =
          ∫ z, gN N i j k z*test z)
    (i j k : Fin n) (test : Model n → ℝ)
    (htest : ContDiff ℝ ∞ test) (hsupp : HasCompactSupport test)
    (hsub : tsupport test ⊆ U) :
    -(∫ z, f j k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))+
      (∫ z, f i k z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ j))-
      (∫ z, f i j z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ k)) =
        ∫ z, g i j k z*test z := by
  have hD (t u v : Fin n) : Tendsto
      (fun N => ∫ z, fN N u v z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ t))
      atTop (𝓝 (∫ z, f u v z*fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ t))) := by
    have htC : ContinuousOn (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ t))
        (tsupport test) :=
      ((htest.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    have ht0 : ∀ z, z ∉ tsupport test →
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ t) = 0 := by
      intro z hz
      rw [fderiv_of_notMem_tsupport ℝ hz]
      rfl
    exact (hf u v (tsupport test) hsupp hsub
      (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ t)) htC ht0).2.2
  have hleft := ((hD i j k).neg.add (hD j i k)).sub (hD k i j)
  have hright := (hg i j k (tsupport test) hsupp hsub test
    htest.continuous.continuousOn (fun _ hz => image_eq_zero_of_notMem_tsupport hz)).2.2
  exact tendsto_nhds_unique (hleft.congr (fun N => hN N i j k test htest hsupp hsub)) hright

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
