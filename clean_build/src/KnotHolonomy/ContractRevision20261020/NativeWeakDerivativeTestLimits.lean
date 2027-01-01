import KnotHolonomy.ContractRevision20261020.NativeTensorTestConvergence

/-! The original weak covariant derivative passes under convergence of
the literal compact test pairings. L² membership of the SAME two limit
tensors is explicit, while strong L² convergence of nonlinear highest
derivatives is unnecessary. The actual connection and LC coefficients
are retained in every test and every limit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

theorem nativeWeakCovariantDerivative_of_test_limits {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (sequence : ℕ → Tensor (n := n) (V := V) p)
    (dsequence : ℕ → Tensor (n := n) (V := V) (p+1))
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p+1))
    (hsequence : ∀ N, WeakCovariantDerivative (n := n) F (V := V) g A basis
      (p := p) (sequence N) (dsequence N))
    (ha : ∀ (q : M) (index : Fin p → Fin n) (out : Fin r),
      LocallyL2 (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F basis a q index out))
    (hda : ∀ (q : M) (index : Fin (p+1) → Fin n) (out : Fin r),
      LocallyL2 (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F basis da q index out))
    (hconv : nativeTensorTestTendsto F basis sequence a)
    (hdconv : nativeTensorTestTendsto F basis dsequence da) :
    WeakCovariantDerivative (n := n) F (V := V) g A basis (p := p) a da := by
  classical
  refine ⟨ha,hda,?_⟩
  intro q i index out test htest hsupp hsub
  let fullIndex : Fin (p+1) → Fin n := Fin.cases i index
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have h0 : Tendsto
      (fun N => ∫ z, tensorCoefficient F basis (dsequence N) q fullIndex out z*test z)
      atTop (𝓝 (∫ z, tensorCoefficient F basis da q fullIndex out z*test z)) :=
    hdconv q fullIndex out (tsupport test) hsupp hsub test htest.continuous.continuousOn hzero
  have h1 (input : Fin r) : Tendsto
      (fun N => ∫ z, tensorCoefficient F basis (sequence N) q index input z*
        (connectionCoefficient F A basis q i out input z*test z)) atTop
      (𝓝 (∫ z, tensorCoefficient F basis a q index input z*
        (connectionCoefficient F A basis q i out input z*test z))) := by
    apply hconv q index input (tsupport test) hsupp hsub
      (fun z => connectionCoefficient F A basis q i out input z*test z)
    · exact ((nativeConnectionCoefficient_continuousOn F A basis hA q i out input).mono hsub).mul
        htest.continuous.continuousOn
    · intro z hz
      rw [hzero z hz,mul_zero]
  have h2 (slot : Fin p) (j : Fin n) : Tendsto
      (fun N => ∫ z, tensorCoefficient F basis (sequence N) q (Function.update index slot j) out z*
        (christoffel g q z j i (index slot)*test z)) atTop
      (𝓝 (∫ z, tensorCoefficient F basis a q (Function.update index slot j) out z*
        (christoffel g q z j i (index slot)*test z))) := by
    apply hconv q (Function.update index slot j) out (tsupport test) hsupp hsub
      (fun z => christoffel g q z j i (index slot)*test z)
    · exact ((nativeChristoffel_continuousOn g q j i (index slot)).mono
        (hsub.trans inter_subset_left)).mul htest.continuous.continuousOn
    · intro z hz
      rw [hzero z hz,mul_zero]
  have hleft : Tendsto
      (fun N => ∫ z, weakPartialCoefficient F g A basis (sequence N) (dsequence N)
        q i index out z*test z) atTop
      (𝓝 (∫ z, weakPartialCoefficient F g A basis a da q i index out z*test z)) := by
    have hsum := (h0.sub (tendsto_finsetSum Finset.univ (fun input _ => h1 input))).add
      (tendsto_finsetSum Finset.univ (fun slot _ =>
        tendsto_finsetSum Finset.univ (fun j _ => h2 slot j)))
    change Tendsto _ atTop (𝓝 (nativeWeakPartialTestPairing F basis g A a da q i index out test))
    rw [nativeWeakPartial_testIntegral_eq F basis g A hA a da q i index out
      fullIndex rfl (ha q) (hda q fullIndex out) test htest.continuous hsupp hsub]
    exact hsum.congr' (Eventually.of_forall (fun N =>
      (nativeWeakPartial_testIntegral_eq F basis g A hA (sequence N) (dsequence N)
        q i index out fullIndex rfl ((hsequence N).1 q) ((hsequence N).2.1 q fullIndex out)
        test htest.continuous hsupp hsub).symm))
  have htestD : Continuous
      (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hright : Tendsto
      (fun N => ∫ z, tensorCoefficient F basis (sequence N) q index out z*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) atTop
      (𝓝 (∫ z, tensorCoefficient F basis a q index out z*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) := by
    apply hconv q index out (tsupport test) hsupp hsub
      (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) htestD.continuousOn
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  exact tendsto_nhds_unique hleft (hright.neg.congr' (Eventually.of_forall
    (fun N => ((hsequence N).2.2 q i index out test htest hsupp hsub).symm)))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
