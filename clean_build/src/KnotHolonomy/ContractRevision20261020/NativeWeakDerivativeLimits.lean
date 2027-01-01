import KnotHolonomy.ContractRevision20261020.NativeWeakTestFunctional
import KnotHolonomy.ContractRevision20261020.NativeLocalL2LimitMembership

/-! The ORIGINAL weak covariant derivative is stable under local L²
convergence of the SAME input and output tensors in every actual chart.
No derivative relation for the limit is assumed. This is the test-identity
step of the actual completed-jet closedness argument. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option diagnostics false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

theorem nativeWeakCovariantDerivative_of_localL2_limits {p : ℕ}
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (sequence : ℕ → Tensor (n := n) (V := V) p)
    (dsequence : ℕ → Tensor (n := n) (V := V) (p + 1))
    (a : Tensor (n := n) (V := V) p)
    (da : Tensor (n := n) (V := V) (p + 1))
    (hsequence : ∀ N, WeakCovariantDerivative (n := n) F (V := V) g A b
      (p := p) (sequence N) (dsequence N))
    (hconv : ∀ (q : M) (index : Fin p → Fin n) (out : Fin r)
      (C : Set (Model n)), IsCompact C → C ⊆ chartDomain (n := n) F (V := V) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient F b (sequence N) q index out - tensorCoefficient F b a q index out)
          2 (volume.restrict C)) atTop (𝓝 0))
    (hdconv : ∀ (q : M) (index : Fin (p + 1) → Fin n) (out : Fin r)
      (C : Set (Model n)), IsCompact C → C ⊆ chartDomain (n := n) F (V := V) q →
        Tendsto (fun N => eLpNorm
          (tensorCoefficient F b (dsequence N) q index out - tensorCoefficient F b da q index out)
          2 (volume.restrict C)) atTop (𝓝 0)) :
    WeakCovariantDerivative (n := n) F (V := V) g A b (p := p) a da := by
  classical
  have ha (q : M) (index : Fin p → Fin n) (out : Fin r) :
      LocallyL2 (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b a q index out) :=
    nativeLocallyL2_of_eLpNorm_sub_tendsto
      (chartDomain (n := n) F (V := V) q)
      (fun N => tensorCoefficient F b (sequence N) q index out)
      (tensorCoefficient F b a q index out)
      (fun N => (hsequence N).1 q index out) (hconv q index out)
  have hda (q : M) (index : Fin (p + 1) → Fin n) (out : Fin r) :
      LocallyL2 (chartDomain (n := n) F (V := V) q)
        (tensorCoefficient F b da q index out) :=
    nativeLocallyL2_of_eLpNorm_sub_tendsto
      (chartDomain (n := n) F (V := V) q)
      (fun N => tensorCoefficient F b (dsequence N) q index out)
      (tensorCoefficient F b da q index out)
      (fun N => (hsequence N).2.1 q index out) (hdconv q index out)
  refine ⟨ha, hda, ?_⟩
  intro q i index out test htest hsupp hsub
  let fullIndex : Fin (p + 1) → Fin n := Fin.cases i index
  have hzero : ∀ z, z ∉ tsupport test → test z = 0 :=
    fun _ hz => image_eq_zero_of_notMem_tsupport hz
  have h0 : Tendsto
      (fun N => ∫ z, tensorCoefficient F b (dsequence N) q fullIndex out z * test z)
      atTop (𝓝 (∫ z, tensorCoefficient F b da q fullIndex out z * test z)) :=
    nativeLocalL2_testPairing_tendsto
      (chartDomain (n := n) F (V := V) q)
      (fun N => tensorCoefficient F b (dsequence N) q fullIndex out)
      (tensorCoefficient F b da q fullIndex out)
      (fun N => (hsequence N).2.1 q fullIndex out)
      (hda q fullIndex out) (hdconv q fullIndex out)
      (tsupport test) hsupp hsub test htest.continuous.continuousOn hzero
  have h1 (input : Fin r) : Tendsto
      (fun N => ∫ z, tensorCoefficient F b (sequence N) q index input z *
        (connectionCoefficient F A b q i out input z * test z)) atTop
      (𝓝 (∫ z, tensorCoefficient F b a q index input z *
        (connectionCoefficient F A b q i out input z * test z))) := by
    apply nativeLocalL2_testPairing_tendsto
      (chartDomain (n := n) F (V := V) q)
      (fun N => tensorCoefficient F b (sequence N) q index input)
      (tensorCoefficient F b a q index input)
      (fun N => (hsequence N).1 q index input) (ha q index input) (hconv q index input)
      (tsupport test) hsupp hsub
      (fun z => connectionCoefficient F A b q i out input z * test z)
    · exact ((nativeConnectionCoefficient_continuousOn F A b hA q i out input).mono hsub).mul
        htest.continuous.continuousOn
    · intro z hz
      rw [hzero z hz, mul_zero]
  have h2 (slot : Fin p) (j : Fin n) : Tendsto
      (fun N => ∫ z, tensorCoefficient F b (sequence N) q (Function.update index slot j) out z *
        (christoffel g q z j i (index slot) * test z)) atTop
      (𝓝 (∫ z, tensorCoefficient F b a q (Function.update index slot j) out z *
        (christoffel g q z j i (index slot) * test z))) := by
    apply nativeLocalL2_testPairing_tendsto
      (chartDomain (n := n) F (V := V) q)
      (fun N => tensorCoefficient F b (sequence N) q (Function.update index slot j) out)
      (tensorCoefficient F b a q (Function.update index slot j) out)
      (fun N => (hsequence N).1 q (Function.update index slot j) out)
      (ha q (Function.update index slot j) out) (hconv q (Function.update index slot j) out)
      (tsupport test) hsupp hsub
      (fun z => christoffel g q z j i (index slot) * test z)
    · exact ((nativeChristoffel_continuousOn g q j i (index slot)).mono
        (hsub.trans inter_subset_left)).mul htest.continuous.continuousOn
    · intro z hz
      rw [hzero z hz, mul_zero]
  have hleft : Tendsto
      (fun N => ∫ z, weakPartialCoefficient F g A b (sequence N) (dsequence N)
        q i index out z * test z) atTop
      (𝓝 (∫ z, weakPartialCoefficient F g A b a da q i index out z * test z)) := by
    have hsum := (h0.sub (tendsto_finsetSum Finset.univ (fun input _ => h1 input))).add
      (tendsto_finsetSum Finset.univ (fun slot _ =>
        tendsto_finsetSum Finset.univ (fun j _ => h2 slot j)))
    change Tendsto _ atTop (𝓝 (nativeWeakPartialTestPairing F b g A a da q i index out test))
    rw [nativeWeakPartial_testIntegral_eq F b g A hA a da q i index out
      fullIndex rfl (ha q) (hda q fullIndex out) test htest.continuous hsupp hsub]
    exact hsum.congr' (Eventually.of_forall (fun N =>
      (nativeWeakPartial_testIntegral_eq F b g A hA (sequence N) (dsequence N)
        q i index out fullIndex rfl ((hsequence N).1 q) ((hsequence N).2.1 q fullIndex out)
        test htest.continuous hsupp hsub).symm))
  have htestD : Continuous
      (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hright : Tendsto
      (fun N => ∫ z, tensorCoefficient F b (sequence N) q index out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) atTop
      (𝓝 (∫ z, tensorCoefficient F b a q index out z *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))) := by
    apply nativeLocalL2_testPairing_tendsto
      (chartDomain (n := n) F (V := V) q)
      (fun N => tensorCoefficient F b (sequence N) q index out)
      (tensorCoefficient F b a q index out)
      (fun N => (hsequence N).1 q index out) (ha q index out) (hconv q index out)
      (tsupport test) hsupp hsub
      (fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i))
      htestD.continuousOn
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz]
    rfl
  exact tendsto_nhds_unique hleft (hright.neg.congr' (Eventually.of_forall
    (fun N => ((hsequence N).2.2 q i index out test htest hsupp hsub).symm)))

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
