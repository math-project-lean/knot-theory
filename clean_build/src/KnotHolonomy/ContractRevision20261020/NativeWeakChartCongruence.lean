import KnotHolonomy.ContractRevision20261020.NativeWeakTensorUniqueness

/-! The literal original weak derivative is invariant under changing its
actual tensor representatives on chart-null sets. Both local L² clauses and
the exact test integrals are transferred; no off-chart values are assumed
to be linear, smooth, or equal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.FullContracts20261013.CovariantWeakSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem nativeTensorCoefficient_locallyL2_of_chart_ae {p : ℕ}
    (a c : Tensor (n := n) (V := V) p) (q : M)
    (hac : ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z))
    (index : Fin p → Fin n) (out : Fin r)
    (ha : LocallyL2 (chartDomain (n := n) F (V := V) q)
      (tensorCoefficient F b a q index out)) :
    LocallyL2 (chartDomain (n := n) F (V := V) q) (tensorCoefficient F b c q index out) := by
  intro C hC hsub
  have hcoef : tensorCoefficient F b a q index out =ᵐ[volume.restrict C]
      tensorCoefficient F b c q index out := by
    filter_upwards [ae_restrict_of_ae hac, ae_restrict_mem hC.measurableSet] with z hz hzC
    exact nativeTensorCoefficient_congr_at F b a c q z (hz (hsub hzC)) index out
  change eLpNorm (tensorCoefficient F b c q index out) 2 (volume.restrict C) < ⊤
  rw [← eLpNorm_congr_ae hcoef]
  exact ha C hC hsub

variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

theorem nativeWeakPartial_congr_at {p : ℕ}
    (a c : Tensor (n := n) (V := V) p)
    (da dc : Tensor (n := n) (V := V) (p + 1))
    (q : M) (i : Fin n) (index : Fin p → Fin n) (out : Fin r) (z : Model n)
    (hac : a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z))
    (hda : da ((extChartAt (𝓡 n) q).symm z) = dc ((extChartAt (𝓡 n) q).symm z)) :
    weakPartialCoefficient F g A b a da q i index out z =
      weakPartialCoefficient F g A b c dc q i index out z := by
  have hc (j : Fin p → Fin n) (l : Fin r) :=
    nativeTensorCoefficient_congr_at F b a c q z hac j l
  have hdc (j : Fin (p + 1) → Fin n) (l : Fin r) :=
    nativeTensorCoefficient_congr_at F b da dc q z hda j l
  simp only [weakPartialCoefficient, hc, hdc]

/-- Transfer of the exact original weak relation on the same charts,
including every local-L² requirement and every original compact test. -/
theorem nativeWeakDerivative_of_chart_ae {p : ℕ}
    (a c : Tensor (n := n) (V := V) p)
    (da dc : Tensor (n := n) (V := V) (p + 1))
    (hac : ∀ q : M, ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z))
    (hdadc : ∀ q : M, ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      da ((extChartAt (𝓡 n) q).symm z) = dc ((extChartAt (𝓡 n) q).symm z))
    (hda : WeakCovariantDerivative (n := n) F (V := V) g A b a da) :
    WeakCovariantDerivative (n := n) F (V := V) g A b c dc := by
  refine ⟨?_, ?_, ?_⟩
  · intro q index out
    exact nativeTensorCoefficient_locallyL2_of_chart_ae F b a c q (hac q) index out
      (hda.1 q index out)
  · intro q index out
    exact nativeTensorCoefficient_locallyL2_of_chart_ae F b da dc q (hdadc q) index out
      (hda.2.1 q index out)
  · intro q i index out test htest hsupp hsub
    have hleft :
        (fun z => weakPartialCoefficient F g A b c dc q i index out z * test z) =ᵐ[volume]
        (fun z => weakPartialCoefficient F g A b a da q i index out z * test z) := by
      filter_upwards [hac q, hdadc q] with z hz hdz
      by_cases ht : test z = 0
      · simp only [ht, mul_zero]
      · have hzU := hsub (subset_tsupport test ht)
        rw [nativeWeakPartial_congr_at F b g A a c da dc q i index out z (hz hzU) (hdz hzU)]
    have hright :
        (fun z => tensorCoefficient F b a q index out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) =ᵐ[volume]
        (fun z => tensorCoefficient F b c q index out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
      filter_upwards [hac q] with z hz
      by_cases hzU : z ∈ chartDomain (n := n) F (V := V) q
      · rw [nativeTensorCoefficient_congr_at F b a c q z (hz hzU) index out]
      · have hnot : z ∉ tsupport test := fun h => hzU (hsub h)
        rw [fderiv_of_notMem_tsupport ℝ hnot]
        simp only [ContinuousLinearMap.zero_apply, mul_zero]
    calc
      _ = ∫ z, weakPartialCoefficient F g A b a da q i index out z * test z :=
        integral_congr_ae hleft
      _ = -(∫ z, tensorCoefficient F b a q index out z *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin n) ℝ i)) :=
        hda.2.2 q i index out test htest hsupp hsub
      _ = _ := congrArg Neg.neg (integral_congr_ae hright)

theorem nativeWeakDerivative_congr_chart_ae {p : ℕ}
    (a c : Tensor (n := n) (V := V) p)
    (da dc : Tensor (n := n) (V := V) (p + 1))
    (hac : ∀ q : M, ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      a ((extChartAt (𝓡 n) q).symm z) = c ((extChartAt (𝓡 n) q).symm z))
    (hdadc : ∀ q : M, ∀ᵐ z ∂volume, z ∈ chartDomain (n := n) F (V := V) q →
      da ((extChartAt (𝓡 n) q).symm z) = dc ((extChartAt (𝓡 n) q).symm z)) :
    WeakCovariantDerivative (n := n) F (V := V) g A b a da ↔
      WeakCovariantDerivative (n := n) F (V := V) g A b c dc := by
  constructor
  · exact nativeWeakDerivative_of_chart_ae F b g A a c da dc hac hdadc
  · intro hdc
    refine nativeWeakDerivative_of_chart_ae F b g A c a dc da ?_ ?_ hdc
    · intro q
      filter_upwards [hac q] with z hz hzU
      exact (hz hzU).symm
    · intro q
      filter_upwards [hdadc q] with z hz hzU
      exact (hz hzU).symm

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
