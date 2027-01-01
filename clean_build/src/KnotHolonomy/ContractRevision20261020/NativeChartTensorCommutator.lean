import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutator
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorReindex
import KnotHolonomy.ContractRevision20261020.NativeChartCommutatorCoefficients
import KnotHolonomy.ContractRevision20261020.NativeLocalL2ProductLimits

/-! Fixed ORIGINAL chart coefficients of the actual adjoint bracket
tensor. Exact Hölder membership and nonlinear compact-test convergence
follow from this same finite polynomial, without a measurable choice of
preferred moving frames or a different product tensor. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open NativeSmoothBianchi

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {dim : ℕ} (basis : Module.Basis (Fin dim) ℝ AdjointModel)

theorem nativeTensorCommutator_fixedChartCoefficient {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hz : z ∈ chartDomain AdjointModel (V := Fiber E) q)
      (index : Fin (p+r) → Fin 4) (out : Fin dim),
      tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b) q index out z =
        ∑ left : Fin dim, ∑ right : Fin dim,
          nativeCommutatorConstant basis out left right *
            tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left z *
            tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hz index out
  simpa only [tensorCoefficient,nativeTensorCommutator_apply] using
    nativeChartCommutator_coefficient basis E J q ((extChartAt (𝓡 4) q).symm z) hz.2
      (a ((extChartAt (𝓡 4) q).symm z)
        (fun i => chartFrame q z (index (Fin.castAdd r i))))
      (b ((extChartAt (𝓡 4) q).symm z)
        (fun i => chartFrame q z (index (Fin.natAdd p i)))) out

/-- Reindexing the actual tensor only reindexes its actual fixed-chart
arguments. This identity is pointwise, including off-chart values. -/
theorem nativeTensorReindex_fixedChartCoefficient {p r : ℕ}
    (e : Fin p ≃ Fin r) (a : ASDAdjoint.CovariantTensor E p)
    (q : ASDGeometry.Complement G) (z : Model 4) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (index : Fin r → Fin 4) (out : Fin dim),
      tensorCoefficient AdjointModel basis (nativeTensorReindex e a) q index out z =
        tensorCoefficient AdjointModel basis a q (fun i => index (e i)) out z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro index out
  rfl

/-- Genuine fixed-chart Hölder control of the SAME native bracket
coefficient, for any actual Hölder triple. -/
theorem nativeTensorCommutator_fixedChart_memLp {p r : ℕ} {s t w : ℝ≥0∞}
    [ENNReal.HolderTriple s t w]
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) (C : Set (Model 4)) (hC : IsCompact C) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (hCU : C ⊆ chartDomain AdjointModel (V := Fiber E) q)
      (ha : ∀ index out, MemLp (tensorCoefficient AdjointModel basis a q index out)
        s (volume.restrict C))
      (hb : ∀ index out, MemLp (tensorCoefficient AdjointModel basis b q index out)
        t (volume.restrict C))
      (index : Fin (p+r) → Fin 4) (out : Fin dim),
      MemLp (tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b) q index out)
        w (volume.restrict C) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hCU ha hb index out
  have hsum : MemLp (fun z => ∑ left : Fin dim, ∑ right : Fin dim,
      nativeCommutatorConstant basis out left right *
        tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left z *
        tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z)
      w (volume.restrict C) := by
    exact memLp_finsetSum Finset.univ (fun left _ =>
      memLp_finsetSum Finset.univ (fun right _ =>
        ((ha (fun i => index (Fin.castAdd r i)) left).const_mul
          (nativeCommutatorConstant basis out left right)).mul
            (hb (fun i => index (Fin.natAdd p i)) right)))
  have heq : (fun z => ∑ left : Fin dim, ∑ right : Fin dim,
      nativeCommutatorConstant basis out left right *
        tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left z *
        tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z) =ᵐ[volume.restrict C]
      tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b) q index out := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact (nativeTensorCommutator_fixedChartCoefficient E J basis a b q z (hCU hz) index out).symm
  exact (memLp_congr_ae heq).mp hsum

/-- The exact compact test pairing of the same bracket is the finite
sum of pairings of its actual original factors. -/
theorem nativeTensorCommutator_fixedChart_testPairing {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r)
    (q : ASDGeometry.Complement G) :
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : ∀ index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
      (tensorCoefficient AdjointModel basis a q index out))
      (hb : ∀ index out, LocallyL2 (chartDomain AdjointModel (V := Fiber E) q)
      (tensorCoefficient AdjointModel basis b q index out))
      (index : Fin (p+r) → Fin 4) (out : Fin dim)
      (C : Set (Model 4)) (hC : IsCompact C)
      (hCU : C ⊆ chartDomain AdjointModel (V := Fiber E) q)
      (test : Model 4 → ℝ) (htest : ContinuousOn test C)
      (hzero : ∀ z, z ∉ C → test z = 0),
      (∫ z, tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b)
        q index out z*test z) =
        ∑ left : Fin dim, ∑ right : Fin dim,
          nativeCommutatorConstant basis out left right * ∫ z,
            (tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left z *
              tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z)*test z := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb index out C hC hCU test htest hzero
  have hI (left right : Fin dim) : Integrable (fun z =>
      nativeCommutatorConstant basis out left right *
        ((tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left z *
          tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z)*test z)) :=
    (nativeLocalL2_product_test_integrable _ _ _
      (ha (fun i => index (Fin.castAdd r i)) left)
      (hb (fun i => index (Fin.natAdd p i)) right) C hC hCU test htest hzero).const_mul _
  have hexact : (fun z => tensorCoefficient AdjointModel basis (nativeTensorCommutator E a b)
      q index out z*test z) = (fun z => ∑ left : Fin dim, ∑ right : Fin dim,
        nativeCommutatorConstant basis out left right *
          ((tensorCoefficient AdjointModel basis a q (fun i => index (Fin.castAdd r i)) left z *
            tensorCoefficient AdjointModel basis b q (fun i => index (Fin.natAdd p i)) right z)*test z)) := by
    funext z
    by_cases hz : z ∈ C
    · rw [nativeTensorCommutator_fixedChartCoefficient E J basis a b q z (hCU hz) index out]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro left hleft
      apply Finset.sum_congr rfl
      intro right hright
      ring
    · simp only [hzero z hz,mul_zero,Finset.sum_const_zero]
  rw [hexact,integral_finsetSum _ (fun left _ => integrable_finsetSum _ (fun right _ => hI left right))]
  apply Finset.sum_congr rfl
  intro left hleft
  rw [integral_finsetSum _ (fun right _ => hI left right)]
  simp only [integral_const_mul]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
