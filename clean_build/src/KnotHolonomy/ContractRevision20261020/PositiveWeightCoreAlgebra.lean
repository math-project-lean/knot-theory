import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeSmoothLeibniz

/-!
Algebra on the original smooth tensor and original orbifold lift conditions.
The zero core and its exact original zero jet are constructed at every order.
First-jet additivity uses the actual local differentiability proof demanded by
the original covariant derivative. Higher-order linearity is not presupposed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

section Generic
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

theorem smoothTensor_zero (p : ℕ) : SmoothTensor F (0 : Tensor (n := n) (V := V) p) := by
  intro q index
  apply contDiffOn_const.congr
  intro z hz
  simp only [Pi.zero_apply, ContinuousMultilinearMap.zero_apply]
  exact ((trivializationAt F V q).toPretrivialization.linear ℝ hz.2).map_zero

theorem smoothTensor_add {p : ℕ}
    (a b : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (hb : SmoothTensor F b) :
    SmoothTensor F (fun q => a q + b q) := by
  intro q index
  apply ((ha q index).add (hb q index)).congr
  intro z hz
  simp only [ContinuousMultilinearMap.add_apply]
  exact ((trivializationAt F V q).toPretrivialization.linear ℝ hz.2).map_add _ _

variable (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)

theorem iteratedCovariantJet_zero (p k : ℕ) :
    iteratedCovariantJet F g A (0 : Tensor (n := n) (V := V) p) k = 0 := by
  induction k with
  | zero =>
      funext X q
      simp [iteratedCovariantJet]
  | succ k ih =>
      funext X q
      simp [iteratedCovariantJet, ih, covariantStep, CovariantDerivative.zero]

theorem jetAt_zero (p k : ℕ) (q : M)
    (v : Fin (tensorRank p k) → TangentSpace (𝓡 n) q) :
    jetAt F g A (0 : Tensor (n := n) (V := V) p) k q v = 0 := by
  rw [jetAt, iteratedCovariantJet_zero]
  rfl

theorem weightedJet_zero {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
    (weight : M → ℝ) (p k : ℕ) :
    weightedJet F g A basis weight (0 : Tensor (n := n) (V := V) p) k = 0 := by
  funext q
  apply PiLp.ext
  intro index
  simp [weightedJet, jetAt_zero, metricFiberCoefficient]

/-- Additivity of the first genuine native jet, on its actual original
smooth tensor carrier. Every connection additivity premise is discharged. -/
theorem jetAt_one_add_of_smoothTensor {p : ℕ}
    (a b : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a) (hb : SmoothTensor F b)
    (q : M) (v : Fin (p + 1) → TangentSpace (𝓡 n) q) :
    jetAt F g A (fun x => a x + b x) 1 q v =
      jetAt F g A a 1 q v + jetAt F g A b 1 q v := by
  have h := A.isCovariantDerivativeOnUniv.add
    (smoothTensor_nativeExtension_mdifferentiableAt F a ha q (fun i => v i.succ))
    (smoothTensor_nativeExtension_mdifferentiableAt F b hb q (fun i => v i.succ))
  have he := congrArg (fun L : TangentSpace (𝓡 n) q →L[ℝ] V q => L (v 0)) h
  change A (fun x =>
      a x (fun i => FiberBundle.extend (Model n) (v i.succ) x) +
      b x (fun i => FiberBundle.extend (Model n) (v i.succ) x)) q (v 0) =
    A (fun x => a x (fun i => FiberBundle.extend (Model n) (v i.succ) x)) q (v 0) +
    A (fun x => b x (fun i => FiberBundle.extend (Model n) (v i.succ) x)) q (v 0) at he
  simp only [jetAt, iteratedCovariantJet, tensorRank, covariantStep,
    ContinuousMultilinearMap.add_apply, FiberBundle.extend_apply_self,
    Finset.sum_add_distrib]
  rw [he]
  module

theorem jetAt_one_const_smul_of_smoothTensor {p : ℕ}
    (a : Tensor (n := n) (V := V) p) (ha : SmoothTensor F a)
    (c : ℝ) (q : M) (v : Fin (p + 1) → TangentSpace (𝓡 n) q) :
    jetAt F g A (fun x => c • a x) 1 q v = c • jetAt F g A a 1 q v := by
  simpa [mvfderiv] using jetAt_one_smul_of_smoothTensor F g A a ha
    (fun _ : M => c) q v mdifferentiableAt_const

end Generic

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ}

theorem nativeOrbifoldSmoothTensorInChart_zero (C : ASDAdjoint.OrbifoldChart E nu omega)
    (degree : ℕ) : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree 0 := by
  refine ⟨0, contDiffOn_const, ?_, ?_⟩
  · intro z v
    simp
  · intro k z hz v
    simp

theorem nativeOrbifoldSmoothTensorInChart_add (C : ASDAdjoint.OrbifoldChart E nu omega)
    (degree : ℕ) (a b : ASDAdjoint.CovariantTensor E degree)
    (ha : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree a)
    (hb : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree b) :
    ASDAdjoint.OrbifoldSmoothTensorInChart E C degree (fun q => a q + b q) := by
  obtain ⟨fa, hfa, hva, hda⟩ := ha
  obtain ⟨fb, hfb, hvb, hdb⟩ := hb
  refine ⟨fun z => fa z + fb z, hfa.add hfb, ?_, ?_⟩
  · intro z v
    simp only [ContinuousMultilinearMap.add_apply, hva, hvb, map_add]
  · intro k z hz v
    simp only [ContinuousMultilinearMap.add_apply, hda k z hz, hdb k z hz, map_add]

theorem nativeOrbifoldSmoothTensorInChart_smul (C : ASDAdjoint.OrbifoldChart E nu omega)
    (degree : ℕ) (c : ℝ) (a : ASDAdjoint.CovariantTensor E degree)
    (ha : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree a) :
    ASDAdjoint.OrbifoldSmoothTensorInChart E C degree (fun q => c • a q) := by
  obtain ⟨f, hf, hv, hd⟩ := ha
  refine ⟨fun z => c • f z, hf.const_smul c, ?_, ?_⟩
  · intro z v
    simp only [ContinuousMultilinearMap.smul_apply, hv, map_smul]
  · intro k z hz v
    simp only [ContinuousMultilinearMap.smul_apply, hd k z hz, map_smul]

variable (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

theorem nativeOrbifoldSmoothTensor_zero (degree : ℕ) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas degree 0 :=
  fun s => nativeOrbifoldSmoothTensorInChart_zero E (atlas.charts s) degree

theorem nativeOrbifoldSmoothTensor_add (degree : ℕ)
    (a b : ASDAdjoint.CovariantTensor E degree)
    (ha : ASDAdjoint.OrbifoldSmoothTensor E atlas degree a)
    (hb : ASDAdjoint.OrbifoldSmoothTensor E atlas degree b) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas degree (fun q => a q + b q) :=
  fun s => nativeOrbifoldSmoothTensorInChart_add E (atlas.charts s) degree a b (ha s) (hb s)

theorem nativeOrbifoldSmoothTensor_smul (degree : ℕ) (c : ℝ)
    (a : ASDAdjoint.CovariantTensor E degree)
    (ha : ASDAdjoint.OrbifoldSmoothTensor E atlas degree a) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas degree (fun q => c • a q) :=
  fun s => nativeOrbifoldSmoothTensorInChart_smul E (atlas.charts s) degree c a (ha s)

variable (J : ASDAdjoint.Geometry E) (g : ASDGeometry.Metric G)
  (mu : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)

/-- The actual original core is inhabited by its actual zero tensor at every
jet order, including all the original orbifold extension conditions. -/
def originalOrbifoldCoreZero (degree k : ℕ) :
    ASDDomains.OrbifoldCore E J atlas g mu Aref Dref degree k := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  refine ⟨⟨0, smoothTensor_zero ASDAdjoint.AdjointModel degree, ?_⟩,
    nativeOrbifoldSmoothTensor_zero E atlas degree⟩
  intro j
  rw [weightedJet_zero]
  exact MemLp.zero

theorem originalOrbifoldCoreZero_value (degree k : ℕ) :
    (originalOrbifoldCoreZero E atlas J g mu Aref Dref degree k).val.val = 0 := rfl

theorem originalJetMap_zero (degree k : ℕ) :
    ASDDomains.jetMap E J atlas g mu Aref Dref degree k
      (originalOrbifoldCoreZero E atlas J g mu Aref Dref degree k) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  apply PiLp.ext
  intro j
  simp [ASDDomains.jetMap, jetLpMap, originalOrbifoldCoreZero, weightedJet_zero]

theorem originalSobolevJetSet_zero (degree k : ℕ) :
    (0 : ASDDomains.JetSpace mu degree k) ∈
      ASDDomains.SobolevJetSet E J atlas g mu Aref Dref degree k := by
  apply subset_closure
  exact ⟨originalOrbifoldCoreZero E atlas J g mu Aref Dref degree k,
    originalJetMap_zero E atlas J g mu Aref Dref degree k⟩

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
