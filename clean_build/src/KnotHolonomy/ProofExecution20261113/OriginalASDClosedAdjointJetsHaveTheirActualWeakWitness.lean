import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
universe u

set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 550000

open scoped Matrix MatrixOrder
open CovariantSobolev
open KnotHolonomy.Dots.Development.ImmersedCobordism
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

section CompactScalarPairings
set_option backward.isDefEq.respectTransparency true

/-- The two measured functions converge strongly using the same scalar
representatives in the fixed compact restriction. -/
private def ScalarChartConvergence (C : Set (Model 4)) (f : ℕ → Model 4 → ℝ)
    (f₀ : Model 4 → ℝ) : Prop :=
  (∀ n, MemLp (f n) 2 (volume.restrict C)) ∧ MemLp f₀ 2 (volume.restrict C) ∧
    Tendsto (fun n => eLpNorm (fun z => f n z - f₀ z) 2 (volume.restrict C)) atTop (𝓝 0)

private theorem compact_scalar_pairing_limit {C : Set (Model 4)} (hC : IsCompact C)
    {f : ℕ → Model 4 → ℝ} {f₀ : Model 4 → ℝ} (hf : ScalarChartConvergence C f f₀)
    (v : Model 4 → ℝ) (hv : ContinuousOn v C) (hVs : Function.support v ⊆ C) :
    Tendsto (fun n => ∫ z, f n z * v z) atTop (𝓝 (∫ z, f₀ z * v z)) := by
  have h := PositiveWeakJetLimits.l2_scalar_pairing_limit (volume.restrict C) f f₀ v hf.1 hf.2.1
    (PositiveWeakJetLimits.continuousOn_compact_memLp C hC v hv) hf.2.2
  simp_rw [← PositiveWeakJetLimits.integral_mul_eq_restrict_of_support C hC _ v hVs] at h
  exact h

private theorem compact_corrected_coefficient_limit {I J R : Type*}
    [Fintype I] [Fintype J] [Fintype R] {C : Set (Model 4)} (hC : IsCompact C)
    (a : ℕ → I → Model 4 → ℝ) (a₀ : I → Model 4 → ℝ)
    (b : ℕ → J → R → Model 4 → ℝ) (b₀ : J → R → Model 4 → ℝ)
    (df f : ℕ → Model 4 → ℝ) (df₀ f₀ test dt : Model 4 → ℝ)
    (conn : I → Model 4 → ℝ) (lc : J → R → Model 4 → ℝ)
    (ha : ∀ i, ScalarChartConvergence C (fun n => a n i) (a₀ i))
    (hb : ∀ j r, ScalarChartConvergence C (fun n => b n j r) (b₀ j r))
    (hf : ScalarChartConvergence C f f₀) (hdf : ScalarChartConvergence C df df₀)
    (ht : ContinuousOn test C) (hdt : ContinuousOn dt C)
    (htS : Function.support test ⊆ C) (hdtS : Function.support dt ⊆ C)
    (hc : ∀ i, ContinuousOn (conn i) C) (hl : ∀ j r, ContinuousOn (lc j r) C)
    (hEq : ∀ n,
      (∫ z, (df n z - (∑ i, conn i z * a n i z) + ∑ j, ∑ r, lc j r z * b n j r z) * test z) =
        -(∫ z, f n z * dt z)) :
    (∫ z, (df₀ z - (∑ i, conn i z * a₀ i z) + ∑ j, ∑ r, lc j r z * b₀ j r z) * test z) =
      -(∫ z, f₀ z * dt z) := by
  classical
  let pair : (Model 4 → ℝ) → (Model 4 → ℝ) → ℝ := fun u v => ∫ z, u z * v z
  let w : I → Model 4 → ℝ := fun i z => conn i z * test z
  let v : J → R → Model 4 → ℝ := fun j r z => lc j r z * test z
  let lhs (d : Model 4 → ℝ) (x : I → Model 4 → ℝ) (y : J → R → Model 4 → ℝ) :=
    pair d test - (∑ i, pair (x i) (w i)) + ∑ j, ∑ r, pair (y j r) (v j r)
  have hWS (i : I) : Function.support (w i) ⊆ C := by
    intro z hz
    apply htS
    intro hz0
    exact hz (by simp [w, hz0])
  have hVS (j : J) (r : R) : Function.support (v j r) ⊆ C := by
    intro z hz
    apply htS
    intro hz0
    exact hz (by simp [v, hz0])
  have hW (i : I) : ContinuousOn (w i) C := (hc i).mul ht
  have hV (j : J) (r : R) : ContinuousOn (v j r) C := (hl j r).mul ht
  have hInt (u test₀ : Model 4 → ℝ) (hu : MemLp u 2 (volume.restrict C))
      (hTest₀ : ContinuousOn test₀ C) (hS₀ : Function.support test₀ ⊆ C) :
      Integrable (fun z => u z * test₀ z) :=
    PositiveWeakJetLimits.global_product_integrable_of_compact C u test₀ hu
      (PositiveWeakJetLimits.continuousOn_compact_memLp C hC test₀ hTest₀) hS₀
  have split (d : Model 4 → ℝ) (x : I → Model 4 → ℝ) (y : J → R → Model 4 → ℝ)
      (hd : MemLp d 2 (volume.restrict C)) (hx : ∀ i, MemLp (x i) 2 (volume.restrict C))
      (hy : ∀ j r, MemLp (y j r) 2 (volume.restrict C)) :
      (∫ z, (d z - (∑ i, conn i z * x i z) + ∑ j, ∑ r, lc j r z * y j r z) * test z) =
        lhs d x y := by
    have hXi (i : I) : Integrable (fun z => (conn i z * x i z) * test z) := by
      simpa only [w, mul_assoc, mul_left_comm, mul_comm] using hInt (x i) (w i) (hx i) (hW i) (hWS i)
    have hYj (j : J) (r : R) : Integrable (fun z => (lc j r z * y j r z) * test z) := by
      simpa only [v, mul_assoc, mul_left_comm, mul_comm] using
        hInt (y j r) (v j r) (hy j r) (hV j r) (hVS j r)
    have hh := PositiveWeakJetLimits.integral_corrected_finite_decompose volume d test
      (fun i z => conn i z * x i z) (fun j r z => lc j r z * y j r z)
      (hInt d test hd ht htS) hXi hYj
    simpa only [lhs, pair, w, v, mul_assoc, mul_left_comm, mul_comm] using hh
  have lim_d : Tendsto (fun n => pair (df n) test) atTop (𝓝 (pair df₀ test)) :=
    compact_scalar_pairing_limit hC hdf test ht htS
  have lim_a : Tendsto (fun n => ∑ i, pair (a n i) (w i)) atTop (𝓝 (∑ i, pair (a₀ i) (w i))) :=
    tendsto_finsetSum _ fun i _ => compact_scalar_pairing_limit hC (ha i) (w i) (hW i) (hWS i)
  have lim_b : Tendsto (fun n => ∑ j, ∑ r, pair (b n j r) (v j r))
      atTop (𝓝 (∑ j, ∑ r, pair (b₀ j r) (v j r))) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun r _ =>
      compact_scalar_pairing_limit hC (hb j r) (v j r) (hV j r) (hVS j r)
  have lim_lhs : Tendsto (fun n => lhs (df n) (a n) (b n)) atTop (𝓝 (lhs df₀ a₀ b₀)) :=
    (lim_d.sub lim_a).add lim_b
  have lim_rhs : Tendsto (fun n => -(pair (f n) dt)) atTop (𝓝 (-(pair f₀ dt))) :=
    (compact_scalar_pairing_limit hC hf dt hdt hdtS).neg
  have eq_functions : (fun n => lhs (df n) (a n) (b n)) = (fun n => -(pair (f n) dt)) := by
    funext n
    exact (split (df n) (a n) (b n) (hdf.1 n) (fun i => (ha i).1 n)
      (fun j r => (hb j r).1 n)).symm.trans (hEq n)
  rw [eq_functions] at lim_lhs
  exact (split df₀ a₀ b₀ hdf.2.1 (fun i => (ha i).2.1) (fun j r => (hb j r).2.1)).trans
    (tendsto_nhds_unique lim_lhs lim_rhs)

end CompactScalarPairings

section LocalChartLimits

variable {M F : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] {r : ℕ}
  (b : Module.Basis (Fin r) ℝ F)

private def strongChartLimit {p : ℕ}
    (U : ℕ → Tensor (n := 4) (V := V) p) (T : Tensor (n := 4) (V := V) p) : Prop :=
  ∀ (q : M) (β : Fin p → Fin 4) (l : Fin r) (C : Set (Model 4)), IsCompact C →
    C ⊆ CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q →
    let f := CovariantWeakSobolev.tensorCoefficient F b T q β l
    MemLp f 2 (volume.restrict C) ∧
      Tendsto (fun n => eLpNorm (fun z => CovariantWeakSobolev.tensorCoefficient F b (U n) q β l z - f z)
        2 (volume.restrict C)) atTop (𝓝 0)

set_option linter.style.haveILetI false in
private theorem smooth_coefficient {p : ℕ} (T : Tensor (n := 4) (V := V) p)
    (hT : SmoothTensor F T) (q : M) (β : Fin p → Fin 4) (l : Fin r) :
    ContDiffOn ℝ ∞ (CovariantWeakSobolev.tensorCoefficient F b T q β l)
      (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q) := by
  haveI : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  exact ((b.coord l).toContinuousLinearMap.contDiff).comp_contDiffOn (hT q β)

private theorem smooth_coefficient_locallyL2 {p : ℕ} (T : Tensor (n := 4) (V := V) p)
    (hT : SmoothTensor F T) (q : M) (β : Fin p → Fin 4) (l : Fin r) :
    CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q)
      (CovariantWeakSobolev.tensorCoefficient F b T q β l) := by
  intro C hC hSub
  exact PositiveWeakJetLimits.continuousOn_compact_memLp C hC _
    ((smooth_coefficient b T hT q β l).continuousOn.mono hSub)

variable [IsManifold (𝓡 4) ∞ M] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]

private theorem unweighted_tensor_readout (g : SmoothMetric (n := 4) M) {p : ℕ}
    (T : Tensor (n := 4) (V := V) p) (q : M) :
    CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) T q =
      CFCMetricReadout.originalTensorReadout (V := V) F g q b (T q) := by
  rw [congrFun (CFCMetricReadout.originalTensorReadout_full_value (p := p) F g q b) (T q)]
  simp only [CovariantWeakSobolev.weightedTensor, one_mul]

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 1024 in
set_option maxHeartbeats 180000 in
omit [IsManifold (𝓡 4) ∞ M] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)] in
private theorem scalar_coefficient_distributional_limit
    (g : SmoothMetric (n := 4) M) (D : CovariantDerivative (𝓡 4) F V)
    {p : ℕ} (U : ℕ → Tensor (n := 4) (V := V) p)
    (dU : ℕ → Tensor (n := 4) (V := V) (p + 1))
    (T : Tensor (n := 4) (V := V) p) (dT : Tensor (n := 4) (V := V) (p + 1))
    (hWeak : ∀ n, CovariantWeakSobolev.WeakCovariantDerivative F g D b (U n) (dU n))
    (hConn : ∀ (q : M) (i : Fin 4) (l j : Fin r),
      ContinuousOn (CovariantWeakSobolev.connectionCoefficient F D b q i l j)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q))
    (hChristoffel : ∀ (q : M) (j i k : Fin 4),
      ContinuousOn (fun z => christoffel g q z j i k)
        (CovariantWeakSobolev.chartDomain (n := 4) F (V := V) q))
    (hT : strongChartLimit b U T) (hdT : strongChartLimit b dU dT) :
    CovariantWeakSobolev.WeakCovariantDerivative F g D b T dT := by
  refine ⟨fun q β l C hC hSub => (hT q β l C hC hSub).1,
    fun q β l C hC hSub => (hdT q β l C hC hSub).1, ?_⟩
  intro q i β l test hTest hC hSub
  let C := tsupport test
  let dt := fun z => fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)
  let conn (j : Fin r) := CovariantWeakSobolev.connectionCoefficient F D b q i l j
  let lc (j : Fin p) (k : Fin 4) := fun z => christoffel g q z k i (β j)
  let f (R : Tensor (n := 4) (V := V) p) (γ : Fin p → Fin 4) (c : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient F b R q γ c
  have traces (γ : Fin p → Fin 4) (c : Fin r) :
      ScalarChartConvergence C (fun n => f (U n) γ c) (f T γ c) :=
    ⟨fun n => (hWeak n).1 q γ c C hC hSub, hT q γ c C hC hSub⟩
  have hw (n : ℕ) := (hWeak n).2.2 q i β l test hTest hC hSub
  simp only [CovariantWeakSobolev.weakPartialCoefficient] at hw ⊢
  generalize hβ : (Fin.cases i β : Fin (p+1) → Fin 4) = βnext at hw ⊢
  let coeffNext (R : Tensor (n := 4) (V := V) (p + 1))
      (γ : Fin (p + 1) → Fin 4) (c : Fin r) :=
    CovariantWeakSobolev.tensorCoefficient F b R q γ c
  have nextTraces (γ : Fin (p + 1) → Fin 4) (c : Fin r) :
      ScalarChartConvergence C (fun n => coeffNext (dU n) γ c) (coeffNext dT γ c) := by
    refine ⟨?_, hdT q γ c C hC hSub⟩
    intro n
    exact (hWeak n).2.1 q γ c C hC hSub
  have hdt : ContinuousOn dt C :=
    ((hTest.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const).continuousOn
  have hds : Function.support dt ⊆ C :=
    (subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ _)
  exact compact_corrected_coefficient_limit (C := C) hC
    (fun n j => f (U n) β j) (fun j => f T β j)
    (fun n s k => f (U n) (Function.update β s k) l)
    (fun s k => f T (Function.update β s k) l)
    (fun n => coeffNext (dU n) βnext l) (fun n => f (U n) β l)
    (coeffNext dT βnext l) (f T β l) test dt conn lc
    (traces β) (fun s k => traces (Function.update β s k) l) (traces β l) (nextTraces βnext l)
    hTest.continuous.continuousOn hdt (subset_tsupport test) hds
    (fun j => (hConn q i l j).mono hSub) (fun s k => (hChristoffel q k i (β s)).mono hSub) hw

end LocalChartLimits

open KnotHolonomy.Dots.Development.GaugeGeometry

open private adjoint_nativeConnection_localFrame_formula
  adjoint_nativeConnection_frameSection_eq_localFrame
  originalCompactChart_aeFromMetricVolume originalCompactChart_coefficientL2Bound
  originalAdjointWeakCoefficient_boundedByItsCFC from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads
open private originalActualAdjointChartConnectionCoefficient_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeakFirstEquations

set_option linter.style.haveILetI false in
/-- The actual derivative of a smooth adjoint tensor satisfies the weak
coordinate equation with every original Christoffel slot. -/
private theorem actual_smooth_step_is_weak
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
  let G := S.completion
  let M := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let b := ASDDomains.coefficientBasis
  ∀ {p : ℕ} (T : Tensor (n := 4) (V := W) p) (hT : SmoothTensor F T),
    CovariantWeakSobolev.WeakCovariantDerivative F g D.val b T
      (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT) := by
  intro G M E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro F W g D b p T hT
  classical
  let dT := AdjointFirstCovariantTensor.firstTensor E J g D.val T hT
  have hdT : SmoothTensor F dT :=
    AdjointFirstTensorSmooth.firstTensor_smooth E J g D.val _ hT
      (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J S.reference.val.val D)
  refine ⟨smooth_coefficient_locallyL2 b T hT, smooth_coefficient_locallyL2 b dT hdT, ?_⟩
  intro a i β l test ht hC hSub
  let e := extChartAt (𝓡 4) a
  let τ := trivializationAt F W a
  let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a
  have hO : IsOpen O := (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) τ.open_baseSet
  let w (j : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ j
  let Y (j : Fin 4) := nativeChartCoordinateField (𝓡 4) a (w j)
  let σ (γ : Fin p → Fin 4) : (x : M) → W x := fun x => T x (fun j => Y (γ j) x)
  let f (c : Fin ASDDomains.coefficientDimension) (x : M) :=
    τ.localFrameCoeff (𝓡 4) b c x (σ β x)
  let coef (c : Fin ASDDomains.coefficientDimension) :=
    CovariantWeakSobolev.tensorCoefficient F b T a β c
  have hYAt (j : Fin 4) (x : M) (hx : x ∈ e.source) :
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun y => (⟨y, Y j y⟩ : TangentBundle (𝓡 4) M)) x :=
    LeviCivitaSmooth.coordinateField_smoothAt a (w j) hx
  have hYOn (j : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, Y j y⟩ : TangentBundle (𝓡 4) M)) e.source :=
    fun x hx => (hYAt j x hx).contMDiffWithinAt
  have hσ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT e.source
    (isOpen_extChartAt_source a) (fun j => Y (β j)) (fun j => hYOn (β j))
  have hPoint (z : Model 4) (hz : z ∈ O) :
      CovariantWeakSobolev.weakPartialCoefficient F g D.val b T dT a i β l z =
        fderiv ℝ (coef l) z (w i) := by
    let q := e.symm z
    let X : Fin (p + 1) → VectorField (n := 4) (M := M) :=
      Fin.cons (Y i) (fun j => Y (β j))
    have hq : q ∈ e.source := e.map_target hz.1
    have hY (j : Fin 4) : Y j q = chartFrame a z j :=
      nativeChartCoordinateField_inverseChart (𝓡 4) a (w j) hz.1
    have hX (j : Fin (p+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x, X j x⟩ : TangentBundle (𝓡 4) M)) q := by
      refine Fin.cases ?_ (fun k => ?_) j
      · exact (hYAt i q hq).mdifferentiableAt (by simp)
      · exact (hYAt (β k) q hq).mdifferentiableAt (by simp)
    have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D.val T hT q X hX
    have htuple : (fun k => X k q) = fun k => chartFrame a z (Fin.cases i β k) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact hY i
      · exact hY (β j)
    rw [htuple] at hStep
    have hCorrection (s : Fin p) :
        T q (fun k => Function.update (fun j => Y (β j)) s
          (leviCivitaFormula g (Y (β s)) (Y i)) k q) =
        ∑ k : Fin 4, christoffel g a z k i (β s) • σ (Function.update β s k) q := by
      let v := fun k => Y (β k) q
      let B := leviCivitaFormula g (Y (β s)) (Y i) q
      have hu : (fun k => Function.update (fun j => Y (β j)) s
          (leviCivitaFormula g (Y (β s)) (Y i)) k q) = Function.update v s B := by
        funext k
        by_cases hk : k = s <;> simp [hk, v, B]
      have hB : B = ∑ k : Fin 4, christoffel g a z k i (β s) • Y k q := by
        change leviCivitaFormula g (Y (β s)) (Y i) q = _
        exact (EndTensorChartWeakGreen.chartCoordinate_leviCivita g a z hz.1 i (β s)).trans
          (Finset.sum_congr rfl fun j _ => congrArg (fun v => christoffel g a z j i (β s) • v) (hY j).symm)
      rw [hu, hB]
      change (T q).toMultilinearMap (Function.update v s (∑ k : Fin 4,
        christoffel g a z k i (β s) • Y k q)) = _
      rw [MultilinearMap.map_update_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [MultilinearMap.map_update_smul]
      congr 1
      apply congrArg (T q)
      funext j
      by_cases hj : j = s <;> simp [hj, v]
    have hValue :
        dT q (fun k => chartFrame a z (Fin.cases i β k)) =
        D.val (σ β) q (Y i q) -
          ∑ s : Fin p, ∑ k : Fin 4, christoffel g a z k i (β s) • σ (Function.update β s k) q := by
      change
        D.val (σ β) q (Y i q) -
          (∑ s : Fin p, T q (fun k => Function.update (fun j => Y (β j)) s
            (leviCivitaFormula g (Y (β s)) (Y i)) k q)) =
          dT q (fun k => chartFrame a z (Fin.cases i β k)) at hStep
      rw [Finset.sum_congr rfl (fun s _ => hCorrection s)] at hStep
      exact hStep.symm
    have hRead (T₀ : Tensor (n := 4) (V := W) p) (γ : Fin p → Fin 4)
        (y : Model 4) (hy : y ∈ O) (c : Fin ASDDomains.coefficientDimension) :
        τ.localFrameCoeff (𝓡 4) b c (e.symm y) (T₀ (e.symm y) (fun j => Y (γ j) (e.symm y))) =
          CovariantWeakSobolev.tensorCoefficient F b T₀ a γ c y := by
      have h := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
        (s := fun x => T₀ x (fun j => Y (γ j) x)) hy.2 (i := c)
      simpa only [CovariantWeakSobolev.tensorCoefficient, τ, e, Y, w, chartFrame,
        nativeChartCoordinateField_inverseChart (𝓡 4) a _ hy.1] using h
    have hσD := ((hσ q hq).contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hq)).mdifferentiableAt (by simp)
    have hfD : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f l) q :=
      mdifferentiableAt_localFrameCoeff b hz.2 hσD l
    have hCoord := EndTensorChartWeakGreen.scalarCoordinate_chain a (f l) z hz.1 hfD (w i)
    have hGerm : (f l ∘ e.symm) =ᶠ[𝓝 z] coef l := by
      filter_upwards [hO.mem_nhds hz] with y hy
      exact hRead T β y hy l
    rw [hGerm.fderiv_eq] at hCoord
    have hConn := adjoint_nativeConnection_localFrame_formula E J S.reference.val.val D a q b hz.2
      (σ β) hσD (Y i q) l
    have hConnRead (c : Fin ASDDomains.coefficientDimension) :
        τ.localFrameCoeff (𝓡 4) b l q (D.val (τ.localFrame b c) q (Y i q)) =
          CovariantWeakSobolev.connectionCoefficient F D.val b a i l c z := by
      rw [← adjoint_nativeConnection_frameSection_eq_localFrame E J S.reference.val.val D a q b c hz.2]
      have he := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b) (s := fun x =>
        D.val (CovariantWeakSobolev.frameSection F b a c) x (Y i x)) hz.2 (i := l)
      simpa only [CovariantWeakSobolev.connectionCoefficient, q, e, τ, hY i] using he
    have hValueRead : CovariantWeakSobolev.tensorCoefficient F b dT a (Fin.cases i β) l z =
        τ.localFrameCoeff (𝓡 4) b l q (dT q (fun k => chartFrame a z (Fin.cases i β k))) := by
      have he := τ.localFrameCoeff_eq_coeff (I := 𝓡 4) (b := b)
        (s := fun x => dT x (fun k => Y (Fin.cases i β k) x)) hz.2 (i := l)
      simpa only [CovariantWeakSobolev.tensorCoefficient, q, e, τ, hY] using he.symm
    have hReduced (j : Fin ASDDomains.coefficientDimension) : f j q = coef j z :=
      hRead T β z hz j
    change τ.localFrameCoeff (𝓡 4) b l q (D.val (σ β) q (Y i q)) =
      mvfderiv (𝓡 4) (f l) q (Y i q) +
      ∑ c, τ.localFrameCoeff (𝓡 4) b l q (D.val (τ.localFrame b c) q (Y i q)) * f c q at hConn
    simp_rw [hConnRead, hReduced] at hConn
    rw [hCoord] at hConn
    have hNext :
        CovariantWeakSobolev.tensorCoefficient F b dT a (Fin.cases i β) l z =
          τ.localFrameCoeff (𝓡 4) b l q (D.val (σ β) q (Y i q)) -
            ∑ s : Fin p, ∑ k : Fin 4, christoffel g a z k i (β s) *
              CovariantWeakSobolev.tensorCoefficient F b T a (Function.update β s k) l z := by
      rw [hValueRead, hValue]
      simp only [map_sub, map_sum, map_smul, smul_eq_mul]
      have hs (γ : Fin p → Fin 4) : τ.localFrameCoeff (𝓡 4) b l q (σ γ q) =
          CovariantWeakSobolev.tensorCoefficient F b T a γ l z := hRead T γ z hz l
      simp_rw [hs]
    rw [CovariantWeakSobolev.weakPartialCoefficient, hNext, hConn]
    change (fderiv ℝ (coef l) z (w i) + _) - _ - _ + _ = _
    ring
  have hI : (∫ z, CovariantWeakSobolev.weakPartialCoefficient F g D.val b T dT a i β l z * test z) =
      ∫ z, fderiv ℝ (coef l) z (w i) * test z := by
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : z ∈ tsupport test
    · rw [hPoint z (hSub hz)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [hI]
  exact EndTensorChartWeakGreen.scalar_local_compact_ibp O (coef l) test (w i)
    hO (smooth_coefficient b T hT a β l) ht hC hSub

private theorem scalar_memLp_and_tendsto_of_edist_bound
    {X : Type*} [PseudoEMetricSpace X] (m : Measure (Model 4))
    (u : ℕ → Model 4 → ℝ) (v : Model 4 → ℝ) (f : ℕ → X) (f₀ : X)
    (L : ENNReal) (hL : L ≠ ⊤) (hf : Tendsto f atTop (𝓝 f₀))
    (hMem : MemLp (u 0) 2 m)
    (hDist₀ : edist (f 0) f₀ ≠ ⊤)
    (hBound : ∀ n, eLpNorm (fun z => u n z - v z) 2 m ≤ L * edist (f n) f₀) :
    MemLp v 2 m ∧
      Tendsto (fun n => eLpNorm (fun z => u n z - v z) 2 m) atTop (𝓝 0) := by
  have hSub : MemLp (fun z => u 0 z - v z) 2 m :=
    (hBound 0).trans_lt (ENNReal.mul_lt_top hL.lt_top hDist₀.lt_top)
  have hEq : (fun z => u 0 z - (u 0 z - v z)) = v :=
    funext fun z => sub_sub_cancel (u 0 z) (v z)
  have hv : MemLp v 2 m := by
    rw [← hEq]
    exact hMem.sub hSub
  have hDist := hf.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ => f₀) atTop (𝓝 f₀))
  have hMul : Tendsto (fun n => L * edist (f n) f₀) atTop (𝓝 0) := by
    simpa only [edist_self, mul_zero, Function.comp_def] using
      ((ENNReal.continuous_const_mul hL).tendsto (edist f₀ f₀)).comp hDist
  exact ⟨hv, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMul
    (fun _ => bot_le) hBound⟩

/-- A strongly convergent actual metric jet has a strong flat L² read on
every compact part of each native coordinate chart. -/
private def StrongMetricChartReadLimit
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : Prop :=
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  S.GeometryConditions →
  ∀ {p : ℕ} (V : ℕ → ASDAdjoint.CovariantTensor E p) (V₀ : ASDAdjoint.CovariantTensor E p),
    let Z := JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
    ∀ (f : ℕ → Lp Z 2 μ) (f₀ : Lp Z 2 μ), Tendsto f atTop (𝓝 f₀) →
      (∀ n, SmoothTensor F (V n)) →
      (∀ n, ∀ᵐ q ∂μ, CFCMetricReadout.originalTensorReadout (V := W) F g q b
        (V n q - V₀ q) = f n q - f₀ q) →
      strongChartLimit b V V₀

set_option linter.style.haveILetI false in
private theorem strong_chart_of_metric_reads
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) : StrongMetricChartReadLimit S := by
  unfold StrongMetricChartReadLimit
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := S.bundle
  let J := S.adjoint
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  let F := ASDAdjoint.AdjointModel
  let W := ASDAdjoint.Fiber E
  let g := S.metricData.metric
  let μ := S.measure
  let b := ASDDomains.coefficientBasis
  intro hGeom p V V₀ f f₀ hf hSmooth hDiff a d l C hC hSub
  let e := extChartAt (𝓡 4) a
  let τ := trivializationAt F W a
  let m : Measure (Model 4) := volume.restrict C
  let coeff (T : ASDAdjoint.CovariantTensor E p) :=
    CovariantWeakSobolev.tensorCoefficient F b T a d l
  have hCt : C ⊆ e.target := fun z hz => (hSub hz).1
  obtain ⟨M, _, hB⟩ := originalAdjointWeakCoefficient_boundedByItsCFC S a d l C hC hSub
  obtain ⟨k, hk, hL2⟩ := originalCompactChart_coefficientL2Bound G g μ hGeom.volume a C hC hCt
  have hSubtract (U T : ASDAdjoint.CovariantTensor E p) (z : Model 4) (hz : z ∈ C) :
      coeff (U-T) z = coeff U z - coeff T z := by
    let q := e.symm z
    let args : Fin p → TangentSpace (𝓡 4) q := fun i => chartFrame a z (d i)
    let Q := b.coord l
    have hc (T : ASDAdjoint.CovariantTensor E p) :
        coeff T z = Q (τ.continuousLinearMapAt ℝ q (T q args)) := by
      rw [τ.continuousLinearMapAt_apply_of_mem ℝ (hSub hz).2]
      rfl
    rw [hc, hc, hc]
    change Q (τ.continuousLinearMapAt ℝ q (U q args - T q args)) = _
    rw [map_sub, map_sub]
  have hMem (n : ℕ) : MemLp (coeff (V n)) 2 m :=
    smooth_coefficient_locallyL2 b (V n) (hSmooth n) a d l C hC hSub
  obtain ⟨ss, _, hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hTogether : ∀ᵐ q ∂μ,
      (∀ n, CFCMetricReadout.originalTensorReadout (V := W) F g q b (V n q - V₀ q) = f n q - f₀ q) ∧
      Tendsto (fun n => f (ss n) q) atTop (𝓝 (f₀ q)) := by
    filter_upwards [ae_all_iff.mpr hDiff, hAe] with q h1 h2
    exact ⟨h1, h2⟩
  have hConv : ∀ᵐ z ∂m, Tendsto (fun n => coeff (V (ss n)) z) atTop (𝓝 (coeff V₀ z)) := by
    filter_upwards [originalCompactChart_aeFromMetricVolume G g μ hGeom.volume a C hC hCt
      _ hTogether, ae_restrict_mem hC.measurableSet] with z hz hzC
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hControl (n : ℕ) :
        ‖coeff (V (ss n)) z - coeff V₀ z‖ ≤ M * ‖f (ss n) (e.symm z) - f₀ (e.symm z)‖ := by
      have h := hB (V (ss n)-V₀) z hzC
      change |coeff (V (ss n)-V₀) z| ≤ M *
        ‖CFCMetricReadout.originalTensorReadout (V := W) F g (e.symm z) b
          (V (ss n) (e.symm z)-V₀ (e.symm z))‖ at h
      rw [hSubtract _ _ _ hzC, hz.1 (ss n)] at h
      simpa only [Real.norm_eq_abs] using h
    have hRight : Tendsto (fun n => M * ‖f (ss n) (e.symm z)-f₀ (e.symm z)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hz.2).const_mul M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRight
      (fun _ => norm_nonneg _) hControl
  have hAEM : AEStronglyMeasurable (coeff V₀) m :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hMem (ss n)).aestronglyMeasurable) hConv
  have hBound (n : ℕ) :
      eLpNorm (fun z => coeff (V n) z - coeff V₀ z) 2 m ≤
      (k * ENNReal.ofReal M) * edist (f n) f₀ := by
    rw [Lp.edist_def]
    exact hL2 (fun q => f n q - f₀ q) (fun z => coeff (V n) z - coeff V₀ z) M
      ((hMem n).aestronglyMeasurable.sub hAEM) (by
        filter_upwards [ae_restrict_of_ae (hDiff n),
          PositiveWeakJetLimits.chartPhysical_ae_source_and_mem g μ hGeom.volume a C hC hCt]
          with q hq hdom
        have h := hB (V n-V₀) (e q) hdom.2
        change |coeff (V n-V₀) (e q)| ≤ M *
          ‖CFCMetricReadout.originalTensorReadout (V := W) F g (e.symm (e q)) b
            (V n (e.symm (e q))-V₀ (e.symm (e q)))‖ at h
        change CFCMetricReadout.originalTensorReadout (V := W) F g q b (V n q-V₀ q) = f n q-f₀ q at hq
        rw [hSubtract _ _ _ hdom.2, e.left_inv hdom.1, hq] at h
        change ‖coeff (V n) (e q) - coeff V₀ (e q)‖ ≤ M * ‖f n q - f₀ q‖
        simpa only [Real.norm_eq_abs] using h)
  have hFin : k * ENNReal.ofReal M ≠ ⊤ := ENNReal.mul_ne_top hk ENNReal.ofReal_ne_top
  exact scalar_memLp_and_tendsto_of_edist_bound m (fun n => coeff (V n)) (coeff V₀)
    f f₀ (k * ENNReal.ofReal M) hFin hf (hMem 0) (edist_ne_top _ _) hBound

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  letI : MeasurableSpace M := borel M;
  let J := S.adjoint;
  let F := ASDAdjoint.AdjointModel;
  let W := ASDAdjoint.Fiber E;
  letI := J.fiberBundle;
  letI := J.vectorBundle;
  letI := J.smoothBundle;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let D := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  S.GeometryConditions →
  ∀ (degree order : ℕ)
    (u : ASDDomains.Sobolev E J S.atlas g μ Aref D degree order),
    ∃ T : CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
        F g D.val b μ (fun _ => 1) degree order,
      (∀ j q, CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T.val j) q =
        (u.val.ofLp j) q) ∧
      CovariantWeakSobolev.weakJetLpMap F g D.val b μ (fun _ => 1) degree order T = u.val ∧
      ∀ φ : M → ℝ, ASDDomains.PhysicalRealization E J S.atlas g μ Aref D degree order φ u
        (fun q => φ q • T.val (0 : Fin (order+1)) q)

set_option linter.style.haveILetI false in
/-- The original closed adjoint jet is represented by one ordered weak family,
whose zeroth member gives every literal physical rescaling. -/
theorem the_same_original_closed_adjoint_jets_are_actual_weak_jets : expectedType := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : MeasurableSpace M := borel M
  intro J F W
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g μ Aref D b hGeom degree order u
  let T : CovariantWeakSobolev.WeakJetFamily (n := 4) (V := W) degree order :=
    fun j q => pointTensorOfReadout E J g q (tensorRank degree j.val) ((u.val.ofLp j) q)
  have hRead (j : Fin (order + 1)) (q : M) :
      CFCMetricReadout.originalTensorReadout (V := W) F g q b (T j q) = (u.val.ofLp j) q :=
    readout_pointTensor E J g q (tensorRank degree j.val) ((u.val.ofLp j) q)
  have hWeighted (j : Fin (order + 1)) (q : M) :
      CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T j) q = (u.val.ofLp j) q :=
    (unweighted_tensor_readout b g (T j) q).trans (hRead j q)
  have hMem (j : Fin (order + 1)) :
      MemLp (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T j)) 2 μ := by
    rw [show CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) (T j) =
      (fun q => (u.val.ofLp j) q) from funext (hWeighted j)]
    exact Lp.memLp (u.val.ofLp j)

  let coreMap := ASDDomains.jetMap E J S.atlas g μ Aref D degree order
  have hu : u.val ∈ closure (Set.range coreMap) := u.property
  obtain ⟨v, hv⟩ := mem_closure_iff_seq_limit.mp hu
  choose a ha using hv.1
  have hApproach : Tendsto (fun n => coreMap (a n)) atTop (𝓝 u.val) :=
    hv.2.congr (fun n => (ha n).symm)
  let smooth (n : ℕ) (j : Fin (order + 1)) : Tensor (n := 4) (V := W) (tensorRank degree j.val) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref D (a n).val.val (a n).val.property.1 j.val
  have hSmooth (n : ℕ) (j : Fin (order + 1)) : SmoothTensor F (smooth n j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref D (a n).val.val (a n).val.property.1 j.val
  have hCoreRead (n : ℕ) (j : Fin (order + 1)) :
      ∀ᵐ q ∂μ, ((coreMap (a n)).ofLp j) q =
        CFCMetricReadout.originalTensorReadout (V := W) F g q b (smooth n j q) := by
    filter_upwards [((a n).val.property.2 j).coeFn_toLp] with q hq
    change (((a n).val.property.2 j).toLp _) q = _
    rw [hq]
    have hT := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref D (a n).val.val
      (a n).val.property.1 j.val q
    rw [congrFun (CFCMetricReadout.originalTensorReadout_full_value
      (p := tensorRank degree j.val) F g q b) (smooth n j q)]
    simp only [CovariantSobolev.weightedJet, one_mul]
    congr 1
    funext i
    exact congrArg (fun x : W q => metricFiberCoefficient F b q x i.2)
      (congrFun hT (fun k => metricFrame g q (i.1 k))).symm
  have hLimit (j : Fin (order + 1)) : strongChartLimit b (fun n => smooth n j) (T j) := by
    let proj : ASDDomains.JetSpace μ degree order →L[ℝ]
        Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree j.val) 2 μ :=
      PiLp.proj 2 _ j
    have hSlot : Tendsto (fun n => (coreMap (a n)).ofLp j) atTop (𝓝 (u.val.ofLp j)) :=
      (proj.continuous.tendsto u.val).comp hApproach
    apply strong_chart_of_metric_reads S hGeom (fun n => smooth n j) (T j)
      (fun n => (coreMap (a n)).ofLp j) (u.val.ofLp j) hSlot (fun n => hSmooth n j)
    intro n
    filter_upwards [hCoreRead n j] with q hq
    rw [map_sub, ← hq, hRead j q]
  have hWeak (j : Fin order) :
      CovariantWeakSobolev.WeakCovariantDerivative F g D.val b (T j.castSucc) (T j.succ) := by
    apply scalar_coefficient_distributional_limit b g D.val (fun n => smooth n j.castSucc)
      (fun n => smooth n j.succ) (T j.castSucc) (T j.succ)
    · intro n
      change CovariantWeakSobolev.WeakCovariantDerivative F g D.val b
        (AdjointHigherCovariantJets.smoothJetTensor E J g Aref D
          (a n).val.val (a n).val.property.1 j.val)
        (AdjointHigherCovariantJets.smoothJetTensor E J g Aref D
          (a n).val.val (a n).val.property.1 (j.val + 1))
      rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
      exact actual_smooth_step_is_weak S (smooth n j.castSucc) (hSmooth n j.castSucc)
    · intro q i l j
      exact (originalActualAdjointChartConnectionCoefficient_smooth S Aref D q i l j).continuousOn
    · intro q j i k
      exact (ChartLeviCivita.christoffel_smooth g q j i k).continuousOn.mono (fun _ hz => hz.1)
    · exact hLimit j.castSucc
    · exact hLimit j.succ
  have hZero :
      ∀ (q : M) (β : Fin degree → Fin 4) (l : Fin ASDDomains.coefficientDimension),
        CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) q)
          (CovariantWeakSobolev.tensorCoefficient F b (T 0) q β l) :=
    fun q β l C hC hSub => (hLimit 0 q β l C hC hSub).1
  let Wtn : CovariantWeakSobolev.WeakJetWitness (n := 4) (V := W)
      F g D.val b μ (fun _ => 1) degree order := ⟨T, hZero, hWeak, hMem⟩
  refine ⟨Wtn, hWeighted, ?_, ?_⟩
  · apply WithLp.ofLp_injective
    funext j
    apply Lp.ext
    filter_upwards [(hMem j).coeFn_toLp] with q hq
    exact hq.trans (hWeighted j q)
  · intro φ
    apply Filter.Eventually.of_forall
    intro q
    change CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (fun x => φ x • T 0 x) q = φ q • (u.val.ofLp 0) q
    rw [unweighted_tensor_readout]
    change CFCMetricReadout.originalTensorReadout (V := W) F g q b
      (φ q • T 0 q) = _
    rw [map_smul, hRead 0 q]

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
