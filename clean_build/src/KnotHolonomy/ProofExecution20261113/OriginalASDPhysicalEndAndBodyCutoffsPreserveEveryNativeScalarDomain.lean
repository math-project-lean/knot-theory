import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

universe u


private def recordNativeCutoffBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"AGY59:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  stderr.flush

run_cmd recordNativeCutoffBoundary "IMPORTS_READY"


/-- Multiplication by an ambient scalar with compatible full-axis lifts
preserves the two smooth tensor conditions and has the literal zeroth jet. -/
private theorem ambient_cutoff_tensor_smooth :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ k : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν k) lift U) →
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T →
      let Tχ : ASDAdjoint.CovariantTensor S.bundle p := fun q => w q.val • T q;
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Tχ ∧
      ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p Tχ ∧
      ∀ q : P,
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) Tχ 0 q =
          w q.val • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
            S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T 0 q := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro w hw hLift p T hT hOrbifold Tχ
  let χ : P → ℝ := fun q => w q.val
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ :=
    hw.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  refine ⟨?_, ?_, ?_⟩
  · intro q index
    have hscalar : ContDiffOn ℝ ∞ (χ ∘ (extChartAt (𝓡 4) q).symm) (extChartAt (𝓡 4) q).target :=
      (hχ.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
    apply ((hscalar.mono inter_subset_left).smul (hT q index)).congr
    intro z hz
    exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).linear ℝ hz.2).2 _ _
  · intro s
    obtain ⟨f, hf, hValues, hDeck⟩ := hOrbifold s
    obtain ⟨hLiftSmooth, hLiftDeck⟩ := hLift s
    let lift := w ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts s).chart
    refine ⟨fun z => lift z • f z, hLiftSmooth.smul hf, ?_, ?_⟩
    · intro z v
      have hvalue : lift z.val = χ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) := rfl
      simp only [smul_apply, hvalue, hValues z v, Tχ, χ, map_smul]
    · intro k z hz v
      have hdeck : lift (ASDAdjoint.deckCoordinates ν k z) = lift z := hLiftDeck k hz
      simp only [smul_apply, hdeck, hDeck k z hz v, map_smul]
  · intro q
    apply WithLp.ofLp_injective 2
    funext index
    simp only [CovariantSobolev.weightedJet, CovariantSobolev.jetAt,
      CovariantSobolev.iteratedCovariantJet, Tχ, smul_apply,
      WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply,
      CovariantSobolev.metricFiberCoefficient, map_smul, Finsupp.smul_apply,
      Finset.mul_sum, smul_eq_mul, one_mul]
    congr 1
    funext i
    ring

private theorem l2_product_norm_le_sum {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (x : PiLp 2 F) :
    ‖x‖ ≤ ∑ i, ‖x.ofLp i‖ := by
  classical
  let s := ∑ i, ‖x.ofLp i‖
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum : (∑ i, ‖x.ofLp i‖ ^ 2) ≤ s ^ 2 := by
    calc
      _ = ∑ i, ‖x.ofLp i‖ * ‖x.ofLp i‖ := by simp only [pow_two]
      _ ≤ ∑ i, ‖x.ofLp i‖ * s := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
          (norm_nonneg _)
      _ = s ^ 2 := by rw [← Finset.sum_mul, pow_two]
  have hnorm : ‖x‖ = Real.sqrt (∑ i, ‖x.ofLp i‖ ^ 2) := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal), Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two]
  rw [hnorm]
  exact Real.sqrt_le_iff.mpr ⟨hs, hsum⟩

private abbrev JetCoefficient (n : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 n


private theorem l2_slots_of_pointwise_bound {P I : Type*} [MeasurableSpace P] [Fintype I]
    (μ : Measure P) {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    (f g : ∀ i, P → E i) (hf : ∀ i, MemLp (f i) 2 μ)
    (hg : ∀ i, AEStronglyMeasurable (g i) μ)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ i p, ‖g i p‖ ≤ C * ∑ j, ‖f j p‖) :
    ∃ hgLp : ∀ i, MemLp (g i) 2 μ,
      ‖(WithLp.toLp 2 (fun i => (hgLp i).toLp (g i)) : PiLp 2 (fun i => Lp (E i) 2 μ))‖ ≤
        ((Fintype.card I : ℝ)*C*(Fintype.card I : ℝ)) *
          ‖(WithLp.toLp 2 (fun i => (hf i).toLp (f i)) : PiLp 2 (fun i => Lp (E i) 2 μ))‖ := by
  classical
  let u : PiLp 2 (fun i => Lp (E i) 2 μ) := WithLp.toLp 2 (fun i => (hf i).toLp (f i))
  let b (i : I) : Lp ℝ 2 μ := (hf i).norm.toLp (fun p => ‖f i p‖)
  have hb (i : I) : (fun x => b i x) =ᵐ[μ] (fun p => ‖f i p‖) := (hf i).norm.coeFn_toLp
  have hbNorm (i : I) : ‖b i‖ = ‖u.ofLp i‖ := by
    change ‖(hf i).norm.toLp (fun p => ‖f i p‖)‖ = ‖(hf i).toLp (f i)‖
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (hf i).aestronglyMeasurable]
  have hSum (s : Finset I) :
      (fun x => (∑ i ∈ s, b i) x) =ᵐ[μ] (fun p => ∑ i ∈ s, ‖f i p‖) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with p hp
      exact hp
    | insert i s hi hs =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (b i) (∑ j ∈ s, b j), hb i, hs] with p hp hp₁ hp₂
      exact hp.trans (congrArg₂ (· + ·) hp₁ hp₂)
  let w : Lp ℝ 2 μ := C • (∑ i, b i)
  have hw : (fun x => w x) =ᵐ[μ] (fun p => C * ∑ j, ‖f j p‖) := by
    filter_upwards [Lp.coeFn_smul C (∑ i, b i), hSum Finset.univ] with x hx hy
    change (C • (∑ i, b i) : Lp ℝ 2 μ) x = _
    rw [hx]
    change C * ((∑ i, b i) x) = _
    rw [hy]
  have hDom (i : I) : ∀ᵐ p ∂μ, ‖g i p‖ ≤ ‖w p‖ := by
    filter_upwards [hw] with p hp
    rw [hp, Real.norm_of_nonneg (mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _))]
    exact h i p
  have hMem (i : I) : MemLp (g i) 2 μ := (Lp.memLp w).of_le (hg i) (hDom i)
  let v : PiLp 2 (fun i => Lp (E i) 2 μ) := WithLp.toLp 2 (fun i => (hMem i).toLp (g i))
  have hSlot (i : I) : ‖v.ofLp i‖ ≤ ‖w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hMem i).coeFn_toLp, hDom i] with p hp hbound
    change ‖(hMem i).toLp (g i) p‖ ≤ ‖w p‖
    rwa [hp]
  have hUpper : ‖w‖ ≤ C * ((Fintype.card I : ℝ) * ‖u‖) := by
    change ‖C • (∑ i, b i)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hC]
    apply mul_le_mul_of_nonneg_left _ hC
    calc
      ‖∑ i, b i‖ ≤ ∑ i, ‖b i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : I, ‖u‖ := Finset.sum_le_sum fun i _ => (hbNorm i).le.trans (PiLp.norm_apply_le u i)
      _ = _ := by simp
  refine ⟨hMem, ?_⟩
  change ‖v‖ ≤ _ * ‖u‖
  calc
    ‖v‖ ≤ ∑ i, ‖v.ofLp i‖ := l2_product_norm_le_sum _
    _ ≤ ∑ _ : I, ‖w‖ := Finset.sum_le_sum fun i _ => hSlot i
    _ = (Fintype.card I : ℝ) * ‖w‖ := by simp
    _ ≤ (Fintype.card I : ℝ) * (C * ((Fintype.card I : ℝ) * ‖u‖)) :=
      mul_le_mul_of_nonneg_left hUpper (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Lift a scalar action on the zero jet through the injective readout,
using the norm estimates on the actual dense range. -/
private theorem extend_from_dense_zero_readout {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [AddCommGroup Z] [Module ℝ Z]
    (D : Submodule ℝ X) (hD : DenseRange D.subtypeL)
    (R : X →ₗ[ℝ] Z) (hR : Injective R) (A : Z →ₗ[ℝ] Z)
    (C : ℝ) (hC : 0 ≤ C)
    (hLift : ∀ u : D, ∃ v : X, R v = A (R u.val) ∧ ‖v‖ ≤ C * ‖u‖) :
    ∃ F : X →L[ℝ] X, ‖F‖ ≤ C ∧ ∀ u : D, R (F u.val) = A (R u.val) := by
  let f (u : D) := (hLift u).choose
  have hValue (u : D) : R (f u) = A (R u.val) := (hLift u).choose_spec.1
  let L : D →ₗ[ℝ] X :=
    { toFun := f
      map_add' := by
        intro u v
        apply hR
        simp only [hValue, Submodule.coe_add, map_add]
      map_smul' := by
        intro c u
        apply hR
        simp only [hValue, Submodule.coe_smul, map_smul, RingHom.id_apply] }
  let B := L.mkContinuous C (fun u => (hLift u).choose_spec.2)
  have hI : Isometry D.subtypeL := fun _ _ => rfl
  refine ⟨B.extend D.subtypeL, ?_, ?_⟩
  · have hExt := B.opNorm_extend_le (N := 1) hD (fun u => by simp)
    exact (by simpa only [NNReal.coe_one, one_mul] using hExt :
      ‖B.extend D.subtypeL‖ ≤ ‖B‖).trans (LinearMap.mkContinuous_norm_le L hC _)
  · intro u
    change R (B.extend D.subtypeL (D.subtypeL u)) = _
    rw [B.extend_eq hD hI.isUniformInducing]
    exact hValue u

private theorem bounded_scalar_zero_readout {P F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure P) (φ : P → ℝ)
    (hφ : AEStronglyMeasurable φ μ) (hBound : ∀ p, ‖φ p‖ ≤ 1) :
    ∃ M : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ,
      ∀ u, (fun p => M u p) =ᵐ[μ] (fun p => φ p • u p) := by
  have hMem (u : Lp F 2 μ) : MemLp (fun p => φ p • u p) 2 μ := by
    refine (Lp.memLp u).of_le (hφ.smul (Lp.memLp u).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun p => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hBound p) (norm_nonneg _)).trans_eq (one_mul _))
  let A (u : Lp F 2 μ) := (hMem u).toLp (fun p => φ p • u p)
  have hA (u : Lp F 2 μ) : (fun p => A u p) =ᵐ[μ] (fun p => φ p • u p) := (hMem u).coeFn_toLp
  let M : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := A
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hA (u+v), hA u, hA v, Lp.coeFn_add u v, Lp.coeFn_add (A u) (A v)]
          with p hAdd hu hv hUV hAUV
        change A (u+v) p = (A u + A v) p
        rw [hAdd,hAUV]
        change φ p • (u+v) p = A u p + A v p
        have hUV' : (u+v) p = u p + v p := hUV
        rw [hUV',hu,hv,smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [hA (c • u), hA u, Lp.coeFn_smul c u, Lp.coeFn_smul c (A u)]
          with p hMul hu hCU hACU
        change A (c • u) p = (c • A u) p
        rw [hMul,hCU,hACU]
        change φ p • (c • u p) = c • A u p
        rw [hu]
        exact smul_comm _ _ _ }
  exact ⟨M, hA⟩

/-- Restrict the injective zero jet readout to the given native submodule. -/
private theorem native_zero_projection_injective :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  S.GeometryConditions →
  ∀ (k : ℕ) (X : Submodule ℝ (ASDDomains.JetSpace μ 0 k)),
    (X : Set (ASDDomains.JetSpace μ 0 k)) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k →
    Function.Injective (fun x : X => x.val (0 : Fin (k+1))) := by
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g μ Aref Dref hGeom k X hX x y he
  let x' : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k := ⟨x.val, hX ▸ x.property⟩
  let y' : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k := ⟨y.val, hX ▸ y.property⟩
  have hy : ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 k x' =
      ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 k y' := he
  have hEqual : x' = y' :=
    AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref Dref 0 k hGeom.volume hy
  have hVal : x'.val = y'.val := congrArg
    (fun z : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k => z.val) hEqual
  exact Subtype.ext hVal

/-- Extend the same scalar multiplication to a native Sobolev jet domain.
Its value on every original core tensor is kept explicitly. -/
private theorem extend_native_cutoff_from_jet_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ (w : M → ℝ) (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w),
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
    (∀ x : M, ‖w x‖ ≤ 1) →
    let φ := fun q : P => w q.val;
    let _hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ :=
      hw.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen));
    ∀ (k : ℕ) (C : ℝ), 0 ≤ C →
    (∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
      let product : ASDAdjoint.CovariantTensor E 0 := fun q => φ q • T q;
      let inputJet := fun j => CovariantSobolev.weightedJet ad g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) T j;
      let outputJet := fun j => CovariantSobolev.weightedJet ad g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) product j;
      ∀ (i : Fin (k+1)) q, ‖outputJet i.val q‖ ≤ C * ∑ j : Fin (k+1), ‖inputJet j.val q‖) →
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
    let Jet := ASDDomains.JetSpace μ 0 k;
    let j := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
    ∀ (X : Submodule ℝ Jet), (X : Set Jet) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k →
    ∃ Mₖ : X →L[ℝ] X, ∀ (a : Core) (x : X), x.val = j a →
      (∃ a' : Core, a'.val.val = (fun q : P => w q.val • a.val.val q) ∧ (Mₖ x).val = j a') ∧
      (fun q : P => (Mₖ x).val (0 : Fin (k+1)) q) =ᵐ[μ]
        (fun q => w q.val • (x.val (0 : Fin (k+1))) q) := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J g μ Aref Dref ad Adj Tan AdjMap TanMap hGeom hAdj hTan w hw hLift hSize φ hφ
    k C hC hPt Core Jet j X hX
  classical
  have : IsClosed (X : Set Jet) := by
    rw [hX]
    exact isClosed_closure
  let _ : CompleteSpace X := IsClosed.completeSpace_coe
  let ofCore (a : Core) : X := ⟨j a, by
    change j a ∈ (X : Set Jet)
    rw [hX]
    exact subset_closure ⟨a,rfl⟩⟩
  let D : Submodule ℝ X := (AdjointCoreSubspace.coreJetSubmodule E J S.atlas g μ Aref Dref 0 k).comap X.subtype
  have hD (x : X) : x ∈ D ↔ ∃ a : Core, j a = x.val := by
    change x.val ∈ (AdjointCoreSubspace.coreJetSubmodule E J S.atlas g μ Aref Dref 0 k : Set Jet) ↔ _
    rw [AdjointCoreSubspace.coreJetSubmodule_carrier]
    rfl
  have hDenseCore : DenseRange ofCore := by
    intro x
    rw [closure_subtype]
    have he : Subtype.val '' range ofCore = range j := by
      ext z
      constructor
      · rintro ⟨q,⟨a,rfl⟩,h⟩
        exact ⟨a,h⟩
      · rintro ⟨a,rfl⟩
        exact ⟨ofCore a,⟨a,rfl⟩,rfl⟩
    rw [he]
    change x.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k
    rw [← hX]
    exact x.property
  have hDense : DenseRange D.subtypeL := hDenseCore.mono (by
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨ofCore a, (hD _).2 ⟨a,rfl⟩⟩,rfl⟩)
  let L (i : Fin (k+1)) : Type _ := Lp (JetCoefficient i.val) 2 μ
  let R : X →ₗ[ℝ] L 0 := (PiLp.proj (𝕜 := ℝ) 2 L 0).toLinearMap.comp X.subtype
  have hR : Injective R := native_zero_projection_injective S hGeom k X hX
  obtain ⟨A₀,hA₀⟩ := bounded_scalar_zero_readout (F := JetCoefficient 0) (μ : Measure P) φ
    hφ.continuous.measurable.aestronglyMeasurable (fun q => hSize q.val)
  let N : ℝ := Fintype.card (Fin (k+1))
  let B₀ : ℝ := N*C*N
  have hb0 : 0 ≤ B₀ := by dsimp [B₀,N]; positivity
  have hCore (a : Core) : ∃ a' : Core,
      a'.val.val = (fun q : P => w q.val • a.val.val q) ∧
      R (ofCore a') = A₀ (R (ofCore a)) ∧ ‖ofCore a'‖ ≤ B₀ * ‖ofCore a‖ := by
    let T := a.val.val
    let Tφ : ASDAdjoint.CovariantTensor E 0 := fun q => φ q • T q
    obtain ⟨hSmooth,hOrb,hZero⟩ := ambient_cutoff_tensor_smooth S w hw hLift 0 T a.val.property.1 a.property
    let u (i : Fin (k+1)) := CovariantSobolev.weightedJet ad g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) T i.val
    let v (i : Fin (k+1)) := CovariantSobolev.weightedJet ad g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) Tφ i.val
    have hu (i : Fin (k+1)) : MemLp (u i) 2 μ := a.val.property.2 i
    have hv (i : Fin (k+1)) : AEStronglyMeasurable (v i) μ := by
      let _ : MeasurableSpace (JetCoefficient i.val) := borel _
      let _ : BorelSpace (JetCoefficient i.val) := ⟨rfl⟩
      have hMeas : @Measurable P (JetCoefficient i.val) (borel P) (borel _) (v i) :=
        OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
          S hAdj hTan 0 Tφ hSmooth (fun _ => 1) measurable_const i.val
      exact hMeas.aestronglyMeasurable
    obtain ⟨hvLp,hNorm⟩ := l2_slots_of_pointwise_bound (I := Fin (k+1))
      (E := fun i => JetCoefficient i.val) (μ : Measure P) u v hu hv C hC
      (fun i p => hPt T a.val.property.1 a.property i p)
    let a' : Core := ⟨⟨Tφ,hSmooth,hvLp⟩,hOrb⟩
    refine ⟨a',rfl,?_,hNorm⟩
    let u₀ : P → JetCoefficient 0 := u 0
    let v₀ : P → JetCoefficient 0 := v 0
    have hu₀ : MemLp u₀ 2 μ := hu 0
    have hv₀ : MemLp v₀ 2 μ := hvLp 0
    let uLp : Lp (JetCoefficient 0) 2 μ := hu₀.toLp u₀
    let vLp : Lp (JetCoefficient 0) 2 μ := hv₀.toLp v₀
    change vLp = A₀ uLp
    apply Lp.ext
    filter_upwards [hv₀.coeFn_toLp, hu₀.coeFn_toLp, hA₀ uLp] with q hq hq₀ hA
    have hWeight : v₀ q = φ q • u₀ q := hZero q
    exact hq.trans (hWeight.trans ((congrArg (fun z : JetCoefficient 0 => φ q • z) hq₀.symm).trans hA.symm))
  have hBound (u : D) : ∃ v : X, R v = A₀ (R u.val) ∧ ‖v‖ ≤ B₀ * ‖u‖ := by
    obtain ⟨a,ha⟩ := (hD u.val).1 u.property
    obtain ⟨a',_,hRead,hNorm⟩ := hCore a
    have he : ofCore a = u.val := Subtype.ext ha
    refine ⟨ofCore a', ?_, ?_⟩
    · rw [← he]
      exact hRead
    · change ‖ofCore a'‖ ≤ B₀ * ‖u.val‖
      rw [← he]
      exact hNorm
  obtain ⟨Cut,_,hCut⟩ := extend_from_dense_zero_readout D hDense R hR A₀ B₀ hb0 hBound
  refine ⟨Cut, ?_⟩
  intro a x hx
  have he : x = ofCore a := Subtype.ext hx
  subst x
  let c : D := ⟨ofCore a,(hD _).2 ⟨a,rfl⟩⟩
  have hRead : R (Cut (ofCore a)) = A₀ (R (ofCore a)) := hCut c
  obtain ⟨a',ha',hRead',_⟩ := hCore a
  have hExact : Cut (ofCore a) = ofCore a' := hR (hRead.trans hRead'.symm)
  refine ⟨⟨a',ha',congrArg Subtype.val hExact⟩, ?_⟩
  change (fun q => R (Cut (ofCore a)) q) =ᵐ[μ] (fun q => φ q • R (ofCore a) q)
  have hReadAE : (fun q : P => R (Cut (ofCore a)) q) =ᵐ[μ]
      (fun q => A₀ (R (ofCore a)) q) :=
    Filter.Eventually.of_forall (fun q => congrArg (fun z : L 0 => z q) hRead)
  exact hReadAE.trans (hA₀ _)


/-- Assemble the exact square partition on the original closed domain
from the finite pointwise bounds of the three original cutoff products. -/
private theorem assemble_native_square_cutoffs :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  ∀ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
  let W : Option Bool → M → ℝ
    | none => bodyWeight
    | some e => endWeight e;
  (∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (W i)) →
  (∀ i (x : M), ‖W i x‖ ≤ 1) →
  (∀ i (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart;
    let U := ASDGeometry.uniformizingSource G ν C;
    let lift := W i ∘ ASDGeometry.uniformizingMap G ν C;
    ContDiffOn ℝ ∞ lift U ∧
      ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
  (∀ e (z : UnitS3 × Completion.PositiveTime), endWeight e (em e z) = χ z.2.val) →
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) →
  (∀ x : M, bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) →
  tsupport bodyWeight ⊆ {x : M | height x ≤ 3} →
  (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) →
  (∀ (i : Option Bool) (k : ℕ), ∃ C ≥ (0 : ℝ),
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
      let product : ASDAdjoint.CovariantTensor E 0 := fun q => W i q.val • T q;
      let inputJet := fun j => CovariantSobolev.weightedJet ad g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) T j;
      let outputJet := fun j => CovariantSobolev.weightedJet ad g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) product j;
      ∀ (j : Fin (k+1)) q, ‖outputJet j.val q‖ ≤ C * ∑ l : Fin (k+1), ‖inputJet l.val q‖) →
    ∀ (k : ℕ) (X : Submodule ℝ (Jet k)),
      (X : Set (Jet k)) = Native k →
      ∃ (endCut : Bool → X →L[ℝ] X) (bodyCut : X →L[ℝ] X) (C : ℝ),
        0 < C ∧ (∀ e, ‖endCut e‖ ≤ C) ∧ ‖bodyCut‖ ≤ C ∧
        let endSq := fun e => (endCut e).comp (endCut e);
        let bodySq := bodyCut.comp bodyCut;
        bodySq + endSq false + endSq true = ContinuousLinearMap.id ℝ X ∧
        (∀ e, ‖endSq e‖ ≤ C * C) ∧ ‖bodySq‖ ≤ C * C ∧
        ∀ (inputCore : Core k) (x : X), x.val = coreJet k inputCore →
          (∀ e, ∃ (aFirst aSecond : Core k),
            aFirst.val.val = (fun p : P => endWeight e p.val • inputCore.val.val p) ∧
            aSecond.val.val = (fun p : P => (endWeight e p.val)^2 • inputCore.val.val p) ∧
            (endCut e x).val = coreJet k aFirst ∧
            (endSq e x).val = coreJet k aSecond ∧
            (∀ p : P, p.val ∉ actualFarAmbient disk e 2 →
              aFirst.val.val p = 0 ∧ aSecond.val.val p = 0) ∧
            (∀ (z : UnitS3 × Completion.PositiveTime) (p : P),
              p.val = em e z → 3 ≤ z.2.val →
              aFirst.val.val p = inputCore.val.val p ∧ aSecond.val.val p = inputCore.val.val p)) ∧
          ∃ (aFirst aSecond : Core k),
            aFirst.val.val = (fun p : P => bodyWeight p.val • inputCore.val.val p) ∧
            aSecond.val.val = (fun p : P => (bodyWeight p.val)^2 • inputCore.val.val p) ∧
            (bodyCut x).val = coreJet k aFirst ∧
            (bodySq x).val = coreJet k aSecond ∧
            ∀ p : P, 3 < height p.val → aFirst.val.val p = 0 ∧ aSecond.val.val p = 0 := by
  intro K disk ν omega S G P V M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom Adj Tan AdjMap TanMap adjPreferred tanFixed
    hAdj hTan μ Core Native Jet coreJet em height angle χ ζ
  classical
  intro endWeight bodyWeight W hw hWBound hLift hAtEnd hHigh hSquares hBodySupp hEndSupp
    hPointwise k X hX
  choose bound hBound hPt using hPointwise
  have hOps (i : Option Bool) :=
    extend_native_cutoff_from_jet_bound S hGeom hAdj hTan (W i) (hw i) (hLift i)
      (hWBound i) k (bound i k) (hBound i k) (hPt i k) X hX
  choose cut hCut using hOps
  let bodyCut := cut none
  let endCut (e : Bool) := cut (some e)
  let C := 1 + ‖bodyCut‖ + ‖endCut false‖ + ‖endCut true‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hbC : ‖bodyCut‖ ≤ C := by dsimp [C]; linarith only [norm_nonneg (endCut false), norm_nonneg (endCut true)]
  have heC (e : Bool) : ‖endCut e‖ ≤ C := by
    cases e
    · dsimp [C]
      linarith only [norm_nonneg bodyCut,norm_nonneg (endCut true)]
    · dsimp [C]
      linarith only [norm_nonneg bodyCut,norm_nonneg (endCut false)]
  let bodySq := bodyCut.comp bodyCut
  let endSq (e : Bool) := (endCut e).comp (endCut e)
  have hbSq : ‖bodySq‖ ≤ C*C :=
    (bodyCut.opNorm_comp_le _).trans (mul_le_mul hbC hbC (norm_nonneg bodyCut) hC.le)
  have heSq (e : Bool) : ‖endSq e‖ ≤ C*C :=
    ((endCut e).opNorm_comp_le _).trans (mul_le_mul (heC e) (heC e) (norm_nonneg (endCut e)) hC.le)
  let n₀ : Fin (k+1) := 0
  have hTwice (i : Option Bool) (a : Core k) (x : X) (hx : x.val = coreJet k a) :
      ∃ aFirst aSecond : Core k,
        aFirst.val.val = (fun q : P => W i q.val • a.val.val q) ∧
        aSecond.val.val = (fun q : P => (W i q.val)^2 • a.val.val q) ∧
        (cut i x).val = coreJet k aFirst ∧
        ((cut i).comp (cut i) x).val = coreJet k aSecond ∧
        (fun q : P => ((cut i).comp (cut i) x).val n₀ q) =ᵐ[μ]
          (fun q => (W i q.val)^2 • x.val n₀ q) := by
    obtain ⟨⟨aFirst,hf,hfJ⟩,hfZ⟩ := hCut i a x hx
    obtain ⟨⟨aSecond,hs,hsJ⟩,hsZ⟩ := hCut i aFirst (cut i x) hfJ
    refine ⟨aFirst,aSecond,hf,?_,hfJ,hsJ,?_⟩
    · rw [hs,hf]
      funext q
      rw [pow_two,smul_smul]
    · filter_upwards [hsZ,hfZ] with q hq hq'
      change (cut i (cut i x)).val n₀ q = (W i q.val)^2 • x.val n₀ q
      rw [hq,hq',pow_two,smul_smul]
  let inCore (a : Core k) : X := ⟨coreJet k a,by
    change coreJet k a ∈ (X : Set (Jet k))
    rw [hX]
    exact subset_closure ⟨a,rfl⟩⟩
  have hDense : DenseRange inCore := by
    intro x
    rw [closure_subtype]
    have hImage : Subtype.val '' range inCore = range (coreJet k) := by
      ext z
      constructor
      · rintro ⟨x,⟨a,rfl⟩,h⟩
        exact ⟨a,h⟩
      · rintro ⟨a,rfl⟩
        exact ⟨inCore a,⟨a,rfl⟩,rfl⟩
    rw [hImage]
    change x.val ∈ Native k
    rw [← hX]
    exact x.property
  have hIdentity : bodySq + endSq false + endSq true = ContinuousLinearMap.id ℝ X := by
    apply ContinuousLinearMap.ext
    intro x
    change (bodySq + endSq false + endSq true) x = x
    refine hDense.induction_on x
      (isClosed_eq (bodySq + endSq false + endSq true).continuous continuous_id) ?_
    intro a
    let u := inCore a
    obtain ⟨_,_,_,_,_,_,h0⟩ := hTwice none a u rfl
    obtain ⟨_,_,_,_,_,_,hR⟩ := hTwice (some false) a u rfl
    obtain ⟨_,_,_,_,_,_,hC'⟩ := hTwice (some true) a u rfl
    apply (native_zero_projection_injective S hGeom k X hX)
    let y := (bodySq u).val n₀
    let yr := (endSq false u).val n₀
    let yc := (endSq true u).val n₀
    change y+yr+yc = u.val n₀
    apply Lp.ext
    filter_upwards [h0,hR,hC',Lp.coeFn_add (y+yr) yc,Lp.coeFn_add y yr] with q hq0 hqR hqC hAdd hAdd'
    have h0' : y q = (bodyWeight q.val)^2 • u.val n₀ q := hq0
    have hr' : yr q = (endWeight false q.val)^2 • u.val n₀ q := hqR
    have hc' : yc q = (endWeight true q.val)^2 • u.val n₀ q := hqC
    calc
      (y+yr+yc) q = (y+yr) q + yc q := hAdd
      _ = y q + yr q + yc q := congrArg (fun t => t + yc q) hAdd'
      _ = (bodyWeight q.val)^2 • u.val n₀ q +
          (endWeight false q.val)^2 • u.val n₀ q + (endWeight true q.val)^2 • u.val n₀ q :=
        congrArg₂ (· + ·) (congrArg₂ (· + ·) h0' hr') hc'
      _ = u.val n₀ q := by rw [← add_smul, ← add_smul, hSquares q.val, one_smul]

  refine ⟨endCut,bodyCut,C,hC,heC,hbC,hIdentity,heSq,hbSq,?_⟩
  intro a x hx
  constructor
  · intro e
    obtain ⟨aFirst,aSecond,hFirst,hSecond,hFirstJet,hSecondJet,_⟩ := hTwice (some e) a x hx
    refine ⟨aFirst,aSecond,hFirst,hSecond,hFirstJet,hSecondJet,?_,?_⟩
    · intro q hq
      have hz : endWeight e q.val = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht => hq (hEndSupp e ht))
      rw [hFirst,hSecond]
      simp only [W,hz,zero_smul,zero_pow (by decide : 2 ≠ 0),and_self]
    · intro z q hq ht
      have hOne : endWeight e q.val = 1 := by rw [hq,hAtEnd e z,(hHigh z.2.val ht).1]
      rw [hFirst,hSecond]
      simp only [W,hOne,one_pow,one_smul,and_self]
  · obtain ⟨aFirst,aSecond,hFirst,hSecond,hFirstJet,hSecondJet,_⟩ := hTwice none a x hx
    refine ⟨aFirst,aSecond,hFirst,hSecond,hFirstJet,hSecondJet,?_⟩
    intro q hq
    have hz : bodyWeight q.val = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => (not_le_of_gt hq) (hBodySupp ht))
    rw [hFirst,hSecond]
    simp only [W,hz,zero_smul,zero_pow (by decide : 2 ≠ 0),and_self]

/-- Ordered coordinate directional derivatives keep the given slot order. -/
private def wordDerivative {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : V → F) : List V → V → F
  | [] => f
  | d :: ds => fun x => fderiv ℝ (wordDerivative f ds) x d

private theorem wordDerivative_smooth {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set V} (hU : IsOpen U)
    (f : V → F) (hf : ContDiffOn ℝ ∞ f U) (dirs : List V) :
    ContDiffOn ℝ ∞ (wordDerivative f dirs) U := by
  induction dirs with
  | nil => exact hf
  | cons d ds ih =>
      have hs : ContDiffOn ℝ ∞ (fderiv ℝ (wordDerivative f ds)) U :=
        ih.fderiv_of_isOpen hU (by simp)
      exact hs.clm_apply contDiffOn_const

/-- Each occurrence of a direction is sent to exactly one factor. -/
private def orderedLeibnizWords {V : Type*} : List V → List (List V × List V)
  | [] => [([], [])]
  | d :: ds => (orderedLeibnizWords ds).flatMap
      (fun (left, right) => [(d :: left, right), (left, d :: right)])

private theorem differentiableAt_listSum {V F I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : I → V → F} (s : List I) (x : V)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => (s.map (fun i => f i y)).sum) x := by
  induction s with
  | nil => exact differentiableAt_const _
  | cons i s ih =>
      change DifferentiableAt ℝ (f i + fun y => (s.map (fun j => f j y)).sum) x
      exact (hf i List.mem_cons_self).add (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)))

private theorem wordDerivative_sum_step {V F I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : I → V → F} (s : List I) (x d : V)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    fderiv ℝ (fun y => (s.map (fun i => f i y)).sum) x d =
      (s.map (fun i => fderiv ℝ (f i) x d)).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
      have hi := (hf i List.mem_cons_self).hasFDerivAt
      have hS := differentiableAt_listSum (f := f) s x
        (fun j hj => hf j (List.mem_cons_of_mem _ hj))
      change fderiv ℝ (f i + fun y => (s.map (fun j => f j y)).sum) x d =
        fderiv ℝ (f i) x d + (s.map (fun j => fderiv ℝ (f j) x d)).sum
      rw [(hi.add hS.hasFDerivAt).fderiv]
      change fderiv ℝ (f i) x d +
          fderiv ℝ (fun y => (s.map (fun j => f j y)).sum) x d = _
      rw [ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))]

private theorem sum_flatMap_pairs {A F : Type*} [AddMonoid F]
    (s : List A) (a b : A → F) :
    (s.flatMap (fun i => [a i, b i])).sum = (s.map (fun i => a i + b i)).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
      simp [List.flatMap_cons, ih, add_assoc]

/-- Leibniz expansion of a scalar product at every ordered coordinate jet. -/
private theorem wordDerivative_smul {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set V} (hU : IsOpen U)
    (φ : V → ℝ) (f : V → F) (hφ : ContDiffOn ℝ ∞ φ U) (hf : ContDiffOn ℝ ∞ f U)
    (dirs : List V) (x : V) (hx : x ∈ U) :
    wordDerivative (fun y => φ y • f y) dirs x =
      ((orderedLeibnizWords dirs).map (fun (l, r) => wordDerivative φ l x • wordDerivative f r x)).sum := by
  induction dirs generalizing x with
  | nil => simp [wordDerivative, orderedLeibnizWords]
  | cons d ds ih =>
      let s := orderedLeibnizWords ds
      let a (w : List V × List V) := wordDerivative φ w.1
      let b (w : List V × List V) := wordDerivative f w.2
      let c (w : List V × List V) (y : V) := a w y • b w y
      have hEq : wordDerivative (fun y => φ y • f y) ds =ᶠ[𝓝 x]
          (fun y => (s.map (fun w => c w y)).sum) :=
        (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono (fun y hy => ih y hy)
      have hA (w : List V × List V) : DifferentiableAt ℝ (a w) x :=
        ((wordDerivative_smooth hU φ hφ w.1).differentiableOn (by simp) x hx).differentiableAt
          (hU.mem_nhds hx)
      have hB (w : List V × List V) : DifferentiableAt ℝ (b w) x :=
        ((wordDerivative_smooth hU f hf w.2).differentiableOn (by simp) x hx).differentiableAt
          (hU.mem_nhds hx)
      change fderiv ℝ (wordDerivative (fun y => φ y • f y) ds) x d = _
      rw [hEq.fderiv_eq, wordDerivative_sum_step (f := c) s x d (fun w _ => (hA w).smul (hB w))]
      have hTerm (w : List V × List V) :
          fderiv ℝ (c w) x d =
            wordDerivative φ (d :: w.1) x • wordDerivative f w.2 x +
            wordDerivative φ w.1 x • wordDerivative f (d :: w.2) x := by
        have h := congrArg (fun L : V →L[ℝ] F => L d)
          ((hA w).hasFDerivAt.smul (hB w).hasFDerivAt).fderiv
        change (fderiv ℝ (a w • b w) x) d =
          (fderiv ℝ (a w) x) d • b w x + a w x • (fderiv ℝ (b w) x) d
        simpa [add_comm] using h
      simp only [hTerm, orderedLeibnizWords, List.map_flatMap, List.map_cons, List.map_nil]
      exact (sum_flatMap_pairs s _ _).symm

private theorem wordDerivative_foldr {V F I : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (dir : I → V) (word : List I) :
    wordDerivative f (word.map dir) =
      word.foldr (fun i g x => fderiv ℝ g x (dir i)) f := by
  induction word with
  | nil => rfl
  | cons i s ih => simp only [List.map_cons, wordDerivative, List.foldr_cons, ih]

private theorem wordDerivative_clm {V F H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set V} (hU : IsOpen U) (L : F →L[ℝ] H) (f : V → F)
    (hf : ContDiffOn ℝ ∞ f U) (word : List V) (x : V) (hx : x ∈ U) :
    wordDerivative (L ∘ f) word x = L (wordDerivative f word x) := by
  induction word generalizing x with
  | nil => rfl
  | cons d s ih =>
      have hEq : wordDerivative (L ∘ f) s =ᶠ[𝓝 x] L ∘ wordDerivative f s :=
        (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono (fun y hy => ih y hy)
      have hd := ((wordDerivative_smooth hU f hf s).differentiableOn (by simp) x hx).differentiableAt
        (hU.mem_nhds hx)
      change fderiv ℝ (wordDerivative (L ∘ f) s) x d = L (fderiv ℝ (wordDerivative f s) x d)
      rw [hEq.fderiv_eq, (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
      rfl

private theorem fixedDirections_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : ℕ → Type*) [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
    (d d' : ℕ → V) (f : V → W 0) (n : ℕ) (h : ∀ j < n, d j = d' j) :
    originalFixedDirectionalIterate W V d f n = originalFixedDirectionalIterate W V d' f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [originalFixedDirectionalIterate, h n (Nat.lt_succ_self _),
        ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))]

/-- The existing fixed-direction recursion runs from the innermost slot
to the outermost. This packages the same ordered word for that API. -/
private theorem exists_fixedDirections {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : ℕ → Type*) [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
    (word : List V) : ∃ dirs : ℕ → V, ∀ f : V → W 0,
      originalFixedDirectionalIterate W V dirs f word.length = wordDerivative f word := by
  induction word with
  | nil => exact ⟨fun _ => 0, fun _ => rfl⟩
  | cons d s ih =>
      obtain ⟨dirs, hDirs⟩ := ih
      let d' (n : ℕ) := if n = s.length then d else dirs n
      refine ⟨d', ?_⟩
      intro f
      have hBefore := fixedDirections_congr W d' dirs f s.length (fun j hj => by
        simp only [d', ite_eq_right (Nat.ne_of_lt hj)])
      have hLast : d' s.length = d := by simp [d']
      simp only [List.length_cons, originalFixedDirectionalIterate, hBefore, hDirs,
        hLast, wordDerivative]

private theorem nonnegPrefixSum_le {k m : ℕ} (h : m ≤ k) (v : ℕ → ℝ)
    (hv : ∀ n, 0 ≤ v n) :
    (∑ i : Fin (m+1), v i.val) ≤ (m+1 : ℝ) * ∑ i : Fin (k+1), v i.val := by
  calc
    _ ≤ ∑ _ : Fin (m+1), ∑ i : Fin (k+1), v i.val := by
      apply Finset.sum_le_sum
      intro i _
      let j : Fin (k+1) := ⟨i.val, i.isLt.trans_le (Nat.succ_le_succ h)⟩
      exact Finset.single_le_sum (f := fun j : Fin (k+1) => v j.val)
        (fun l _ => hv l.val) (Finset.mem_univ j)
    _ = _ := by simp [Nat.cast_add]

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 95000
set_option linter.unusedTactic false

run_cmd recordNativeCutoffBoundary "COVER_START"

private theorem positive_linear_bound {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : F →L[ℝ] H) : ∃ B > 0, ∀ x, ‖A x‖ ≤ B * ‖x‖ := A.bound

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace

/-- A compact full uniformizing chart bounds every slot of the cutoff jet
by the same original native jet prefix, uniformly in the input core. -/
private theorem full_cover_cutoff_jet_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (w : M → ℝ) (_hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w),
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
  ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := ASDAdjoint.coverPoint ν C.chart;
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ U → ∀ k : ℕ,
    ∃ B ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
      let Tφ : ASDAdjoint.CovariantTensor E 0 := fun q => w q.val • T q;
      let JetNorm := fun (T : ASDAdjoint.CovariantTensor E 0) n q =>
        ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) T n q‖;
      ∀ (z : Z), z.val ∈ Q → ∀ j : Fin (k+1),
        JetNorm Tφ j.val (pc z) ≤ B * ∑ l : Fin (k+1), JetNorm T l.val (pc z) := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom w hw hLift s C U Z pc Q hQ hQU k
  classical
  run_tac liftM (recordNativeCutoffBoundary "COVER_CONTEXT")
  let ψ := w ∘ ASDGeometry.uniformizingMap G ν C.chart
  have hψ : ContDiffOn ℝ ∞ ψ U := (hLift s).1
  let dir (i : Fin 4) := EuclideanSpace.single i (1 : ℝ)
  let word (n : ℕ) (i : Fin n → Fin 4) := (List.ofFn i).map dir
  have hWord (j : Fin (k+1)) (i : Fin j.val → Fin 4) :
      ∃ dirs : ℕ → Model 4, ∀ f : Model 4 → OriginalCoverJetSpace 0 0,
        originalFixedDirectionalIterate (OriginalCoverJetSpace 0) (Model 4) dirs f j.val =
          wordDerivative f (word j.val i) := by
    simpa only [word, List.length_map, List.length_ofFn] using
      exists_fixedDirections (OriginalCoverJetSpace 0) (word j.val i)
  run_tac liftM (recordNativeCutoffBoundary "COVER_WORDS")
  choose dirs hDirs using hWord
  have hLower (j : Fin (k+1)) (i : Fin j.val → Fin 4) :=
    same_original_raw_cover_mixed_derivative_bound_by_native_CFC_jets
      S hGeom s 0 (dirs j i) ψ hψ j.val Q hQ hQU
  run_tac liftM (recordNativeCutoffBoundary "COVER_REVERSE")
  choose B hB hLowerValue using hLower
  obtain ⟨Bc,gc,coord,hBc,hMetric,hCoord,hAll⟩ :=
    OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators.the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations
      S hGeom s
  have hUpper (j : Fin (k+1)) := hAll 0 j.val
  choose coefficient hCoeffSmooth hCoeffValue hCoeffBound using hUpper
  have hCompact (j : Fin (k+1)) := hCoeffBound j Q hQ hQU
  run_tac liftM (recordNativeCutoffBoundary "COVER_FORWARD")
  choose D hD hCompactCoeff hUpperValue using hCompact
  let L : OriginalCoverTensorSpace 0 →L[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0) :=
    (coord 0).toContinuousLinearMap
  run_tac liftM (recordNativeCutoffBoundary "COVER_COORDINATE_NORM")
  obtain ⟨Lbound, hLbound, hL⟩ := positive_linear_bound
    (F := OriginalCoverTensorSpace 0)
    (H := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 0)) L
  let A : ℝ := ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, B j i
  have hA : 0 ≤ A :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg fun i _ => (hB j i).le)
  have hBA (j : Fin (k+1)) (i : Fin j.val → Fin 4) : B j i ≤ A :=
    (Finset.single_le_sum (fun i _ => (hB j i).le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l : Fin (k+1) => ∑ i : Fin l.val → Fin 4, B l i)
        (fun l _ => Finset.sum_nonneg fun i _ => (hB l i).le) (Finset.mem_univ j))
  let count (m : ℕ) : ℝ := ∑ l : Fin (m+1), (Fintype.card (Fin l.val → Fin 4) : ℝ)
  have hCount (m : ℕ) : 0 ≤ count m :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let E₀ : ℝ := ∑ j : Fin (k+1), D j * count j.val
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun j _ => mul_nonneg (hD j).le (hCount j.val))
  let C₀ : ℝ := Lbound * (A * (k+1))
  have hC₀ : 0 ≤ C₀ := mul_nonneg hLbound.le (mul_nonneg hA (by positivity))
  refine ⟨E₀ * C₀, mul_nonneg hE₀ hC₀, ?_⟩
  run_tac liftM (recordNativeCutoffBoundary "COVER_CONSTANTS")
  intro T hT hOrb Tφ JetNorm z hz j
  obtain ⟨θ,hθ,hθread,_⟩ := hOrb s
  let θφ : Model 4 → OriginalCoverTensorSpace 0 := fun x => ψ x • θ x
  have hθφ : ContDiffOn ℝ ∞ θφ U := hψ.smul hθ
  obtain ⟨hSmooth,_,_⟩ := ambient_cutoff_tensor_smooth S w hw hLift 0 T hT hOrb
  have hθφread (y : Z) (v : Fin 0 → Model 4) :
      θφ y.val v = C.fiberIsometry y
        (Tφ (pc y) (fun i => ASDAdjoint.coverTangent ν C.chart y (v i))) := by
    change ψ y.val • θ y.val v = _
    rw [hθread]
    change w (pc y).val • C.fiberIsometry y
      (T (pc y) (fun i => ASDAdjoint.coverTangent ν C.chart y (v i))) = _
    simp only [Tφ, smul_apply, map_smul]
  let q := pc z
  let R : ℝ := ∑ l : Fin (k+1), JetNorm T l.val q
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hRead (n : ℕ) :
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
          ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT n q) =
        CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) T n q := by
    symm
    simpa only [one_smul] using
      (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T n q
        (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT n q)
        (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT n q).symm)
  run_tac liftM (recordNativeCutoffBoundary "COVER_GERM_READ")
  have hOrd (l : Fin (k+1)) (i : Fin l.val → Fin 4) :
      ‖wordDerivative (coord 0 ∘ θφ) (word l.val i) z.val‖ ≤ C₀ * R := by
    have hReadBound := hLowerValue l i T hT θ hθ hθread z hz
    have hDeriv :
        wordDerivative (coord 0 ∘ θφ) (word l.val i) z.val =
          L (wordDerivative θφ (word l.val i) z.val) :=
      wordDerivative_clm C.uniformizing_open L θφ hθφ _ z.val (hQU hz)
    have hPhysicalBound :
        ‖originalFixedDirectionalIterate (OriginalCoverJetSpace 0) (Model 4) (dirs l i) θφ l.val z.val‖ ≤
          B l i * ∑ n : Fin (l.val+1), JetNorm T n.val q := by
      refine hReadBound.trans_eq (congrArg (fun x : ℝ => B l i * x) ?_)
      refine Finset.sum_congr rfl (fun n _ => ?_)
      exact congrArg norm (hRead n.val)
    have hpref := nonnegPrefixSum_le (Nat.le_of_lt_succ l.isLt)
      (fun n => JetNorm T n q) (fun _ => norm_nonneg _)
    have hm : (l.val+1 : ℝ) ≤ (k+1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ l.isLt)
    have hUnmapped : ‖wordDerivative θφ (word l.val i) z.val‖ ≤ (A * (k+1)) * R := by
      have hFixed :
          originalFixedDirectionalIterate (OriginalCoverJetSpace 0) (Model 4) (dirs l i) θφ l.val z.val =
            wordDerivative θφ (word l.val i) z.val := congrFun (hDirs l i θφ) z.val
      calc
        _ = _ := congrArg norm hFixed.symm
        _ ≤ B l i * ∑ a : Fin (l.val+1), JetNorm T a.val q := hPhysicalBound
        _ ≤ A * ((k+1) * R) := mul_le_mul (hBA l i)
          (hpref.trans (mul_le_mul_of_nonneg_right hm hR)) (Finset.sum_nonneg fun _ _ => norm_nonneg _) hA
        _ = _ := by ring
    rw [hDeriv]
    exact (hL _).trans ((mul_le_mul_of_nonneg_left hUnmapped hLbound.le).trans_eq (by
      dsimp [C₀]
      ring))
  run_tac liftM (recordNativeCutoffBoundary "COVER_WORD_NORMS")
  let cap (l : Fin (j.val+1)) : Fin (k+1) :=
    ⟨l.val,l.isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))⟩
  have hOut := hUpperValue j Tφ hSmooth θφ hθφ hθφread z hz
  have hSum :
      (∑ l : Fin (j.val+1), ∑ i : Fin l.val → Fin 4,
        ‖wordDerivative (coord 0 ∘ θφ) (word l.val i) z.val‖) ≤ count j.val * (C₀ * R) := by
    dsimp only [count]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    calc
      _ ≤ ∑ _i : Fin l.val → Fin 4, C₀ * R := Finset.sum_le_sum fun i _ => hOrd (cap l) i
      _ = _ := by simp
  simp only [word, wordDerivative_foldr] at hSum
  have hTotal : D j * count j.val ≤ E₀ :=
    Finset.single_le_sum (fun l _ => mul_nonneg (hD l).le (hCount l.val)) (Finset.mem_univ j)
  calc
    _ ≤ _ := hOut
    _ ≤ D j * (count j.val * (C₀ * R)) := mul_le_mul_of_nonneg_left hSum (hD j).le
    _ = (D j * count j.val) * C₀ * R := by ring
    _ ≤ E₀ * C₀ * R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTotal hC₀) hR


run_cmd recordNativeCutoffBoundary "COVER_END"

run_cmd recordNativeCutoffBoundary "REGULAR_START"

private theorem wordDerivative_congr_on {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set V} (hU : IsOpen U)
    {f f' : V → F} (hf : EqOn f f' U) (word : List V) :
    EqOn (wordDerivative f word) (wordDerivative f' word) U := by
  induction word with
  | nil => exact hf
  | cons d s ih =>
      intro x hx
      have h : wordDerivative f s =ᶠ[𝓝 x] wordDerivative f' s :=
        (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono (fun _ hy => ih hy)
      exact DFunLike.congr_fun h.fderiv_eq d

/-- A compact regular chart uses the original graded derivative recovery
followed by the forward finite coordinate operator. -/
private theorem regular_cutoff_jet_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
  ∀ (a : P),
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let c := extChartAt (𝓡 4) a;
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ U → ∀ k : ℕ,
    ∃ B ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
      let Tφ : ASDAdjoint.CovariantTensor E 0 := fun q => w q.val • T q;
      let JetNorm := fun (T : ASDAdjoint.CovariantTensor E 0) n q =>
        ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) T n q‖;
      ∀ (z : Model 4), z ∈ Q → ∀ j : Fin (k+1),
        JetNorm Tφ j.val (c.symm z) ≤ B * ∑ l : Fin (k+1), JetNorm T l.val (c.symm z) := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom w hw hLift a U c Q hQ hQU k
  classical
  let φ := fun q : P => w q.val
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ :=
    hw.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  let ψ := φ ∘ c.symm
  have hψ : ContDiffOn ℝ ∞ ψ U :=
    ((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn).mono (fun _ hz => hz.1)
  have hOpen := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  let d := EuclideanSpace.basisFun (Fin 4) ℝ
  let word (n : ℕ) (i : Fin n → Fin 4) := (List.ofFn i).map d
  let bF := stdOrthonormalBasis ℝ ad
  let W := OriginalTensorJetReadoutSpace ASDDomains.coefficientDimension 0
  let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
  have hWord (j : Fin (k+1)) (i : Fin j.val → Fin 4) :
      ∃ dirs : ℕ → Model 4, ∀ f : Model 4 → W 0,
        originalFixedDirectionalIterate W (Model 4) dirs f j.val =
          wordDerivative f (word j.val i) := by
    simpa only [word, List.length_map, List.length_ofFn] using exists_fixedDirections W (word j.val i)
  choose dirs hDirs using hWord
  have hLower (j : Fin (k+1)) (i : Fin j.val → Fin 4) :=
    original_actual_compact_chart_uniform_mixed_derivative_estimate E J g Aref Dref a bF
      0 (dirs j i) ψ hψ j.val Q hQ hQU
  choose B hB hLowerValue using hLower
  have hUpper (j : Fin (k+1)) :=
    OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.the_same_original_regular_covariant_jets_are_finite_smooth_ordered_coordinate_jet_combinations
      S hGeom S.reference Dref a j.val
  choose coeff hCoeffSmooth hCoeffValue hNative hCoeffBound using hUpper
  have hCompact (j : Fin (k+1)) := hCoeffBound j Q hQ hQU
  choose D hD hUpperValue using hCompact
  let A : ℝ := ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, B j i
  have hA : 0 ≤ A :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg fun i _ => (hB j i).le)
  have hBA (j : Fin (k+1)) (i : Fin j.val → Fin 4) : B j i ≤ A :=
    (Finset.single_le_sum (fun i _ => (hB j i).le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l : Fin (k+1) => ∑ i : Fin l.val → Fin 4, B l i)
        (fun l _ => Finset.sum_nonneg fun i _ => (hB l i).le) (Finset.mem_univ j))
  let count (m : ℕ) : ℝ := ∑ l : Fin (m+1), (Fintype.card (Fin l.val → Fin 4) : ℝ)
  have hCount (m : ℕ) : 0 ≤ count m :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let E₀ : ℝ := ∑ j : Fin (k+1), D j * count j.val
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun j _ => mul_nonneg (hD j).le (hCount j.val))
  let C₀ : ℝ := A * (k+1)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hA (by positivity)
  refine ⟨E₀ * C₀, mul_nonneg hE₀ hC₀, ?_⟩
  intro T hT hOrb Tφ JetNorm z hz j
  obtain ⟨hSmooth,_,_⟩ := ambient_cutoff_tensor_smooth S w hw hLift 0 T hT hOrb
  let q := c.symm z
  let R : ℝ := ∑ l : Fin (k+1), JetNorm T l.val q
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hzU := hQU hz
  have hPhysical (T' : ASDAdjoint.CovariantTensor E 0) (hT' : CovariantSobolev.SmoothTensor ad T') (n : ℕ) :
      ‖originalActualTensorJetChartFamily E J g Aref Dref a bF 0 T' hT' n z‖ = JetNorm T' n q := by
    let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T' hT' n
    have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC
      E J g a bF ASDDomains.coefficientBasis Tj z hzU
    have hid := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T' n q (Tj q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T' hT' n q).symm
    simp only [one_smul] at hid
    rw [← hid] at hNorm
    exact hNorm
  have hOrdinary :
      EqOn (read0 Tφ) (fun y => ψ y • read0 T y) U := by
    intro y hy
    apply WithLp.ofLp_injective 2
    funext i
    simp only [read0, AdjointTensorChartReadout.localReadout, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, ψ, φ, c, Function.comp_apply, Tφ,
      smul_apply, map_smul, real_inner_smul_left, smul_eq_mul]
  have hOrd (l : Fin (k+1)) (i : Fin l.val → Fin 4) :
      ‖wordDerivative (read0 Tφ) (word l.val i) z‖ ≤ C₀ * R := by
    have hReadBound := hLowerValue l i T hT z hz
    rw [wordDerivative_congr_on hOpen hOrdinary (word l.val i) hzU]
    have hFixed :
        originalFixedDirectionalIterate W (Model 4) (dirs l i) (fun y => ψ y • read0 T y) l.val z =
          wordDerivative (fun y => ψ y • read0 T y) (word l.val i) z :=
      congrFun (hDirs l i (fun y => ψ y • read0 T y)) z
    have hPhysicalBound :
        ‖originalFixedDirectionalIterate W (Model 4) (dirs l i)
            (fun y => ψ y • read0 T y) l.val z‖ ≤
          B l i * ∑ n : Fin (l.val+1), JetNorm T n.val q := by
      refine hReadBound.trans_eq (congrArg (fun x : ℝ => B l i * x) ?_)
      exact Finset.sum_congr rfl (fun n _ => hPhysical T hT n.val)
    have hpref := nonnegPrefixSum_le (Nat.le_of_lt_succ l.isLt)
      (fun n => JetNorm T n q) (fun _ => norm_nonneg _)
    have hm : (l.val+1 : ℝ) ≤ (k+1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ l.isLt)
    calc
      _ = _ := congrArg norm hFixed.symm
      _ ≤ B l i * ∑ a : Fin (l.val+1), JetNorm T a.val q := hPhysicalBound
      _ ≤ A * ((k+1) * R) := mul_le_mul (hBA l i)
        (hpref.trans (mul_le_mul_of_nonneg_right hm hR)) (Finset.sum_nonneg fun _ _ => norm_nonneg _) hA
      _ = _ := by dsimp [C₀]; ring
  let cap (l : Fin (j.val+1)) : Fin (k+1) :=
    ⟨l.val,l.isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))⟩
  have hSum :
      (∑ l : Fin (j.val+1), ∑ i : Fin l.val → Fin 4,
        ‖wordDerivative (read0 Tφ) (word l.val i) z‖) ≤ count j.val * (C₀ * R) := by
    dsimp only [count]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    calc
      _ ≤ ∑ _i : Fin l.val → Fin 4, C₀ * R := Finset.sum_le_sum fun i _ => hOrd (cap l) i
      _ = _ := by simp
  let J₀ (l : Fin (j.val+1)) (i : Fin l.val → Fin 4) :=
    wordDerivative (read0 Tφ) (word l.val i) z
  have hsmooth := AdjointTensorChartReadout.localReadout_smooth E J g a bF Tφ hSmooth
  have hEval := hCoeffValue j (read0 Tφ) hsmooth z hzU
  have hNat := hNative j Tφ hSmooth z hzU
  have hRead :
      originalActualTensorJetChartFamily E J g Aref Dref a bF 0 Tφ hSmooth j.val z =
        ∑ l : Fin (j.val+1), ∑ i : Fin l.val → Fin 4, coeff j l i z (J₀ l i) := by
    exact hNat.symm.trans (by simpa only [J₀, word, wordDerivative_foldr] using hEval)
  have hTotal : D j * count j.val ≤ E₀ :=
    Finset.single_le_sum (fun l _ => mul_nonneg (hD l).le (hCount l.val)) (Finset.mem_univ j)
  calc
    _ = ‖originalActualTensorJetChartFamily E J g Aref Dref a bF 0 Tφ hSmooth j.val z‖ :=
      (hPhysical Tφ hSmooth j.val).symm
    _ = _ := congrArg norm hRead
    _ ≤ D j * ∑ l : Fin (j.val+1), ∑ i : Fin l.val → Fin 4, ‖J₀ l i‖ :=
      hUpperValue j J₀ z hz
    _ ≤ D j * (count j.val * (C₀ * R)) := mul_le_mul_of_nonneg_left hSum (hD j).le
    _ = (D j * count j.val) * C₀ * R := by ring
    _ ≤ E₀ * C₀ * R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTotal hC₀) hR


run_cmd recordNativeCutoffBoundary "REGULAR_END"

run_cmd recordNativeCutoffBoundary "PLATEAU_START"

/-- On a constant germ of the original cutoff, all native jets scale by
the same real constant. The ordered coordinate operator verifies this
in the original chart at any finite order. -/
private theorem regular_cutoff_jet_constant :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
  ∀ (a : P) (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain E J a →
    let q := (extChartAt (𝓡 4) a).symm z;
    ∀ (O : Set P) (c₀ : ℝ), IsOpen O → q ∈ O →
      EqOn (fun p : P => w p.val) (fun _ => c₀) O →
    ∀ (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
      let Tφ : ASDAdjoint.CovariantTensor E 0 := fun p => w p.val • T p;
      let JetNorm := fun (T : ASDAdjoint.CovariantTensor E 0) k p =>
        ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) T k p‖;
      ∀ k, JetNorm Tφ k q = ‖c₀‖ * JetNorm T k q := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom w hw hLift a z hz q O c₀ hO hq hc T hT hOrb Tφ JetNorm k
  classical
  let bF := stdOrthonormalBasis ℝ ad
  let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
  let U := AdjointTensorChartReadout.chartDomain E J a
  let c := extChartAt (𝓡 4) a
  let U₀ := U ∩ c.symm ⁻¹' O
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hcContinuous : ContinuousOn c.symm U :=
    (continuousOn_extChartAt_symm a).mono (fun _ h => h.1)
  have hU₀ : IsOpen U₀ := hcContinuous.isOpen_inter_preimage hU hO
  have hz₀ : z ∈ U₀ := ⟨hz,hq⟩
  obtain ⟨hSmooth,_,_⟩ := ambient_cutoff_tensor_smooth S w hw hLift 0 T hT hOrb
  obtain ⟨coeff,_,hEval,hNative,_⟩ :=
    OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.the_same_original_regular_covariant_jets_are_finite_smooth_ordered_coordinate_jet_combinations
      S hGeom S.reference Dref a k
  let d := EuclideanSpace.basisFun (Fin 4) ℝ
  let W := OriginalTensorJetReadoutSpace ASDDomains.coefficientDimension 0
  let L : W 0 →L[ℝ] W 0 := c₀ • ContinuousLinearMap.id ℝ (W 0)
  have hOrdinary : EqOn (read0 Tφ) (L ∘ read0 T) U₀ := by
    intro y hy
    have hs : w (c.symm y).val = c₀ := hc hy.2
    change read0 Tφ y = c₀ • read0 T y
    apply WithLp.ofLp_injective 2
    funext i
    simp only [read0, AdjointTensorChartReadout.localReadout, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, Tφ,
      smul_apply, map_smul, real_inner_smul_left, smul_eq_mul]
    rw [show w ((extChartAt (𝓡 4) a).symm y).val = c₀ from hs]
  have hTsmooth := AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT
  have hTφsmooth := AdjointTensorChartReadout.localReadout_smooth E J g a bF Tφ hSmooth
  have hWord (word : List (Fin 4)) :
      word.foldr (fun i g y => fderiv ℝ g y (d i)) (read0 Tφ) z =
        c₀ • word.foldr (fun i g y => fderiv ℝ g y (d i)) (read0 T) z := by
    simp only [← wordDerivative_foldr]
    have hEq := wordDerivative_congr_on hU₀ hOrdinary (word.map d) hz₀
    have hLinear := wordDerivative_clm hU₀ L (read0 T) (hTsmooth.mono inter_subset_left)
      (word.map d) z hz₀
    exact hEq.trans (hLinear.trans (by rfl))
  have hPhysical (T' : ASDAdjoint.CovariantTensor E 0) (hT' : CovariantSobolev.SmoothTensor ad T') :
      ‖originalActualTensorJetChartFamily E J g Aref Dref a bF 0 T' hT' k z‖ = JetNorm T' k q := by
    let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T' hT' k
    have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC
      E J g a bF ASDDomains.coefficientBasis Tj z hz
    have hid := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T' k q (Tj q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T' hT' k q).symm
    simp only [one_smul] at hid
    rw [← hid] at hNorm
    exact hNorm
  have hRead :
      originalActualTensorJetChartFamily E J g Aref Dref a bF 0 Tφ hSmooth k z =
        c₀ • originalActualTensorJetChartFamily E J g Aref Dref a bF 0 T hT k z := by
    have hp := (hNative Tφ hSmooth z hz).symm.trans (hEval (read0 Tφ) hTφsmooth z hz)
    have ht := (hNative T hT z hz).symm.trans (hEval (read0 T) hTsmooth z hz)
    refine hp.trans (Eq.trans ?_ (congrArg (fun v => c₀ • v) ht.symm))
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (coeff j i z) (hWord (List.ofFn i))).trans (map_smul (coeff j i z) c₀ _)
  rw [← hPhysical Tφ hSmooth, ← hPhysical T hT, hRead, norm_smul]


run_cmd recordNativeCutoffBoundary "PLATEAU_END"

run_cmd recordNativeCutoffBoundary "GLOBAL_START"

private theorem actual_uniformizing_open_image
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (hν : 0 < ν) (C : ASDGeometry.AdaptedNormalChart G)
    (O : Set (Model 4)) (hO : IsOpen O)
    (hOU : O ⊆ ASDGeometry.uniformizingSource G ν C) :
    IsOpen (ASDGeometry.uniformizingMap G ν C '' O) := by
  let B := ASDGeometry.normalUniformizingCoordinates ν
  obtain ⟨_, _, hOpen, _, _⟩ :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient ν hν
  have hSource : B '' O ⊆ C.chart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hOU hz
  have h := C.chart.isOpen_image_of_subset_source (hOpen O hO) hSource
  change IsOpen ((fun z : Model 4 => C.chart (B z)) '' O)
  rw [← Set.image_image]
  exact h

/-- A compact physical transition set is covered by finitely many of the
actual regular and full-axis charts. Off it the cutoff is locally constant. -/
private theorem global_cutoff_bound_of_compact_transition :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
    (∀ x, ‖w x‖ ≤ 1) →
  ∀ (Q : Set M), IsCompact Q →
    (∀ p : P, p.val ∉ Q → ∃ O : Set P, IsOpen O ∧ p ∈ O ∧
      EqOn (fun q : P => w q.val) (fun _ => w p.val) O) →
  ∀ k : ℕ, ∃ B ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor E 0),
    CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
    let Tφ : ASDAdjoint.CovariantTensor E 0 := fun p => w p.val • T p;
    let JetNorm := fun (T : ASDAdjoint.CovariantTensor E 0) n p =>
      ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) T n p‖;
    ∀ (j : Fin (k+1)) (p : P), JetNorm Tφ j.val p ≤ B * ∑ l : Fin (k+1), JetNorm T l.val p := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom w hw hLift hSize Q hQ hConst k
  classical
  let JetNorm (T : ASDAdjoint.CovariantTensor E 0) (n : ℕ) (p : P) :=
    ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T n p‖
  let Tφ (T : ASDAdjoint.CovariantTensor E 0) : ASDAdjoint.CovariantTensor E 0 := fun p => w p.val • T p
  run_tac liftM (recordNativeCutoffBoundary "GLOBAL_CONTEXT")
  let Good (O : Set M) (B : ℝ) :=
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 T →
      ∀ (p : P), p.val ∈ O → ∀ j : Fin (k+1),
        JetNorm (Tφ T) j.val p ≤ B * ∑ l : Fin (k+1), JetNorm T l.val p
  let Sunit : ASDSetup.Raw.{u} disk ν omega := { S with weight := fun _ => 1 }
  have hUnitGeometry : Sunit.GeometryConditions :=
    ⟨hGeom.order_admissible, hGeom.metric, hGeom.volume, hGeom.ambient_smooth,
      hGeom.ambient_su2, hGeom.parallelReduction, hGeom.angular, hGeom.normalReference,
      hGeom.ends, hGeom.atlasReduction, hGeom.coverConnection⟩
  have hUnitSmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Sunit.weight := contMDiff_const
  have hUnitPos (p : P) : 0 < Sunit.weight p := zero_lt_one
  have hCenter (a : P) :
      (extChartAt (𝓡 4) a) a ∈ AdjointTensorChartReadout.chartDomain E J a :=
    (OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets.the_actual_regular_frame_recovers_the_same_first_and_second_coordinate_jets
      Sunit hUnitGeometry hUnitSmooth hUnitPos a).2.1
  have hAxis (s : Completion.Surface disk) :
      ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
        ∃ B ≥ (0 : ℝ), Good O B := by
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let cover := ASDGeometry.uniformizingMap G ν C.chart
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
    have hAxisData :=
      @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
        K disk ν omega S s
    have hx₀ : x₀ ∈ U := hAxisData.1
    have hx₀read : cover x₀ = Completion.surfaceMap disk s := hAxisData.2.2.1
    have hU : IsOpen U := C.uniformizing_open
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
    let ball := Metric.ball x₀ (r/2)
    let compact := Metric.closedBall x₀ (r/2)
    have hQU : compact ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hsub : ball ⊆ compact := Metric.ball_subset_closedBall
    have hO : IsOpen (cover '' ball) :=
      actual_uniformizing_open_image G ν hGeom.metric.1 C.chart ball Metric.isOpen_ball (hsub.trans hQU)
    obtain ⟨B,hB,hBound⟩ := full_cover_cutoff_jet_bound S hGeom w hw hLift
      s compact (isCompact_closedBall _ _) hQU k
    refine ⟨cover '' ball,hO,⟨x₀,Metric.mem_ball_self (half_pos hr),hx₀read⟩,B,hB,?_⟩
    intro T hT hOrb p hp j
    obtain ⟨z,hz,hzp⟩ := hp
    have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
      refine ⟨hQU (hsub hz),?_⟩
      change cover z ∉ Set.range (Completion.surfaceMap disk)
      rw [hzp]
      exact p.property
    let liftPoint : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hzOff⟩
    have hpLift : ASDAdjoint.coverPoint ν C.chart liftPoint = p := Subtype.ext hzp
    have h := hBound T hT hOrb liftPoint (hsub hz) j
    change JetNorm (Tφ T) j.val (ASDAdjoint.coverPoint ν C.chart liftPoint) ≤
      B * ∑ l : Fin (k+1), JetNorm T l.val (ASDAdjoint.coverPoint ν C.chart liftPoint) at h
    rwa [hpLift] at h
  have hRegular (a : P) :
      ∃ O : Set M, IsOpen O ∧ a.val ∈ O ∧ ∃ B ≥ (0 : ℝ), Good O B := by
    let c := extChartAt (𝓡 4) a
    let U := AdjointTensorChartReadout.chartDomain E J a
    have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hCenter a))
    let ball := Metric.ball (c a) (r/2)
    let compact := Metric.closedBall (c a) (r/2)
    have hQU : compact ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hsub : ball ⊆ compact := Metric.ball_subset_closedBall
    let W := c.source ∩ c ⁻¹' ball
    have hW : IsOpen W :=
      (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_source a) Metric.isOpen_ball
    have hWa : a ∈ W := ⟨mem_extChartAt_source a,Metric.mem_ball_self (half_pos hr)⟩
    have hO : IsOpen ((Subtype.val : P → M) '' W) :=
      G.complementOpen.isOpen.isOpenMap_subtype_val W hW
    obtain ⟨B,hB,hBound⟩ := regular_cutoff_jet_bound S hGeom w hw hLift
      a compact (isCompact_closedBall _ _) hQU k
    refine ⟨(Subtype.val : P → M) '' W,hO,⟨a,hWa,rfl⟩,B,hB,?_⟩
    intro T hT hOrb p hp j
    obtain ⟨q,hq,hqp⟩ := hp
    have hpW : p ∈ W := (Subtype.ext hqp : q = p) ▸ hq
    have h := hBound T hT hOrb (c p) (hsub hpW.2) j
    change JetNorm (Tφ T) j.val (c.symm (c p)) ≤
      B * ∑ l : Fin (k+1), JetNorm T l.val (c.symm (c p)) at h
    rwa [c.left_inv hpW.1] at h
  have hLocal (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ B ≥ (0 : ℝ), Good O B := by
    by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,rfl⟩ := hx
      exact hAxis s
    · exact hRegular ⟨x,hx⟩
  choose O hO hIn B hB hBound using hLocal
  have hCover : Q ⊆ ⋃ x : M, O x := fun x _ => mem_iUnion.mpr ⟨x,hIn x⟩
  obtain ⟨t,ht⟩ := hQ.elim_finite_subcover O hO hCover
  let C : ℝ := 1 + ∑ x ∈ t, B x
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hB x)
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro T hT hOrb Tcut JN j p
  let R : ℝ := ∑ l : Fin (k+1), JetNorm T l.val p
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  change JetNorm (Tφ T) j.val p ≤ C * R
  by_cases hp : p.val ∈ Q
  · obtain ⟨x,hx⟩ := mem_iUnion.mp (ht hp)
    obtain ⟨hxt,hxp⟩ := mem_iUnion.mp hx
    have hBC : B x ≤ C := (Finset.single_le_sum (f := B) (fun y _ => hB y) hxt).trans
      (le_add_of_nonneg_left zero_le_one)
    exact (hBound x T hT hOrb p hxp j).trans (mul_le_mul_of_nonneg_right hBC hR)
  · obtain ⟨U,hU,hpU,hEq⟩ := hConst p hp
    let c := extChartAt (𝓡 4) p
    have he : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
    have hs := regular_cutoff_jet_constant S hGeom w hw hLift p (c p) (hCenter p)
      U (w p.val) hU (he.symm ▸ hpU) hEq T hT hOrb j.val
    change JetNorm (Tφ T) j.val (c.symm (c p)) =
      ‖w p.val‖ * JetNorm T j.val (c.symm (c p)) at hs
    rw [he] at hs
    have hslot : JetNorm T j.val p ≤ R :=
      Finset.single_le_sum (f := fun i : Fin (k+1) => JetNorm T i.val p)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    rw [hs]
    exact mul_le_mul ((hSize p.val).trans hC) hslot (norm_nonneg _) (zero_le_one.trans hC)


run_cmd recordNativeCutoffBoundary "GLOBAL_END"

run_cmd recordNativeCutoffBoundary "PUBLIC_START"

theorem the_same_original_end_and_body_square_cutoffs_preserve_every_native_scalar_jet_domain :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let V := Model 4;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := V →L[ℝ] V;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt V Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt V Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →
  let μ := S.measure;
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (s : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k s;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := actualCompletedHeight disk;
  let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
  let χ := fun t : ℝ => Real.sin (angle t);
  let ζ := fun t : ℝ => Real.cos (angle t);
  ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
  (∀ t : ℝ, 0 ≤ χ t ∧ χ t ≤ 1) ∧
  (∀ t : ℝ, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧
  (∀ t : ℝ, t ≤ 2 → χ t = 0 ∧ ζ t = 1) ∧
  (∀ t : ℝ, 3 ≤ t → χ t = 1 ∧ ζ t = 0) ∧
  tsupport χ ⊆ Set.Ioi 1 ∧
  tsupport (deriv χ) ⊆ Set.Icc 2 3 ∧ HasCompactSupport (deriv χ) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ),
    (∀ e : Bool, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e x, 0 ≤ endWeight e x ∧ endWeight e x ≤ 1) ∧
    (∀ x, 0 ≤ bodyWeight x ∧ bodyWeight x ≤ 1) ∧
    (∀ e (z : UnitS3 × Completion.PositiveTime),
      endWeight e (em e z) = χ z.2.val ∧ endWeight (!e) (em e z) = 0 ∧
      bodyWeight (em e z) = ζ z.2.val) ∧
    (∀ (x : M), x ∉ Set.range (em false) ∪ Set.range (em true) →
      bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ (x : M), bodyWeight x ^ 2 + (endWeight false x)^2 + (endWeight true x)^2 = 1) ∧
    tsupport bodyWeight ⊆ {x : M | height x ≤ 3} ∧
    (∀ e, tsupport (endWeight e) ⊆ actualFarAmbient disk e 2) ∧
    ∀ (k : ℕ) (X : Submodule ℝ (Jet k)),
      (X : Set (Jet k)) = Native k →
      ∃ (endCut : Bool → X →L[ℝ] X) (bodyCut : X →L[ℝ] X) (C : ℝ),
        0 < C ∧ (∀ e, ‖endCut e‖ ≤ C) ∧ ‖bodyCut‖ ≤ C ∧
        let endSq := fun e => (endCut e).comp (endCut e);
        let bodySq := bodyCut.comp bodyCut;
        bodySq + endSq false + endSq true = ContinuousLinearMap.id ℝ X ∧
        (∀ e, ‖endSq e‖ ≤ C * C) ∧ ‖bodySq‖ ≤ C * C ∧
        ∀ (inputCore : Core k) (x : X), x.val = coreJet k inputCore →
          (∀ e, ∃ (aFirst aSecond : Core k),
            aFirst.val.val = (fun p : P => endWeight e p.val • inputCore.val.val p) ∧
            aSecond.val.val = (fun p : P => (endWeight e p.val)^2 • inputCore.val.val p) ∧
            (endCut e x).val = coreJet k aFirst ∧
            (endSq e x).val = coreJet k aSecond ∧
            (∀ p : P, p.val ∉ actualFarAmbient disk e 2 →
              aFirst.val.val p = 0 ∧ aSecond.val.val p = 0) ∧
            (∀ (z : UnitS3 × Completion.PositiveTime) (p : P),
              p.val = em e z → 3 ≤ z.2.val →
              aFirst.val.val p = inputCore.val.val p ∧ aSecond.val.val p = inputCore.val.val p)) ∧
          ∃ (aFirst aSecond : Core k),
            aFirst.val.val = (fun p : P => bodyWeight p.val • inputCore.val.val p) ∧
            aSecond.val.val = (fun p : P => (bodyWeight p.val)^2 • inputCore.val.val p) ∧
            (bodyCut x).val = coreJet k aFirst ∧
            (bodySq x).val = coreJet k aSecond ∧
            ∀ p : P, 3 < height p.val → aFirst.val.val p = 0 ∧ aSecond.val.val p = 0 := by
  intro K disk ν omega S G P V M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom Adj Tan AdjMap TanMap adjPreferred tanFixed
    hAdj hTan μ Core Native Jet coreJet em height angle χ ζ
  classical
  obtain ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,hLifts⟩ :=
    OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets.the_same_original_end_and_body_cutoffs_have_actual_full_axis_covariant_jets
      S hGeom
  refine ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,?_⟩
  let W : Option Bool → M → ℝ
    | none => bodyWeight
    | some e => endWeight e
  have hw (i : Option Bool) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (W i) := by
    cases i with
    | none => exact hBodySmooth
    | some e => exact hEndSmooth e
  have hWBound (i : Option Bool) (x : M) : ‖W i x‖ ≤ 1 := by
    cases i with
    | none =>
        change ‖bodyWeight x‖ ≤ 1
        rw [Real.norm_of_nonneg (hBodyRange x).1]
        exact (hBodyRange x).2
    | some e =>
        change ‖endWeight e x‖ ≤ 1
        rw [Real.norm_of_nonneg (hEndRange e x).1]
        exact (hEndRange e x).2
  have hLift (i : Option Bool) (s : Completion.Surface disk) :
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := W i ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U := by
    cases i with
    | none => exact ⟨(hLifts s).1, fun m => ((hLifts s).2.2.1 m).1⟩
    | some e => exact ⟨(hLifts s).2.1 e, fun m => ((hLifts s).2.2.1 m).2 e⟩
  let Far := actualFarAmbient disk false 2 ∪ actualFarAmbient disk true 2
  let Body := originalCompletionCompactBody disk 3
  let Transition := Body ∩ Far
  have hFar : IsClosed Far :=
    (actualFarAmbient_isClosed disk false 2 (by norm_num)).union
      (actualFarAmbient_isClosed disk true 2 (by norm_num))
  have hCompact : IsCompact Transition :=
    (original_completion_compact_body_isCompact disk 3).inter_right hFar
  have hLowOpen : IsOpen ((Subtype.val : P → M) ⁻¹' Farᶜ) :=
    hFar.isOpen_compl.preimage continuous_subtype_val
  have hLowEnd (x : M) (hx : x ∉ Far) (e : Bool) : endWeight e x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have he := hEndSupp e ht
    cases e
    · exact hx (Or.inl he)
    · exact hx (Or.inr he)
  have hLowWeight (i : Option Bool) (x : M) (hx : x ∉ Far) :
      W i x = (match i with | none => 1 | some _ => 0) := by
    cases i with
    | some e => exact hLowEnd x hx e
    | none =>
        change bodyWeight x = 1
        have hb := hSquares x
        simp only [hLowEnd x hx false, hLowEnd x hx true,
          zero_pow (by decide : 2 ≠ 0), add_zero] at hb
        have hr := hBodyRange x
        nlinarith only [hb, hr.1, hr.2, mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
  have hHighWeight (i : Option Bool) (side : Bool) (z : UnitS3 × Completion.PositiveTime)
      (hz : 3 < z.2.val) : W i (em side z) = (match i with | none => 0 | some e => if e = side then 1 else 0) := by
    cases i with
    | none => exact (hAtEnd side z).2.2.trans (hHigh z.2.val hz.le).2
    | some e =>
        by_cases he : e = side
        · subst e
          simpa [W] using (hAtEnd side z).1.trans (hHigh z.2.val hz.le).1
        · have hn : e = !side := by
            cases e <;> cases side <;> first | exact (he rfl).elim | rfl
          have hz0 : W (some e) (em side z) = 0 := by
            rw [hn]
            exact (hAtEnd side z).2.1
          simpa only [ite_eq_right he] using hz0
  have hPlateau (i : Option Bool) (p : P) (hp : p.val ∉ Transition) :
      ∃ O : Set P, IsOpen O ∧ p ∈ O ∧ EqOn (fun q : P => W i q.val) (fun _ => W i p.val) O := by
    by_cases hpf : p.val ∈ Far
    · have hpB : p.val ∉ Body := fun hh => hp ⟨hh,hpf⟩
      obtain ⟨e,z,hz,hval⟩ :=
        original_completion_outside_compact_body_on_original_open_end G 3 (by norm_num) p hpB
      let Tail := {z : UnitS3 × Completion.PositiveTime | 3 < z.2.val}
      have hTail : IsOpen Tail :=
        isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)
      have hEm : Topology.IsOpenEmbedding (em e) := by
        cases e
        · exact G.innerOpenEnd_openEmbedding
        · exact G.outerOpenEnd_openEmbedding
      let O := (Subtype.val : P → M) ⁻¹' (em e '' Tail)
      have hO : IsOpen O := (hEm.isOpenMap Tail hTail).preimage continuous_subtype_val
      have hpO : p ∈ O := ⟨z,hz,hval⟩
      refine ⟨O,hO,hpO,?_⟩
      intro q hq
      change q.val ∈ em e '' Tail at hq
      obtain ⟨v,hv,hqv⟩ := hq
      change W i q.val = W i p.val
      rw [← hqv, ← hval, hHighWeight i e v hv, hHighWeight i e z hz]
    · refine ⟨(Subtype.val : P → M) ⁻¹' Farᶜ,hLowOpen,hpf,?_⟩
      intro q hq
      exact (hLowWeight i q.val hq).trans (hLowWeight i p.val hpf).symm
  exact assemble_native_square_cutoffs S hGeom hAdj hTan endWeight bodyWeight hw hWBound hLift
    (fun e z => (hAtEnd e z).1) hHigh hSquares hBodySupp hEndSupp
    (fun i k => global_cutoff_bound_of_compact_transition S hGeom (W i) (hw i) (hLift i)
      (hWBound i) Transition hCompact (hPlateau i) k)


run_cmd recordNativeCutoffBoundary "SOURCE_EOF"


end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain
