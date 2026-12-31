import KnotHolonomy.ProofExecution20261113.OriginalASDEndSquareCutoffsHaveTheirSameFullAxisFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBodyAndEndSlotsAssembleTheSameNativeParametrix

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets

universe u


private def recordNativeCutoffBoundary (stage : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn s!"AGY45:{stage}:TIMING_ONLY {← IO.monoMsNow}"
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
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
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

private theorem plateau_derivatives_bounded (f : ℝ → ℝ) (hF : ContDiff ℝ ∞ f)
    (a b : ℝ) (hlo : ∀ t ≤ 2, f t = a) (hhi : ∀ t, 3 ≤ t → f t = b) :
    ∃ C ≥ (1 : ℝ), ∀ t, ‖deriv f t‖ ≤ C ∧ ‖deriv (deriv f) t‖ ≤ C := by
  have hFirst : ContDiff ℝ ∞ (deriv f) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((∞ : ℕ∞ω) + 1) f by simpa using hF)).2.2
  have hSecond : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((∞ : ℕ∞ω) + 1) (deriv f) by simpa using hFirst)).2.2
  obtain ⟨A, hA⟩ := (isCompact_Icc : IsCompact (Icc (2 : ℝ) 3)).exists_bound_of_continuousOn
    hFirst.continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (2 : ℝ) 3)).exists_bound_of_continuousOn
    hSecond.continuous.continuousOn
  let C := max 1 (max A B)
  have hOne : (1 : ℝ) ≤ C := le_max_left _ _
  have hC : 0 ≤ C := zero_le_one.trans hOne
  have hLow (t : ℝ) (ht : t < 2) : deriv f t = 0 := by
    have h : f =ᶠ[𝓝 t] (fun _ => a) :=
      (show ∀ᶠ y in 𝓝 t, y < 2 from Iio_mem_nhds ht).mono (fun y hy => hlo y hy.le)
    simpa using h.deriv_eq
  have hHigh (t : ℝ) (ht : 3 < t) : deriv f t = 0 := by
    have h : f =ᶠ[𝓝 t] (fun _ => b) :=
      (show ∀ᶠ y in 𝓝 t, 3 < y from Ioi_mem_nhds ht).mono (fun y hy => hhi y hy.le)
    simpa using h.deriv_eq
  refine ⟨C, hOne, ?_⟩
  intro t
  rcases lt_or_ge t 2 with h | h
  · have hz : deriv f =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) :=
      (show ∀ᶠ y in 𝓝 t, y < 2 from Iio_mem_nhds h).mono hLow
    have hzz : deriv (deriv f) t = 0 := by simpa using hz.deriv_eq
    simpa only [hLow t h, hzz, norm_zero] using And.intro hC hC
  rcases le_or_gt t 3 with ht | ht
  · exact ⟨(hA t ⟨h, ht⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB t ⟨h, ht⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · have hz : deriv f =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) :=
      (show ∀ᶠ y in 𝓝 t, 3 < y from Ioi_mem_nhds ht).mono hHigh
    have hzz : deriv (deriv f) t = 0 := by simpa using hz.deriv_eq
    simpa only [hHigh t ht, hzz, norm_zero] using And.intro hC hC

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

private theorem scalar_differential_zero_on_constant_germ {M : Type u}
    [TopologicalSpace M] [ChartedSpace (Model 4) M]
    {f : M → ℝ} {p : M} {c : ℝ} (h : f =ᶠ[𝓝 p] fun _ => c) :
    mvfderiv (𝓡 4) f p = 0 := by
  have he := h.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ, ℝ))
  ext v
  simpa [mvfderiv] using DFunLike.congr_fun he v

private theorem constant_open_scalar_jets {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (f : M → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (U : Set M) (hU : IsOpen U) (c : ℝ) (hc : EqOn f (fun _ => c) U)
    (p : M) (hp : p ∈ U) (v w : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) f p v = 0 ∧ originalRealScalarJet g f hf 2 p ![v,w] = 0 := by
  have hDiff (q : M) (hq : q ∈ U) : mvfderiv (𝓡 4) f q = 0 :=
    scalar_differential_zero_on_constant_germ ((show ∀ᶠ x in 𝓝 q, x ∈ U from hU.mem_nhds hq).mono (fun x hx => hc hx))
  refine ⟨by simp [hDiff p hp], ?_⟩
  obtain ⟨X, hX, hXv⟩ := original_global_smooth_vector_field_with_value p v
  obtain ⟨Y, hY, hYw⟩ := original_global_smooth_vector_field_with_value p w
  rw [← hXv, ← hYw, original_real_second_scalar_jet_eq_native_hessian g f hf X Y hX hY]
  have hSecond : mvfderiv (𝓡 4) (fun q => mvfderiv (𝓡 4) f q (Y q)) p = 0 := by
    apply scalar_differential_zero_on_constant_germ (c := 0)
    filter_upwards [hU.mem_nhds hp] with q hq
    simp [hDiff q hq]
  simp [originalNativeScalarHessian, hSecond, hDiff p hp]

/-- Differentiate the actual time profile in the original positive cylinder coordinate. -/
private theorem native_end_profile_differential
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (f : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f →
    ∀ (e : Bool) (η : ℝ → ℝ), ContDiff ℝ ∞ η →
    (∀ (z : UnitS3 × Completion.PositiveTime) (hz : ASDGeometry.openEndMap (d := disk) e z ∉
        range (Completion.surfaceMap disk)), 1 < z.2.val → f (ASDGeometry.endPoint G e z hz) = η z.2.val) →
    ∀ (p : UnitS3 × Completion.PositiveTime) (hp : ASDGeometry.openEndMap (d := disk) e p ∉
        range (Completion.surfaceMap disk)), 1 < p.2.val →
    ∀ u : TangentSpace Completion.ambientEndModel p,
      mvfderiv (𝓡 4) f (ASDGeometry.endPoint G e p hp) (ASDGeometry.endVector G e p hp u) =
        deriv η p.2.val * u.2 := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro f hf e η hη hProfile p hp ht u
  obtain ⟨U, m, hU, hpU, hval, hSmooth, hdm⟩ :=
    original_actual_end_has_same_complement_smooth_local_map G e p hp
  have hTime : IsOpen {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hGerm : f ∘ m =ᶠ[𝓝 p] (fun z : UnitS3 × Completion.PositiveTime => η z.2.val) := by
    filter_upwards [(hU.inter hTime).mem_nhds ⟨hpU,ht⟩] with z hz
    have hzOff : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) := by
      rw [← hval z hz.1]
      exact (m z).property
    have hmZ : m z = ASDGeometry.endPoint G e z hzOff := Subtype.ext (hval z hz.1)
    change f (m z) = _
    rw [hmZ]
    exact hProfile z hzOff hz.2
  have hmP : m p = ASDGeometry.endPoint G e p hp := Subtype.ext (hval p hpU)
  have hChain := mvfderiv_comp_apply p (hf.contMDiffAt.mdifferentiableAt (by simp))
    ((hSmooth p hpU).mdifferentiableAt (by simp)) u
  have hEq := DFunLike.congr_fun (original_cylinder_mvfderiv_eq_of_scalar_germ hGerm) u
  have hTransport : mvfderiv (𝓡 4) f (m p) (ASDGeometry.endVector G e p hp u) =
      mvfderiv (𝓡 4) f (ASDGeometry.endPoint G e p hp) (ASDGeometry.endVector G e p hp u) :=
    congrArg (fun q : ASDGeometry.Complement G =>
      mvfderiv (𝓡 4) f q (show Model 4 from ASDGeometry.endVector G e p hp u)) hmP
  have ht' := (original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen p.2).comp p
    (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ,ℝ)) p)
  have hη' := (hη.differentiable (by simp) p.2.val).hasDerivAt
  have hd := (hη'.hasFDerivAt.hasMFDerivAt.comp p ht').mfderiv
  have he := congrArg (fun L => NormedSpace.fromTangentSpace (𝕜 := ℝ) (η p.2.val) (L u)) hd
  change mvfderiv Completion.ambientEndModel
    (fun z : UnitS3 × Completion.PositiveTime => η z.2.val) p u = u.2 * deriv η p.2.val at he
  calc
    _ = mvfderiv (𝓡 4) f (m p) (ASDGeometry.endVector G e p hp u) := hTransport.symm
    _ = mvfderiv Completion.ambientEndModel (f ∘ m) p u := by
      simpa only [hdm u] using hChain.symm
    _ = mvfderiv Completion.ambientEndModel
        (fun z : UnitS3 × Completion.PositiveTime => η z.2.val) p u := hEq
    _ = _ := he.trans (mul_comm _ _)

/-- The normal frame uses physical unit vectors, so the literal profile and
constant germs give global bounds on the first and Hessian coefficients. -/
private theorem native_scalar_profile_unit_bounds
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let g := S.metricData.metric;
    S.GeometryConditions →
    ∀ (U : Bool → Set P), (∀ e, IsOpen (U e)) →
    (∀ e q, q ∈ U e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
      (η : Bool → ℝ → ℝ) (B : ℝ), 0 ≤ B →
    (∀ e, ContDiff ℝ ∞ (η e)) →
    (∀ e (z : UnitS3 × Completion.PositiveTime)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
      1 < z.2.val → f (ASDGeometry.endPoint G e z hz) = η e z.2.val) →
    (∀ e t, ‖deriv (η e) t‖ ≤ B ∧ ‖deriv (deriv (η e)) t‖ ≤ B) →
    (∀ q : P, (∀ e, q ∉ U e) → ∃ (O : Set P) (a : ℝ), IsOpen O ∧ q ∈ O ∧ EqOn f (fun _ => a) O) →
    ∀ (q : P) (v w : TangentSpace (𝓡 4) q),
      g.tensor q v v ≤ 1 → g.tensor q w w ≤ 1 →
      ‖mvfderiv (𝓡 4) f q v‖ ≤ B ∧ ‖originalRealScalarJet g f hf 2 q ![v,w]‖ ≤ B := by
  intro G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g hGeom U hOpen hDescription f hf η B hB hη hProfile hDerivative hOff q v w hv hw
  by_cases hq : ∃ e, q ∈ U e
  · obtain ⟨e, he⟩ := hq
    obtain ⟨z, hz, ht, rfl⟩ := (hDescription e q).mp he
    obtain ⟨u, rfl, hu⟩ := original_actual_end_native_unit_vector_has_unit_time_lift
      G ν S.metricData hGeom.metric e z ht hz v hv
    obtain ⟨u', rfl, hu'⟩ := original_actual_end_native_unit_vector_has_unit_time_lift
      G ν S.metricData hGeom.metric e z ht hz w hw
    have hdu := native_end_profile_differential G f hf e (η e) (hη e) (hProfile e) z hz ht u
    have h2 := (OriginalASDEndTimeProfileHasItsExactProductHessian.actual_end_time_profile_has_its_native_product_hessian_and_negative_trace
      S hGeom e (U e) (hOpen e) (hDescription e) f hf (η e) (hη e) (hProfile e) z hz ht).1 u u'
    have ht0 : ‖u.2‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hu
    have ht1 : ‖u'.2‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hu'
    constructor
    · rw [hdu, norm_mul]
      exact (mul_le_mul (hDerivative e z.2.val).1 ht0 (norm_nonneg _) hB).trans_eq (mul_one _)
    · rw [h2, norm_mul, norm_mul]
      simpa only [mul_one] using
        (mul_le_mul (mul_le_mul (hDerivative e z.2.val).2 ht0 (norm_nonneg _) hB) ht1
          (norm_nonneg _) (mul_nonneg hB zero_le_one))
  · obtain ⟨O, a, hO, hqO, hConst⟩ := hOff q (fun e he => hq ⟨e, he⟩)
    obtain ⟨hd, h2⟩ := constant_open_scalar_jets g f hf O hO a hConst q hqO v w
    simpa only [hd, h2, norm_zero] using And.intro hB hB

private theorem nonneg_entry_le_sum {I : Type*} [Fintype I] (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (i : I) : a i ≤ ∑ j, a j :=
  Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)

private abbrev JetCoordinate (n : ℕ) :=
  (Fin (CovariantSobolev.tensorRank 0 n) → Fin 4) × Fin ASDDomains.coefficientDimension

private abbrev JetCoefficient (n : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 n

/-- The literal Leibniz formulas bound all the cut tensor's physical jet
coefficients in terms of the input tensor's slots up to the same order. -/
private theorem bounded_native_jet_product :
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
  let g := S.metricData.metric;
  let D := S.nativeAdjoint.val;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (k : ℕ), k ≤ 2 →
  ∀ (φ : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ) (B : ℝ), 1 ≤ B →
    (∀ q, ‖φ q‖ ≤ 1) →
    (∀ q (v w : TangentSpace (𝓡 4) q), g.tensor q v v ≤ 1 → g.tensor q w w ≤ 1 →
      ‖mvfderiv (𝓡 4) φ q v‖ ≤ B ∧ ‖originalRealScalarJet g φ hφ 2 q ![v,w]‖ ≤ B) →
  ∃ C ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0),
    CovariantSobolev.SmoothTensor ad T →
    let Tφ : ASDAdjoint.CovariantTensor S.bundle 0 := fun q => φ q • T q;
    let J := fun (j : ℕ) => CovariantSobolev.weightedJet ad g D b (fun _ => 1) T j;
    let Jφ := fun (j : ℕ) => CovariantSobolev.weightedJet ad g D b (fun _ => 1) Tφ j;
    ∀ (j : Fin (k+1)) (q : P),
      ‖Jφ j.val q‖ ≤ C * ∑ i : Fin (k+1), ‖J i.val q‖ := by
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
  intro g D b ad k hk φ hφ B hB hVal hD
  run_tac liftM (recordNativeCutoffBoundary "NATIVE_JET_PRODUCT_INPUTS")
  classical
  let N := ∑ j : Fin (k+1), (Fintype.card (JetCoordinate j.val) : ℝ)
  have hNonneg : 0 ≤ B := zero_le_one.trans hB
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨N * (4*B), by positivity, ?_⟩
  intro T hT Tφ J Jφ j q
  let R := ∑ i : Fin (k+1), ‖J i.val q‖
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let v := CovariantSobolev.metricFrame g q
  have hv (i : Fin 4) : g.tensor q (v i) (v i) ≤ 1 :=
    (original_preferred_metric_frame_has_native_unit_length g q i).le
  let F (y : ASDAdjoint.Fiber S.bundle q) (z : Fin ASDDomains.coefficientDimension) :=
    CovariantSobolev.metricFiberCoefficient ad b q y z
  have hAdd (a a' : ASDAdjoint.Fiber S.bundle q) (z : Fin ASDDomains.coefficientDimension) :
      F (a+a') z = F a z + F a' z := by
    simp only [F, CovariantSobolev.metricFiberCoefficient, map_add, Finsupp.add_apply,
      mul_add, Finset.sum_add_distrib]
  have hScale (c : ℝ) (a : ASDAdjoint.Fiber S.bundle q) (z : Fin ASDDomains.coefficientDimension) :
      F (c • a) z = c * F a z := by
    simp only [F, CovariantSobolev.metricFiberCoefficient, map_smul, Finsupp.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hBase (z : Fin ASDDomains.coefficientDimension) :
      (J 0 q).ofLp (0,z) = F (T q 0) z := by
    simp only [J,CovariantSobolev.weightedJet,WithLp.ofLp_toLp,one_mul]
    simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet]
    exact congrArg (fun t => F (T q t) z) (Subsingleton.elim _ _)
  have hCoord (n : ℕ) (hn : n < k+1) (I : JetCoordinate n) : ‖(J n q).ofLp I‖ ≤ R := by
    have h₁ : ‖(J n q).ofLp I‖ ≤ ‖J n q‖ := PiLp.norm_apply_le _ _
    let i : Fin (k+1) := ⟨n,hn⟩
    have h₂ := nonneg_entry_le_sum (fun d : Fin (k+1) => ‖J d.val q‖) (fun i => norm_nonneg _) i
    exact h₁.trans h₂
  have hProd (a c : ℝ) (ha : ‖a‖ ≤ B) (hc : ‖c‖ ≤ R) : ‖a*c‖ ≤ B*R := by
    rw [norm_mul]
    exact mul_le_mul ha hc (norm_nonneg _) hNonneg
  have hφB : ‖φ q‖ ≤ B := (hVal q).trans hB
  have hd (i : Fin 4) : ‖mvfderiv (𝓡 4) φ q (v i)‖ ≤ B :=
    (hD q (v i) (v i) (hv i) (hv i)).1
  have hdd (i m : Fin 4) : ‖originalRealScalarJet g φ hφ 2 q ![v i,v m]‖ ≤ B :=
    (hD q (v i) (v m) (hv i) (hv m)).2
  have hpt (n : ℕ) (hn : n < k+1) (I : JetCoordinate n) :
      ‖(Jφ n q).ofLp I‖ ≤ 4*B*R := by
    have nle : n ≤ 2 := (Nat.le_of_lt_succ hn).trans hk
    interval_cases n
    · have hEq : (Jφ 0 q).ofLp I = φ q * (J 0 q).ofLp I := by
        simp only [Jφ,J,CovariantSobolev.weightedJet,WithLp.ofLp_toLp,one_mul]
        change F (CovariantSobolev.jetAt ad g D Tφ 0 q (fun j => v (I.1 j))) I.2 =
          φ q * F (CovariantSobolev.jetAt ad g D T 0 q (fun j => v (I.1 j))) I.2
        simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,Tφ,smul_apply,hScale]
      rw [hEq]
      exact (hProd _ _ hφB (hCoord 0 hn I)).trans (by nlinarith only [mul_nonneg hNonneg hR])
    · change (Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension at I
      have hv₁ : (fun i : Fin 1 => v (I.1 i)) = ![v (I.1 0)] := by
        funext i
        fin_cases i
        rfl
      have hEq : (Jφ 1 q).ofLp I =
          φ q * (J 1 q).ofLp I + mvfderiv (𝓡 4) φ q (v (I.1 0)) * (J 0 q).ofLp (0,I.2) := by
        rw [hBase]
        simp only [Jφ,J,CovariantSobolev.weightedJet,WithLp.ofLp_toLp,one_mul]
        let slot (A : ASDAdjoint.CovariantTensor S.bundle 0) (xs : Fin 1 → TangentSpace (𝓡 4) q) :=
          F (CovariantSobolev.jetAt ad g D A 1 q xs) I.2
        change slot Tφ (fun i => v (I.1 i)) =
          φ q * slot T (fun i => v (I.1 i)) + mvfderiv (𝓡 4) φ q (v (I.1 0)) * F (T q 0) I.2
        have hNative := congrArg (fun z => F z I.2)
          (actual_scalar_first_jet_weight_leibniz S.bundle S.adjoint g S.reference.val.val
            S.nativeAdjoint φ hφ T hT q ![v (I.1 0)])
        simp only [hAdd,hScale] at hNative
        have hp := congrArg (slot Tφ) hv₁
        have ht := congrArg (slot T) hv₁
        exact hp.trans (hNative.trans
          (congrArg (fun a => φ q * a + mvfderiv (𝓡 4) φ q (v (I.1 0)) * F (T q 0) I.2) ht.symm))
      rw [hEq]
      exact (norm_add_le _ _).trans ((add_le_add
        (hProd _ _ hφB (hCoord 1 hn I))
        (hProd _ _ (hd _) (hCoord 0 (by omega) (0,I.2)))).trans (by nlinarith only [mul_nonneg hNonneg hR]))
    · change (Fin 2 → Fin 4) × Fin ASDDomains.coefficientDimension at I
      have hv₂ : (fun i : Fin 2 => v (I.1 i)) = ![v (I.1 0), v (I.1 1)] := by
        funext i
        fin_cases i <;> rfl
      have hslot (i : Fin 4) :
          (J 1 q).ofLp (fun _ => i,I.2) = F (CovariantSobolev.jetAt ad g D T 1 q ![v i]) I.2 := by
        simp only [J,CovariantSobolev.weightedJet,WithLp.ofLp_toLp,one_mul]
        change F (CovariantSobolev.jetAt ad g D T 1 q (fun _ => v i)) I.2 = _
        have he : (fun _ : Fin 1 => v i) = ![v i] := by funext t; fin_cases t; rfl
        exact congrArg (fun xs : Fin 1 → TangentSpace (𝓡 4) q =>
          F (CovariantSobolev.jetAt ad g D T 1 q xs) I.2) he
      have hEq : (Jφ 2 q).ofLp I =
          φ q * (J 2 q).ofLp I +
            mvfderiv (𝓡 4) φ q (v (I.1 0)) * (J 1 q).ofLp (fun _ => I.1 1,I.2) +
            mvfderiv (𝓡 4) φ q (v (I.1 1)) * (J 1 q).ofLp (fun _ => I.1 0,I.2) +
            originalRealScalarJet g φ hφ 2 q ![v (I.1 0),v (I.1 1)] * (J 0 q).ofLp (0,I.2) := by
        rw [hslot,hslot,hBase]
        simp only [Jφ,J,CovariantSobolev.weightedJet,WithLp.ofLp_toLp,one_mul]
        let slot (A : ASDAdjoint.CovariantTensor S.bundle 0) (xs : Fin 2 → TangentSpace (𝓡 4) q) :=
          F (CovariantSobolev.jetAt ad g D A 2 q xs) I.2
        let t₁ := mvfderiv (𝓡 4) φ q (v (I.1 0)) *
          F (CovariantSobolev.jetAt ad g D T 1 q ![v (I.1 1)]) I.2
        let t₂ := mvfderiv (𝓡 4) φ q (v (I.1 1)) *
          F (CovariantSobolev.jetAt ad g D T 1 q ![v (I.1 0)]) I.2
        let t₃ := originalRealScalarJet g φ hφ 2 q ![v (I.1 0),v (I.1 1)] * F (T q 0) I.2
        change slot Tφ (fun i => v (I.1 i)) = φ q * slot T (fun i => v (I.1 i)) + t₁ + t₂ + t₃
        have hNative := congrArg (fun z => F z I.2)
          (original_scalar_weight_second_jet_pointwise_product S.bundle S.adjoint g S.reference.val.val
            S.nativeAdjoint φ hφ T hT q (v (I.1 0)) (v (I.1 1)))
        simp only [hAdd,hScale] at hNative
        have hp := congrArg (slot Tφ) hv₂
        have ht := congrArg (slot T) hv₂
        exact hp.trans (hNative.trans (congrArg (fun a => φ q * a + t₁ + t₂ + t₃) ht.symm))
      rw [hEq]
      calc
        _ ≤ (B*R + B*R + B*R) + B*R := (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (hProd _ _ hφB (hCoord 2 hn I))
              (hProd _ _ (hd _) (hCoord 1 (by omega) _))))
            (hProd _ _ (hd _) (hCoord 1 (by omega) _))))
          (hProd _ _ (hdd _ _) (hCoord 0 (by omega) _)))
        _ = _ := by ring
  have hCard : (Fintype.card (JetCoordinate j.val) : ℝ) ≤ N :=
    nonneg_entry_le_sum (fun i : Fin (k+1) => (Fintype.card (JetCoordinate i.val) : ℝ))
      (fun _ => Nat.cast_nonneg _) j
  calc
    ‖Jφ j.val q‖ ≤ ∑ I : JetCoordinate j.val, ‖(Jφ j.val q).ofLp I‖ := l2_product_norm_le_sum _
    _ ≤ ∑ _ : JetCoordinate j.val, 4*B*R := Finset.sum_le_sum (fun I _ => hpt j.val j.isLt I)
    _ = (Fintype.card (JetCoordinate j.val) : ℝ) * (4*B*R) := by simp
    _ ≤ N * (4*B*R) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = N * (4*B) * R := by ring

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
  S.GeometryConditions →
  ∀ (k : ℕ) (X : Submodule ℝ (ASDDomains.JetSpace μ 0 k)),
    (X : Set (ASDDomains.JetSpace μ 0 k)) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k →
    Function.Injective (fun x : X => x.val (0 : Fin (k+1))) := by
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
private theorem native_cutoff_multiplier :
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
    let hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ :=
      hw.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen));
    ∀ B : ℝ, 1 ≤ B →
    (∀ q (v u : TangentSpace (𝓡 4) q), g.tensor q v v ≤ 1 → g.tensor q u u ≤ 1 →
      ‖mvfderiv (𝓡 4) φ q v‖ ≤ B ∧ ‖originalRealScalarJet g φ hφ 2 q ![v,u]‖ ≤ B) →
    ∀ (k : ℕ), k ≤ 2 →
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
    B hB hDb k hk Core Jet j X hX
  classical
  haveI : IsClosed (X : Set Jet) := by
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
  obtain ⟨C,hC,hPt⟩ := bounded_native_jet_product S k hk φ hφ B hB (fun q => hSize q.val) hDb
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
      (fun i p => hPt T a.val.property.1 i p)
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

theorem the_actual_end_and_body_square_cutoffs_preserve_all_three_native_sobolev_domains :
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
    ∀ (k : Fin 3) (X : Submodule ℝ (Jet k.val)),
      (X : Set (Jet k.val)) = Native k.val →
      ∃ (endCut : Bool → X →L[ℝ] X) (bodyCut : X →L[ℝ] X) (C : ℝ),
        0 < C ∧ (∀ e, ‖endCut e‖ ≤ C) ∧ ‖bodyCut‖ ≤ C ∧
        let endSq := fun e => (endCut e).comp (endCut e);
        let bodySq := bodyCut.comp bodyCut;
        bodySq + endSq false + endSq true = ContinuousLinearMap.id ℝ X ∧
        (∀ e, ‖endSq e‖ ≤ C * C) ∧ ‖bodySq‖ ≤ C * C ∧
        ∀ (inputCore : Core k.val) (x : X), x.val = coreJet k.val inputCore →
          (∀ e, ∃ (aFirst aSecond : Core k.val),
            aFirst.val.val = (fun p : P => endWeight e p.val • inputCore.val.val p) ∧
            aSecond.val.val = (fun p : P => (endWeight e p.val)^2 • inputCore.val.val p) ∧
            (endCut e x).val = coreJet k.val aFirst ∧
            (endSq e x).val = coreJet k.val aSecond ∧
            (∀ p : P, p.val ∉ actualFarAmbient disk e 2 →
              aFirst.val.val p = 0 ∧ aSecond.val.val p = 0) ∧
            (∀ (z : UnitS3 × Completion.PositiveTime) (p : P),
              p.val = em e z → 3 ≤ z.2.val →
              aFirst.val.val p = inputCore.val.val p ∧ aSecond.val.val p = inputCore.val.val p)) ∧
          ∃ (aFirst aSecond : Core k.val),
            aFirst.val.val = (fun p : P => bodyWeight p.val • inputCore.val.val p) ∧
            aSecond.val.val = (fun p : P => (bodyWeight p.val)^2 • inputCore.val.val p) ∧
            (bodyCut x).val = coreJet k.val aFirst ∧
            (bodySq x).val = coreJet k.val aSecond ∧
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
  run_tac liftM (recordNativeCutoffBoundary "ACTUAL_END_AND_BODY_CUTOFFS")
  refine ⟨hχ,hζ,hχRange,hζRange,hLow,hHigh,hχSupp,hDerivSupp,hDerivCompact,
    endWeight,bodyWeight,hEndSmooth,hBodySmooth,hBodyCompact,hEndRange,hBodyRange,hAtEnd,
    hOutside,hSquares,hBodySupp,hEndSupp,?_⟩

  let W : Option Bool → M → ℝ
    | none => bodyWeight
    | some e => endWeight e
  let profile : Option Bool → Bool → ℝ → ℝ
    | none, _ => ζ
    | some side, e => if side = e then χ else fun _ => 0
  have hw (i : Option Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (W i) := by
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
  have hpSmooth (i : Option Bool) (e : Bool) : ContDiff ℝ ∞ (profile i e) := by
    cases i with
    | none => exact hζ
    | some side =>
        change ContDiff ℝ ∞ (if side = e then χ else fun _ => 0)
        split_ifs
        · exact hχ
        · exact contDiff_const
  have hpValue (i : Option Bool) (e : Bool) (z : UnitS3 × Completion.PositiveTime) :
      W i (em e z) = profile i e z.2.val := by
    cases i with
    | none => exact (hAtEnd e z).2.2
    | some side =>
        by_cases he : side = e
        · subst side
          simpa only [W,profile,ite_eq_left rfl] using (hAtEnd e z).1
        · have he' : side = !e := by
            cases side <;> cases e
            · exact (he rfl).elim
            · rfl
            · rfl
            · exact (he rfl).elim
          simp only [W,profile,ite_eq_right he]
          rw [he']
          exact (hAtEnd e z).2.1
  obtain ⟨Bχ,hBχ,hχDer⟩ := plateau_derivatives_bounded χ hχ 0 1
    (fun t ht => (hLow t ht).1) (fun t ht => (hHigh t ht).1)
  obtain ⟨Bζ,hBζ,hζDer⟩ := plateau_derivatives_bounded ζ hζ 1 0
    (fun t ht => (hLow t ht).2) (fun t ht => (hHigh t ht).2)
  let B := max Bχ Bζ
  have hB : 1 ≤ B := hBχ.trans (le_max_left _ _)
  have hpBound (i : Option Bool) (e : Bool) (t : ℝ) :
      ‖deriv (profile i e) t‖ ≤ B ∧ ‖deriv (deriv (profile i e)) t‖ ≤ B := by
    cases i with
    | none =>
        exact ⟨(hζDer t).1.trans (le_max_right _ _), (hζDer t).2.trans (le_max_right _ _)⟩
    | some side =>
        by_cases he : side = e
        · simp only [profile,ite_eq_left he]
          exact ⟨(hχDer t).1.trans (le_max_left _ _), (hχDer t).2.trans (le_max_left _ _)⟩
        · have hzero : deriv (fun _ : ℝ => (0 : ℝ)) = (fun _ => 0) := by
            funext z
            simp
          simp only [profile,ite_eq_right he,hzero,norm_zero]
          exact ⟨zero_le_one.trans hB,zero_le_one.trans hB⟩

  run_tac liftM (recordNativeCutoffBoundary "PUBLIC_PROFILE_BOUNDS")
  let U (e : Bool) : Set P := (Subtype.val : P → M) ⁻¹'
    (em e '' {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val})
  have hUOpen (e : Bool) : IsOpen (U e) := by
    have hUnion :
        em e '' {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val} =
          ⋃ b : ℝ, em e '' {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val ∧ z.2.val < b} := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact mem_iUnion.mpr ⟨z.2.val+1, z, ⟨hz,lt_add_of_pos_right _ one_pos⟩, rfl⟩
      · intro hx
        obtain ⟨b,z,hz,rfl⟩ := mem_iUnion.mp hx
        exact ⟨z,hz.1,rfl⟩
    change IsOpen ((Subtype.val : P → M) ⁻¹' (em e '' {z | 1 < z.2.val}))
    rw [hUnion]
    exact (isOpen_iUnion (fun b => original_actual_ambient_end_open_slab_isOpen G e 1 b)).preimage
      continuous_subtype_val
  have hU (e : Bool) (q : P) : q ∈ U e ↔
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q := by
    change q.val ∈ em e '' {z | 1 < z.2.val} ↔ _
    constructor
    · rintro ⟨z,hz,hEq⟩
      have hOff : em e z ∉ range (Completion.surfaceMap disk) := hEq.symm ▸ q.property
      exact ⟨z,hOff,hz,Subtype.ext hEq⟩
    · rintro ⟨z,_,hz,hEq⟩
      exact ⟨z,hz,congrArg Subtype.val hEq⟩
  let Outside : Set P := ((Subtype.val : P → M) ⁻¹'
    (actualFarAmbient disk false 2 ∪ actualFarAmbient disk true 2))ᶜ
  have hOutsideOpen : IsOpen Outside := by
    exact (((actualFarAmbient_isClosed disk false 2 (by norm_num)).union
      (actualFarAmbient_isClosed disk true 2 (by norm_num))).preimage continuous_subtype_val).isOpen_compl
  have hOut (q : P) (hq : ∀ e, q ∉ U e) : q ∈ Outside := by
    change q.val ∉ actualFarAmbient disk false 2 ∪ actualFarAmbient disk true 2
    have hNot (e : Bool) : q.val ∉ actualFarAmbient disk e 2 := by
      intro hfar
      obtain ⟨z,hz,he⟩ := (actualFarAmbient_iff_end_coordinates disk e 2 (by norm_num) q.val).mp hfar
      exact hq e ⟨z,lt_of_lt_of_le (by norm_num) hz,he⟩
    exact fun hp => hp.elim (hNot false) (hNot true)
  have hOutsideEnd (q : P) (hq : q ∈ Outside) (e : Bool) : endWeight e q.val = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hf := hEndSupp e ht
    change q.val ∉ actualFarAmbient disk false 2 ∪ actualFarAmbient disk true 2 at hq
    cases e
    · exact hq (Or.inl hf)
    · exact hq (Or.inr hf)
  have hOutsideBody (q : P) (hq : q ∈ Outside) : bodyWeight q.val = 1 := by
    have hr := hBodyRange q.val
    have hp := hSquares q.val
    simp only [hOutsideEnd q hq false,hOutsideEnd q hq true,zero_pow (by decide : 2 ≠ 0),add_zero] at hp
    nlinarith only [hp,hr.1,hr.2,mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]

  run_tac liftM (recordNativeCutoffBoundary "PUBLIC_OPEN_GERMS")
  let φ (i : Option Bool) (q : P) := W i q.val
  have hφ (i : Option Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (φ i) :=
    (hw i).comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hCoef (i : Option Bool) := native_scalar_profile_unit_bounds S hGeom U hUOpen hU
    (φ i) (hφ i) (profile i) B (zero_le_one.trans hB) (hpSmooth i)
    (fun e z hz _ => hpValue i e z) (hpBound i)
    (fun q hq => by
      cases i with
      | none => exact ⟨Outside,1,hOutsideOpen,hOut q hq,fun p hp => hOutsideBody p hp⟩
      | some e => exact ⟨Outside,0,hOutsideOpen,hOut q hq,fun p hp => hOutsideEnd p hp e⟩)

  intro k X hX
  run_tac liftM (recordNativeCutoffBoundary "ACTUAL_PHYSICAL_PROFILE_BOUNDS")
  have hk : k.val ≤ 2 := by omega
  have hOps (i : Option Bool) := native_cutoff_multiplier S hGeom hAdj hTan (W i) (hw i)
    (hLift i) (hWBound i) B hB (hCoef i) k.val hk X hX
  choose cut hCut using hOps
  run_tac liftM (recordNativeCutoffBoundary "ACTUAL_NATIVE_CUTOFF_MAPS")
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
  let n₀ : Fin (k.val+1) := 0
  have hTwice (i : Option Bool) (a : Core k.val) (x : X) (hx : x.val = coreJet k.val a) :
      ∃ aFirst aSecond : Core k.val,
        aFirst.val.val = (fun q : P => W i q.val • a.val.val q) ∧
        aSecond.val.val = (fun q : P => (W i q.val)^2 • a.val.val q) ∧
        (cut i x).val = coreJet k.val aFirst ∧
        ((cut i).comp (cut i) x).val = coreJet k.val aSecond ∧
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
  run_tac liftM (recordNativeCutoffBoundary "PUBLIC_CORE_SQUARES")
  let inCore (a : Core k.val) : X := ⟨coreJet k.val a,by
    change coreJet k.val a ∈ (X : Set (Jet k.val))
    rw [hX]
    exact subset_closure ⟨a,rfl⟩⟩
  have hDense : DenseRange inCore := by
    intro x
    rw [closure_subtype]
    have hImage : Subtype.val '' range inCore = range (coreJet k.val) := by
      ext z
      constructor
      · rintro ⟨x,⟨a,rfl⟩,h⟩
        exact ⟨a,h⟩
      · rintro ⟨a,rfl⟩
        exact ⟨inCore a,⟨a,rfl⟩,rfl⟩
    rw [hImage]
    change x.val ∈ Native k.val
    rw [← hX]
    exact x.property
  run_tac liftM (recordNativeCutoffBoundary "PUBLIC_DENSE_CORE")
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
    apply (native_zero_projection_injective S hGeom k.val X hX)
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

  run_tac liftM (recordNativeCutoffBoundary "PUBLIC_PARTITION")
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
      have hOne : endWeight e q.val = 1 := by rw [hq,(hAtEnd e z).1,(hHigh z.2.val ht).1]
      rw [hFirst,hSecond]
      simp only [W,hOne,one_pow,one_smul,and_self]
  · obtain ⟨aFirst,aSecond,hFirst,hSecond,hFirstJet,hSecondJet,_⟩ := hTwice none a x hx
    refine ⟨aFirst,aSecond,hFirst,hSecond,hFirstJet,hSecondJet,?_⟩
    intro q hq
    have hz : bodyWeight q.val = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => (not_le_of_gt hq) (hBodySupp ht))
    rw [hFirst,hSecond]
    simp only [W,hz,zero_smul,zero_pow (by decide : 2 ≠ 0),and_self]

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquarePartitionActsOnTheSameNativeSobolevJets
