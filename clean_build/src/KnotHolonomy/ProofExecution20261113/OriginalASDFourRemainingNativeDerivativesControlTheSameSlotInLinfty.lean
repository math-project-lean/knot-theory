import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalSobolevBounds

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1480:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_70773549e654_B1480_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem rank_add (p j m : ℕ) :
    CovariantSobolev.tensorRank (CovariantSobolev.tensorRank p j) m =
      CovariantSobolev.tensorRank p (j+m) := by
  induction m with
  | zero => simp [CovariantSobolev.tensorRank]
  | succ m ih =>
    change CovariantSobolev.tensorRank (CovariantSobolev.tensorRank p j) m + 1 =
      CovariantSobolev.tensorRank p (j+m) + 1
    rw [ih]

private def coordinateTransport {a b r : ℕ} (h : a = b) :
    EuclideanSpace ℝ ((Fin b → Fin 4) × Fin r) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ((Fin a → Fin 4) × Fin r) := by
  subst b
  exact LinearIsometryEquiv.refl ℝ _

private theorem coordinateTransport_apply {a b r : ℕ} (h : a = b)
    (x : EuclideanSpace ℝ ((Fin b → Fin 4) × Fin r)) (i : (Fin a → Fin 4) × Fin r) :
    coordinateTransport h x i = x ((fun t => i.1 (Fin.cast h.symm t)), i.2) := by
  subst b
  rfl

private theorem norm_selected_slots {ι κ : Type} [Fintype ι] [Fintype κ]
    {A : ι → Type*} {B : κ → Type*}
    [∀ i, NormedAddCommGroup (A i)] [∀ j, NormedAddCommGroup (B j)]
    (e : ι ↪ κ) (a : PiLp 2 A) (b : PiLp 2 B)
    (h : ∀ i, ‖a.ofLp i‖ = ‖b.ofLp (e i)‖) : ‖a‖ ≤ ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg a) (norm_nonneg b)).mp
  rw [PiLp.norm_sq_eq_of_L2 A, PiLp.norm_sq_eq_of_L2 B]
  calc
    (∑ i, ‖a.ofLp i‖^2) = ∑ i, ‖b.ofLp (e i)‖^2 :=
      Finset.sum_congr rfl fun i _ => by rw [h]
    _ = ∑ j ∈ Finset.univ.map e, ‖b.ofLp j‖^2 := (Finset.sum_map Finset.univ e (fun j : κ => ‖b.ofLp j‖^2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)

private theorem bounded_read_from_core
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : Submodule ℝ H) (R : Set H) (hX : (X : Set H) ⊆ closure R)
    (proj : H →L[ℝ] Lp F 2 μ) (A : ℝ≥0∞) (hA : A ≠ ⊤)
    (hCore : ∀ z ∈ R, eLpNorm (proj z) ∞ μ ≤ A * ENNReal.ofReal ‖z‖) :
    ∃ read : X →L[ℝ] Lp F ∞ μ, ‖read‖ ≤ 2*A.toReal+1 ∧
      ∀ x, (fun q : P => read x q) =ᵐ[μ] fun q => proj x.val q := by
  have hBound (x : X) : eLpNorm (proj x.val) ∞ μ ≤ A * ENNReal.ofReal (2*‖x‖) := by
    by_cases hx : x = 0
    · subst x
      change eLpNorm (proj 0) ∞ μ ≤ A * ENNReal.ofReal (2*‖(0 : X)‖)
      rw [map_zero, eLpNorm_congr_ae (Lp.coeFn_zero F 2 μ), eLpNorm_zero]
      exact bot_le
    obtain ⟨seq,hseq,hconv⟩ := mem_closure_iff_seq_limit.mp (hX x.property)
    have hN : ‖x.val‖ < 2*‖x‖ := by
      change ‖x‖ < 2*‖x‖
      have hp := norm_pos_iff.mpr hx
      linarith
    have hSmall : ∀ᶠ n in atTop, ‖seq n‖ < 2*‖x‖ :=
      ((continuous_norm.tendsto _).comp hconv).eventually (Iio_mem_nhds hN)
    apply original_L2_limit_retains_eventual_Linfty_bound μ (fun n => proj (seq n))
      (proj x.val) _ ((proj.continuous.tendsto _).comp hconv)
    filter_upwards [hSmall] with n hn
    exact (hCore (seq n) (hseq n)).trans (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal hn.le) A)
  have hFinite (x : X) : A * ENNReal.ofReal (2*‖x‖) ≠ ⊤ :=
    ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top
  have hMem (x : X) : MemLp (fun q => proj x.val q) ∞ μ := by
    rw [memLp_iff]
    exact (hBound x).trans_lt (lt_top_iff_ne_top.mpr (hFinite x))
  let val (x : X) := (hMem x).toLp (fun q => proj x.val q)
  have hRead (x : X) : (fun q => val x q) =ᵐ[μ] fun q => proj x.val q := (hMem x).coeFn_toLp
  have hReadAdd (x y : X) : val (x+y) = val x + val y := by
    apply Lp.ext
    filter_upwards [hRead (x+y), hRead x, hRead y, Lp.coeFn_add (val x) (val y),
      Lp.coeFn_add (proj x.val) (proj y.val)] with q hxy hx hy hout hin
    change val (x+y) q = (val x + val y) q
    change val (x+y) q = proj (x+y).val q at hxy
    rw [hxy, hout]
    change proj (x.val + y.val) q = val x q + val y q
    rw [map_add, hin, hx, hy]
    rfl
  have hReadSmul (t : ℝ) (x : X) : val (t • x) = t • val x := by
    apply Lp.ext
    filter_upwards [hRead (t • x), hRead x, Lp.coeFn_smul t (val x),
      Lp.coeFn_smul t (proj x.val)] with q htx hx hout hin
    change val (t • x) q = (t • val x) q
    change val (t • x) q = proj (t • x).val q at htx
    rw [htx, hout]
    change proj (t • x.val) q = t • val x q
    rw [map_smul, hin, hx]
    rfl
  let L : X →ₗ[ℝ] Lp F ∞ μ :=
    { toFun := val
      map_add' := hReadAdd
      map_smul' := hReadSmul }
  have hNorm (x : X) : ‖L x‖ ≤ (2*A.toReal+1)*‖x‖ := by
    change ‖(hMem x).toLp (fun q => proj x.val q)‖ ≤ _
    rw [Lp.norm_toLp]
    calc
      _ ≤ (A * ENNReal.ofReal (2*‖x‖)).toReal :=
        ENNReal.toReal_mono (hFinite x) (hBound x)
      _ = (2*A.toReal)*‖x‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*‖x‖)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x)
  exact ⟨L.mkContinuous _ hNorm, L.mkContinuous_norm_le (by positivity) hNorm, hRead⟩

run_cmd recordBoundary "EXACT_LINFTY_READ_FROM_THE_SAME_L2_CLOSURE"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_native_sobolev_slot_with_four_remaining_derivatives_has_a_bounded_Linfty_read :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let μ := S.measure;
  S.GeometryConditions →
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let r := ASDDomains.coefficientDimension;
  let Z := fun p j : ℕ => CovariantSobolev.JetValue (n := 4) (r := r) p j;
  ∀ (q₀ : P) (degree j : ℕ), ∃ C > (0 : ℝ),
    ∀ (k : ℕ) (hk : j+4 ≤ k),
      let Jet := ASDDomains.JetSpace μ degree k;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref degree k;
      let i : Fin (k+1) := ⟨j,by omega⟩;
      ∀ X : Submodule ℝ Jet, (X : Set Jet) = Native →
        ∃ Read : X →L[ℝ] Lp (Z degree j) ∞ μ,
          ‖Read‖ ≤ C ∧
          ∀ x, (fun q : P => Read x q) =ᵐ[μ] fun q => x.val.ofLp i q := by
  classical
  intro K disk ν omega S G P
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
  intro μ hGeom E J g Aref Dref r Z q₀ degree j
  let rank := CovariantSobolev.tensorRank degree j
  obtain ⟨A,hA,hPoint⟩ := same_original_raw_has_global_uniform_original_core_H4_bound
    S hGeom q₀ rank 4 le_rfl
  refine ⟨2*A.toReal+1,by positivity,?_⟩
  intro k hk Jet Native i X hX
  let Core (p order : ℕ) := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p order
  let jet (p order : ℕ) (a : Core p order) := ASDDomains.jetMap E J S.atlas g μ Aref Dref p order a
  let value {p : ℕ} (T : ASDAdjoint.CovariantTensor E p) (m : ℕ) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) T m
  let R := range (jet degree k)
  let proj : Jet →L[ℝ] Lp (Z degree j) 2 μ :=
    PiLp.proj 2 (fun t : Fin (k+1) => Lp (Z degree t.val) 2 μ) i
  have hX' : (X : Set Jet) ⊆ closure R := by
    rw [hX]
    exact Subset.rfl
  apply bounded_read_from_core μ X R hX' proj A hA
  rintro _ ⟨a,rfl⟩
  let T : ASDAdjoint.CovariantTensor E degree := a.val.val
  let U : ASDAdjoint.CovariantTensor E rank :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T a.val.property.1 j
  have hU : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel U :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T a.val.property.1 j
  obtain ⟨hOrb,hNested⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDNativeOrbifoldTensorsHaveAllTheirNestedCovariantJets.the_original_higher_covariant_tensor_is_orbifold_smooth_and_its_nested_jets_are_the_same_original_slots
      S hGeom degree T a.val.property.1 a.property j
  let shift : Fin 5 ↪ Fin (k+1) :=
    ⟨fun m => ⟨j+m.val, by omega⟩, fun a b h => Fin.ext (by
      have he := congrArg Fin.val h
      change j+a.val = j+b.val at he
      exact Nat.add_left_cancel he)⟩
  let perm (m : ℕ) : Z degree (j+m) ≃ₗᵢ[ℝ] Z rank m := coordinateTransport (rank_add degree j m)
  have hFun (m : ℕ) : value U m = (perm m) ∘ value T (j+m) := by
    funext q
    apply PiLp.ext
    intro t
    change value U m q t = coordinateTransport (rank_add degree j m) (value T (j+m) q) t
    rw [coordinateTransport_apply]
    exact hNested m q t
  have hMem (m : Fin 5) : MemLp (value U m.val) 2 μ := by
    rw [hFun m.val]
    exact (perm m.val).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (a.val.property.2 (shift m))
  let c : Core rank 4 := ⟨⟨U,hU,hMem⟩,hOrb⟩
  have hSlotNorm (m : Fin 5) : ‖(jet rank 4 c).ofLp m‖ = ‖(jet degree k a).ofLp (shift m)‖ := by
    change ‖(hMem m).toLp (value U m.val)‖ =
      ‖(a.val.property.2 (shift m)).toLp (value T (j+m.val))‖
    rw [Lp.norm_toLp, Lp.norm_toLp]
    congr 1
    refine eLpNorm_congr_norm_ae (hMem m).aestronglyMeasurable
      (a.val.property.2 (shift m)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [congrFun (hFun m.val) q]
    exact (perm m.val).norm_map _
  have hNorm : ‖jet rank 4 c‖ ≤ ‖jet degree k a‖ :=
    norm_selected_slots shift (jet rank 4 c) (jet degree k a) hSlotNorm
  run_tac liftM (recordBoundary "SAME_ORBIFOLD_TENSOR_AND_FOUR_REINDEXED_MEASURED_DERIVATIVES")
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (proj _))]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  have hAE : (fun q : P => proj (jet degree k a) q) =ᵐ[μ] value T j :=
    (a.val.property.2 i).coeFn_toLp
  filter_upwards [hAE] with q hq
  have hRead := congrFun (original_smooth_native_jet_readout_is_actual_weighted_jet E J g
    Aref Dref T a.val.property.1 j) q
  change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q
    ASDDomains.coefficientBasis (U q) = value T j q at hRead
  change ‖proj (jet degree k a) q‖ₑ ≤ _
  rw [hq, ← hRead]
  exact (hPoint c q).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hNorm) A)

run_cmd recordBoundary "ACTUAL_NATIVE_SLOT_READ_IS_BOUNDED_UNIFORMLY_IN_DOMAIN_ORDER"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFourRemainingNativeDerivativesControlTheSameSlotInLinfty
