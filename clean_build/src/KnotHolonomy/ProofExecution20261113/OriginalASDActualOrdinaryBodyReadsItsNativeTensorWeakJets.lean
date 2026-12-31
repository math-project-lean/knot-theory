import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
import KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenOrdinaryBodyShowsItsNativeCoordinateRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyReadsItsNativeTensorWeakJets

universe u

open private matrixLift matrixLift_apply matrixLift_smooth inverse_entry_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
open private jet_add jet_smul jet_smooth jet_eqOn local_weak pair_continuous finite_word_upper shorter_norm_sum
  ae_eq_from_two_lp_limits bounded_read_on_native_closure aeOnQ from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets
open private compact_density_comparison measurable_chart_piecewise l2_energy from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

private abbrev Coords := Model 4
private abbrev Axis := Fin 4
private abbrev direction (i : Axis) : Coords := EuclideanSpace.single i (1 : ℝ)

section OrderedAffineRecovery

variable (p : ℕ) (W : ℕ → Type) [∀ k, NormedAddCommGroup (W k)] [∀ k, NormedSpace ℝ (W k)]

private abbrev Slots (n : ℕ) := (j : Fin (n+1)) → W (CovariantSobolev.tensorRank p j.val)

private def dropSlots (n : ℕ) : Slots p W (n+1) →L[ℝ] Slots p W n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.castSucc

private def adjacentSlots (n : ℕ) (j : Fin (n+1)) : Slots p W (n+1) →L[ℝ]
    W (CovariantSobolev.tensorRank p j.val) × W (CovariantSobolev.tensorRank p j.val + 1) :=
  (ContinuousLinearMap.proj j.castSucc).prod (ContinuousLinearMap.proj j.succ)

private def assembleSlots (n : ℕ) :
    ((j : Fin (n+1)) → Slots p W (n+1) →L[ℝ] W (CovariantSobolev.tensorRank p j.val)) →L[ℝ]
      Slots p W (n+1) →L[ℝ] Slots p W n :=
  let assemble : ((j : Fin (n+1)) → Slots p W (n+1) →L[ℝ] W (CovariantSobolev.tensorRank p j.val)) →ₗ[ℝ]
      Slots p W (n+1) →L[ℝ] Slots p W n :=
    { toFun := ContinuousLinearMap.pi
      map_add' := by intro f g; ext x i; rfl
      map_smul' := by intro c f; ext x i; rfl }
  assemble.mkContinuous 1 fun f => by
    change ‖ContinuousLinearMap.pi f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact ContinuousLinearMap.norm_pi_le_of_le (norm_le_pi_norm f) (norm_nonneg f)

variable (D : (k : ℕ) → Axis → Coords → (W k × W (k+1)) →L[ℝ] W k)

private def slotDerivative (n : ℕ) (i : Axis) (z : Coords) : Slots p W (n+1) →L[ℝ] Slots p W n :=
  assembleSlots p W n fun j => (D (CovariantSobolev.tensorRank p j.val) i z).comp (adjacentSlots p W n j)

variable (B : Coords → W p →L[ℝ] W p)

/-- The zeroth change of tangent frame and the higher recovered derivatives use a single recurrence. -/
private def orderedRecovery : (n : ℕ) → (Fin n → Axis) → Coords → Slots p W n →L[ℝ] W p
  | 0, _, z => (B z).comp (ContinuousLinearMap.proj (0 : Fin 1))
  | n+1, word, z =>
    let A := orderedRecovery n (Fin.tail word)
    (A z).comp (slotDerivative p W D n (word 0) z) +
      (fderiv ℝ A z (direction (word 0))).comp (dropSlots p W n)

private theorem orderedRecovery_smooth {U : Set Coords} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) (hD : ∀ k i, ContDiffOn ℝ ∞ (D k i) U) :
    ∀ n i, ContDiffOn ℝ ∞ (orderedRecovery p W D B n i) U := by
  intro n
  induction n with
  | zero => intro i; exact hB.clm_comp contDiffOn_const
  | succ n ih =>
    intro i
    let A := orderedRecovery p W D B n (Fin.tail i)
    have hA : ContDiffOn ℝ ∞ A U := ih (Fin.tail i)
    have hDeriv : ContDiffOn ℝ ∞ (slotDerivative p W D n (i 0)) U :=
      (assembleSlots p W n).contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun j => (hD _ _).clm_comp contDiffOn_const)
    have hADeriv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ A z (direction (i 0))) U :=
      (hA.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    change ContDiffOn ℝ ∞ (fun z => (A z).comp (slotDerivative p W D n (i 0) z) +
      (fderiv ℝ A z (direction (i 0))).comp (dropSlots p W n)) U
    exact (hA.clm_comp hDeriv).add (hADeriv.clm_comp contDiffOn_const)

private abbrev ordered {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (word : List Axis) (f : Coords → F) : Coords → F :=
  word.foldr (fun i (g : Coords → F) x => fderiv ℝ g x (direction i)) f

private theorem orderedRecovery_value {U : Set Coords} (hU : IsOpen U)
    (hA : ∀ n i, ContDiffOn ℝ ∞ (orderedRecovery p W D B n i) U)
    (f : (j : ℕ) → Coords → W (CovariantSobolev.tensorRank p j))
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) U)
    (hD : ∀ j i z, z ∈ U → D (CovariantSobolev.tensorRank p j) i z (f j z, f (j+1) z) =
      fderiv ℝ (f j) z (direction i)) :
    ∀ n (i : Fin n → Axis) z, z ∈ U →
      orderedRecovery p W D B n i z (fun j => f j.val z) = ordered (List.ofFn i) (fun x => B x (f 0 x)) z := by
  intro n
  induction n with
  | zero =>
    intro i z _hz
    change B z (f 0 z) = ordered (List.ofFn i) (fun x => B x (f 0 x)) z
    rw [List.ofFn_zero]
    rfl
  | succ n ih =>
    intro i z hz
    let A := orderedRecovery p W D B n (Fin.tail i)
    let P : Coords → Slots p W n := fun x j => f j.val x
    let Q : Slots p W (n+1) := fun j => f j.val z
    let v := direction (i 0)
    have hN := hU.mem_nhds hz
    have hfD (j : ℕ) : DifferentiableAt ℝ (f j) z := ((hf j).contDiffAt hN).differentiableAt (by simp)
    have hPD : DifferentiableAt ℝ P z := differentiableAt_pi.2 fun j => hfD j.val
    have hAD : DifferentiableAt ℝ A z := ((hA n (Fin.tail i)).contDiffAt hN).differentiableAt (by simp)
    have hDrop : dropSlots p W n Q = P z := rfl
    have hBloc : slotDerivative p W D n (i 0) z Q = fderiv ℝ P z v := by
      have hDP : fderiv ℝ P z = ContinuousLinearMap.pi (fun j : Fin (n+1) => fderiv ℝ (f j.val) z) :=
        fderiv_pi (fun j => hfD j.val)
      rw [hDP]
      funext j
      exact hD j.val (i 0) z hz
    have hEq : ordered (List.ofFn (Fin.tail i)) (fun x => B x (f 0 x)) =ᶠ[𝓝 z] fun x => A x (P x) := by
      filter_upwards [hN] with x hx; exact (ih (Fin.tail i) x hx).symm
    rw [show List.ofFn i = i 0 :: List.ofFn (Fin.tail i) from List.ofFn_succ]
    change A z (slotDerivative p W D n (i 0) z Q) + (fderiv ℝ A z v) (dropSlots p W n Q) =
      fderiv ℝ (ordered (List.ofFn (Fin.tail i)) (fun x => B x (f 0 x))) z v
    rw [hEq.fderiv_eq, hDrop, hBloc, (hAD.hasFDerivAt.clm_apply hPD.hasFDerivAt).fderiv]
    rfl

end OrderedAffineRecovery

/-- The pointwise coefficient bound transports to the measured energy on the very same chart. -/
private theorem transported_energy {A P F I : Type*} [MeasurableSpace A] [MeasurableSpace P]
    [Fintype I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Z : I → Type*} [∀ i, NormedAddCommGroup (Z i)]
    {flat phys : Measure A} {μ : Measure P} {q : A → P}
    (hq : MeasurePreserving q phys μ) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hDom : flat ≤ c • phys)
    {B : ℝ} (hB : 0 ≤ B) (v : ∀ i, P → Z i) (hv : ∀ i, MemLp (v i) 2 μ)
    (f : A → F) (hf : AEStronglyMeasurable f flat)
    (hPoint : ∀ᵐ z ∂flat, ‖f z‖ ≤ B * ∑ i, ‖v i (q z)‖) :
    ∃ hm : MemLp f 2 flat, ‖hm.toLp f‖ ^ 2 ≤
      (B ^ 2 * (Fintype.card I : ℝ) * c.toReal) * ∑ i, ∫ y, ‖v i y‖ ^ 2 ∂μ := by
  let a (i : I) (y : P) := ‖v i y‖ ^ 2
  have ha (i : I) : Integrable (a i) μ :=
    (memLp_two_iff_integrable_sq_norm (hv i).aestronglyMeasurable).mp (hv i)
  have hap (i : I) : Integrable (a i ∘ q) phys :=
    (hq.map_eq.symm ▸ ha i).comp_measurable hq.measurable
  have haf (i : I) : Integrable (a i ∘ q) flat :=
    ((hap i).smul_measure hc).mono_measure hDom
  let C := B ^ 2 * (Fintype.card I : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let H (z : A) := C * ∑ i, a i (q z)
  have hH : Integrable H flat := (integrable_finsetSum _ (fun i _ => haf i)).const_mul C
  have hSq : ∀ᵐ z ∂flat, ‖f z‖ ^ 2 ≤ H z := by
    filter_upwards [hPoint] with z hz
    have hR : 0 ≤ B * ∑ i, ‖v i (q z)‖ := mul_nonneg hB (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hPower := (sq_le_sq₀ (norm_nonneg _) hR).mpr hz
    have hCS : (∑ i, ‖v i (q z)‖) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖v i (q z)‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) (fun i => ‖v i (q z)‖)
    rw [mul_pow] at hPower
    exact hPower.trans ((mul_le_mul_of_nonneg_left hCS (sq_nonneg B)).trans_eq (by simp only [H, C, a, mul_assoc]))
  have hInt : Integrable (fun z => ‖f z‖ ^ 2) flat :=
    hH.mono' (hf.norm.pow 2) (hSq.mono fun z hz => (Real.norm_of_nonneg (sq_nonneg ‖f z‖)).symm ▸ hz)
  let hm := (memLp_two_iff_integrable_sq_norm hf).mpr hInt
  refine ⟨hm, ?_⟩
  have hLp : ‖hm.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂flat := by
    rw [l2_energy]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun z hz => congrArg (fun v : F => ‖v‖ ^ 2) hz)
  have hSlot (i : I) : (∫ z, a i (q z) ∂flat) ≤ c.toReal * ∫ y, a i y ∂μ := by
    calc
      _ ≤ ∫ z, a i (q z) ∂(c • phys) :=
        integral_mono_measure hDom (Eventually.of_forall fun _ => sq_nonneg _) ((hap i).smul_measure hc)
      _ = c.toReal * ∫ z, a i (q z) ∂phys := by rw [integral_smul_measure]; rfl
      _ = _ := by rw [← integral_map hq.measurable.aemeasurable (hq.map_eq.symm ▸ (ha i).aestronglyMeasurable), hq.map_eq]
  calc
    _ = ∫ z, ‖f z‖ ^ 2 ∂flat := hLp
    _ ≤ ∫ z, H z ∂flat := integral_mono_ae hInt hH hSq
    _ = C * ∑ i, ∫ z, a i (q z) ∂flat := by
      change (∫ z, C * ∑ i, a i (q z) ∂flat) = _
      rw [integral_const_mul]
      exact congrArg (C * ·) (integral_finsetSum Finset.univ (fun i _ => haf i))
    _ ≤ C * (c.toReal * ∑ i, ∫ y, a i y ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hSlot i
    _ = _ := by dsimp [C, a]; ring

/-- This continuous function is exactly the energy of every restricted native slot. -/
private theorem continuous_restricted_energy {P I : Type*} [MeasurableSpace P] [Fintype I]
    {Z : I → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, InnerProductSpace ℝ (Z i)]
    (μ : Measure P) (T : Set P) :
    ∃ E : PiLp 2 (fun i => Lp (Z i) 2 μ) → ℝ, Continuous E ∧
      ∀ x, E x = (∑ i : I, ∫ y in T, ‖x.ofLp i y‖ ^ 2 ∂μ) ∧ E x ≤ ‖x‖ ^ 2 := by
  have hLe : μ.restrict T ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using Measure.restrict_le_self (s := T)
  let cut (i : I) : Lp (Z i) 2 μ →L[ℝ] Lp (Z i) 2 (μ.restrict T) := Lp.LpToLpOfMeasureLeSMul (by simp) hLe
  let E (x : PiLp 2 (fun i => Lp (Z i) 2 μ)) : ℝ := ∑ i, ‖cut i (x.ofLp i)‖ ^ 2
  refine ⟨E, continuous_finsetSum _ (fun i _ => (((cut i).continuous.comp
    (PiLp.continuous_apply 2 _ i)).norm.pow 2)), fun x => ?_⟩
  have hE : E x = ∑ i : I, ∫ y in T, ‖x.ofLp i y‖ ^ 2 ∂μ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [l2_energy]
    exact integral_congr_ae ((Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hLe (x.ofLp i)).mono
      fun y hy => congrArg (fun v : Z i => ‖v‖ ^ 2) hy)
  refine ⟨hE, ?_⟩
  rw [hE, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i _
  rw [l2_energy]
  exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (x.ofLp i))).mp
    (Lp.memLp (x.ofLp i))) (Eventually.of_forall fun y => sq_nonneg ‖x.ofLp i y‖)

private def expectedType : Prop :=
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →

  let Aref := S.reference.val.val;
  let vol := (volume : Measure (Model 4));
  let V := Model 4;
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := AdjointTensorChartReadout.chartDomain E J a₀;
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
    let ΩO := c.source ∩ c ⁻¹' (coord '' O);
    let flat := vol.restrict O;
    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
    IsOpen Uhat → IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
    Uhat ⊆ coord ⁻¹' U →
    ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
    Measure.map qMap phys = μ.restrict ΩO →
    let dir := fun (x : V) (i : Fin 4) => mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    ∀ (p k : ℕ),
      let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0;
      let I := TensorHSReadout.Index 4 (Module.finrank ℝ ad) p;
      let F := EuclideanSpace ℝ I;
      let Tensor := ASDAdjoint.CovariantTensor E p;
      let Jet := ASDDomains.JetSpace μ p k;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
          ad g q ASDDomains.coefficientBasis (T q);
      let literal := fun (T : Tensor) (x : V) =>
        (WithLp.toLp 2 (fun i : I => b.repr
          (fiber x (T (qMap x) (fun j => dir x (i.1 j)))) i.2) : F);
      let δ := fun (i : Fin 4) (f : V → F) (x : V) => fderiv ℝ f x (d i);
      let iter := fun (word : List (Fin 4)) (f : V → F) => word.foldr δ f;
      ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
        ∃ (D : ℝ) (change₀ : V → Z →L[ℝ] F)
          (read : List (Fin 4) → X →L[ℝ] Lp F 2 flat),
          0 < D ∧
          (∀ x ∈ O, ∀ T : Tensor, change₀ x (native0 T (qMap x)) = literal T x) ∧
          (∀ x : X, (fun z : V => read [] x z) =ᵐ[phys]
            fun z => change₀ z (x.val.ofLp 0 (qMap z))) ∧
          (∀ word, word.length ≤ k → ∀ x : X, ‖read word x‖ ^ 2 ≤
            D * ∑ j : Fin (k+1), ∫ q in ΩO, ‖x.val.ofLp j q‖ ^ 2 ∂μ) ∧
          (∀ (T : Core) (x : X),
            x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref p k T →
            ContDiffOn ℝ ∞ (literal T.val.val) O ∧
            ∀ word, word.length ≤ k →
              (fun z : V => read word x z) =ᵐ[flat] iter word (literal T.val.val)) ∧
          (∀ (x : X) (word : List (Fin 4)) (i : Fin 4), word.length < k →
            ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
              (∫ z : V, inner ℝ (read (i :: word) x z) (v z) ∂flat) =
                -(∫ z : V, inner ℝ (read word x z) (δ i v z) ∂flat)) ∧
          ∀ (x : X) word, word.length ≤ k →
            ∃ f : Lp F 2 phys, (fun z : V => f z) =ᵐ[phys] fun z => read word x z

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- Ordered weak derivatives in the physical affine chart from the same completed native jets. -/
theorem the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank : expectedType.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Dref μ ad hGeom Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan _hFrames
  intro Aref vol V b d hWeight hWeightPos a₀ L Uhat O c coord qMap U jac ρ ΩO flat phys
  intro hUhat hO hCompact hClosure hChartSub hρ hρpos hMeasured dir fiber p k Z I F Tensor Jet Native Core native0 literal δ iter X hX
  have hOU : O ⊆ Uhat := subset_closure.trans hClosure
  have hTarget (x : V) (hx : x ∈ Uhat) : coord x ∈ c.target := (hChartSub hx).1
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hCoordD (x : V) : fderiv ℝ coord x = L.toContinuousLinearMap := by
    change fderiv ℝ (fun y : V => c a₀ + L.toContinuousLinearMap y) x = _
    rw [fderiv_const_add, ContinuousLinearMap.fderiv]
  have hDirExpand (v : V) : (∑ j : Axis, v.ofLp j • d j) = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, d] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp hCoord.continuous.continuousOn hTarget
  have hDir (x : V) (hx : x ∈ Uhat) (i : Axis) : dir x i =
      ∑ j : Axis, (L (d i)).ofLp j • chartFrame a₀ (coord x) j := by
    have hcD := ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a₀ (coord x) (hTarget x hx)).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 4) a₀).mem_nhds (hTarget x hx))).mdifferentiableAt (by simp)
    have hA := (hCoord.contDiffAt (x := x)).differentiableAt (by simp)
    let H : V →L[ℝ] TangentSpace (𝓡 4) (qMap x) :=
      (mfderiv (𝓘(ℝ, V)) (𝓡 4) c.symm (coord x)).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord x)).symm.toContinuousLinearMap
    have hDg : dir x i = H (L (d i)) := by
      change mfderiv (𝓘(ℝ, V)) (𝓡 4) (c.symm ∘ coord) x (d i) = _
      rw [mfderiv_comp x hcD hA.mdifferentiableAt, mfderiv_eq_fderiv, hCoordD]
      rfl
    calc
      _ = H (L (d i)) := hDg
      _ = H (∑ j : Axis, (L (d i)).ofLp j • d j) := congrArg H (hDirExpand _).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul]
        rw [chartFrame, EuclideanSpace.basisFun_apply]
        rfl
  let rank := Module.finrank ℝ ad
  let Ix (r : ℕ) := TensorHSReadout.Index 4 rank r
  let W (r : ℕ) := EuclideanSpace ℝ (Ix r)
  let Mat := Matrix Axis Axis ℝ
  let A (z : V) : Mat := fun i j => (ChartSmoothMetricFrame.frameCoeff g a₀ z i).ofLp j
  let AI (z : V) : Mat := (A z)⁻¹
  obtain ⟨hU, _, hInv, D0, _, hD0, _, hD0Spec, _, _, _⟩ :=
    OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet.the_same_original_regular_frame_recovers_all_ordered_reads_from_its_covariant_slots
      S hGeom hWeight hWeightPos a₀
  have hInvSmooth (i j : Axis) : ContDiffOn ℝ ∞ (fun z => AI z i j) U :=
    inverse_entry_smooth (fun i j => (ChartSmoothMetricFrame.frameCoeff_entry_smooth g a₀ i j).mono
      (fun _ hz => hz.1)) (fun z hz => (hInv z hz).1) i j
  have hFrameAt (z : V) (hz : z ∈ U) (i : Axis) :
      (∑ j : Axis, AI z i j • ChartSmoothMetricFrame.nativeFrame g a₀ z j) =
        chartFrame a₀ z i := by
    let a (j : Axis) := chartFrame a₀ z j
    change (∑ j : Axis, AI z i j • ∑ l : Axis, A z j l • a l) = a i
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have he : (∑ l : Axis, ∑ j : Axis, (AI z i j * A z j l) • a l) =
        ∑ l : Axis, (AI z * A z) i l • a l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.mul_apply]
      change _ = (∑ j : Axis, AI z i j * A z j l) • a l
      rw [Finset.sum_smul]
    rw [he, (hInv z hz).2]
    simp [Matrix.one_apply]
  let affineFrame (x : V) (i j : Axis) : ℝ := ∑ l : Axis, (L (d i)).ofLp l * AI (coord x) l j
  have hLambda (i j : Axis) : ContDiffOn ℝ ∞ (fun x => affineFrame x i j) Uhat :=
    ContDiffOn.sum fun l _ => contDiffOn_const.mul ((hInvSmooth l j).comp hCoord.contDiffOn hChartSub)
  have hNativeDir (x : V) (hx : x ∈ Uhat) (i : Axis) : dir x i =
      ∑ j : Axis, affineFrame x i j • ChartSmoothMetricFrame.nativeFrame g a₀ (coord x) j := by
    rw [hDir x hx i]
    simp_rw [← hFrameAt (coord x) (hChartSub hx)]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_smul.symm
  let M (x : V) : Matrix (Ix p) (Ix p) ℝ := fun i j =>
    if j.2 = i.2 then ∏ a : Fin p, affineFrame x (i.1 a) (j.1 a) else 0
  let B (x : V) : W p →L[ℝ] W p := matrixLift (M x)
  have hB : ContDiffOn ℝ ∞ B Uhat := by
    apply matrixLift_smooth
    intro i j
    by_cases h : j.2 = i.2
    · simpa only [M, ite_eq_left h] using (contDiffOn_prod (t := Finset.univ)
        (f := fun a x => affineFrame x (i.1 a) (j.1 a)) (fun a _ => hLambda (i.1 a) (j.1 a)))
    · simpa only [M, ite_eq_right h] using (contDiffOn_const (c := (0 : ℝ)) (s := Uhat))
  have hLiteral (T : Tensor) (x : V) (hx : x ∈ Uhat) :
      B x (AdjointTensorChartReadout.localReadout E J g a₀ b T (coord x)) = literal T x := by
    apply PiLp.ext
    intro i
    rw [matrixLift_apply, WithLp.ofLp_toLp]
    change (M x).mulVec (AdjointTensorChartReadout.localReadout E J g a₀ b T (coord x)).ofLp i = _
    simp only [Matrix.mulVec, dotProduct, M]
    let N (j : Axis) := ChartSmoothMetricFrame.nativeFrame g a₀ (coord x) j
    have hTensor : T (qMap x) (fun j => dir x (i.1 j)) =
        ∑ a : Fin p → Axis, (∏ j : Fin p, affineFrame x (i.1 j) (a j)) • T (qMap x) (fun j => N (a j)) := by
      simp_rw [hNativeDir x hx]
      rw [show (T (qMap x)) (fun j => ∑ r : Axis, affineFrame x (i.1 j) r • N r) =
        (T (qMap x)).toMultilinearMap (fun j => ∑ r : Axis, affineFrame x (i.1 j) r • N r) from rfl]
      rw [(T (qMap x)).toMultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun a _ => (T (qMap x)).toMultilinearMap.map_smul_univ _ _
    change _ = b.repr (fiber x (T (qMap x) (fun j => dir x (i.1 j)))) i.2
    rw [hTensor]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_prod_type (fun j : (Fin p → Axis) × Fin rank =>
      (if j.2 = i.2 then ∏ a : Fin p, affineFrame x (i.1 a) (j.1 a) else 0) *
        (AdjointTensorChartReadout.localReadout E J g a₀ b T (coord x)).ofLp j)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single i.2]
    · simp only [ite_true]
      rw [AdjointTensorChartReadout.localReadout_full_value]
      exact congrArg ((∏ j, affineFrame x (i.1 j) (a j)) * ·) ((real_inner_comm _ _).trans (b.repr_apply_apply _ _).symm)
    · intro j _ hj; simp [hj]
    · simp
  let D (r : ℕ) (i : Axis) (x : V) : (W r × W (r+1)) →L[ℝ] W r :=
    ∑ j : Axis, (L (d i)).ofLp j • D0 r j (coord x)
  have hD (r : ℕ) (i : Axis) : ContDiffOn ℝ ∞ (D r i) Uhat :=
    ContDiffOn.sum fun j _ => (((hD0 r j).comp hCoord.contDiffOn hChartSub).const_smul ((L (d i)).ofLp j))
  let Rec := orderedRecovery p W D B
  have hRec := orderedRecovery_smooth p W D B hUhat hB hD
  let tensorAt (T : Core) (n : ℕ) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T.val.val T.val.property.1 n
  let src (T : Core) (n : ℕ) := AdjointTensorChartReadout.localReadout E J g a₀ b (tensorAt T n)
  let slots (T : Core) (n : ℕ) (x : V) := src T n (coord x)
  have hSrc (T : Core) (j : ℕ) : ContDiffOn ℝ ∞ (src T j) U :=
    AdjointTensorChartReadout.localReadout_smooth E J g a₀ b (tensorAt T j)
      (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T.val.val T.val.property.1 j)
  have hSlots (T : Core) (j : ℕ) : ContDiffOn ℝ ∞ (slots T j) Uhat :=
    (hSrc T j).comp hCoord.contDiffOn hChartSub
  have hDValue (T : Core) (j : ℕ) (i : Axis) (x : V) (hx : x ∈ Uhat) :
      D (CovariantSobolev.tensorRank p j) i x (slots T j x, slots T (j+1) x) =
        fderiv ℝ (slots T j) x (d i) := by
    let op := AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a₀ b (CovariantSobolev.tensorRank p j)
    have hop : op (src T j) (coord x) = src T (j+1) (coord x) := by
      change op (src T j) (coord x) = AdjointTensorChartReadout.localReadout E J g a₀ b (tensorAt T (j+1)) (coord x)
      rw [show tensorAt T (j+1) = _ from AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref
        T.val.val T.val.property.1 j]
      exact AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout E J g Aref Dref a₀ b _
        (tensorAt T j) (AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T.val.val T.val.property.1 j)
        (coord x) (hChartSub hx)
    have hComp : fderiv ℝ (slots T j) x (d i) = fderiv ℝ (src T j) (coord x) (L (d i)) := by
      have hF := ((hSrc T j).contDiffAt (hU.mem_nhds (hChartSub hx))).differentiableAt (by simp)
      have hQ := ((hCoord.contDiffAt (x := x)).differentiableAt (by simp))
      change fderiv ℝ (src T j ∘ coord) x (d i) = _
      rw [(hF.hasFDerivAt.comp x hQ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hCoordD]
      rfl
    rw [hComp, ← hDirExpand (L (d i)), map_sum]
    simp only [D, _root_.sum_apply, _root_.smul_apply, map_smul]
    apply Finset.sum_congr rfl
    intro l _
    rw [show slots T (j+1) x = op (src T j) (coord x) from hop.symm]
    exact congrArg ((L (d i)).ofLp l • ·)
      (hD0Spec (CovariantSobolev.tensorRank p j) l (src T j) (hSrc T j) (coord x) (hChartSub hx))
  have hBase (T : Core) (x : V) (hx : x ∈ Uhat) : B x (slots T 0 x) = literal T.val.val x := by
    change B x (AdjointTensorChartReadout.localReadout E J g a₀ b (tensorAt T 0) (coord x)) = _
    rw [show tensorAt T 0 = T.val.val from AdjointHigherCovariantJets.smoothJetTensor_zero E J g Aref Dref
      T.val.val T.val.property.1]
    exact hLiteral _ _ hx
  have hLiteralSmooth (T : Core) : ContDiffOn ℝ ∞ (literal T.val.val) Uhat :=
    ((hB.clm_apply (hSlots T 0))).congr (fun x hx => (hBase T x hx).symm)
  have hRecValue (T : Core) (w : List Axis) (x : V) (hx : x ∈ Uhat) :
      Rec w.length w.get x (fun j => slots T j.val x) = iter w (literal T.val.val) x := by
    have hR := orderedRecovery_value p W D B hUhat hRec (slots T) (hSlots T) (hDValue T)
      w.length w.get x hx
    have hList : List.ofFn (fun j : Fin w.length => w.get j) = w := List.ofFn_getElem
    rw [hList] at hR
    refine hR.trans ?_
    exact (jet_eqOn hUhat (fun x hx => hBase T x hx) w) hx
  -- The compact physical patch has positive, bounded chart density.
  have hmin : ∃ cρ > 0, ∀ x ∈ closure O, cρ ≤ ρ x := by
    by_cases hn : (closure O).Nonempty
    · obtain ⟨x,hx,hm⟩ := hCompact.exists_isMinOn hn (hρ.continuousOn.mono hClosure)
      exact ⟨ρ x,hρpos x (hClosure hx),hm⟩
    · exact ⟨1,zero_lt_one,fun x hx => False.elim (hn ⟨x,hx⟩)⟩
  obtain ⟨cρ,hcρ,hLower⟩ := hmin
  let mRat : ℝ≥0∞ := (ENNReal.ofReal cρ)⁻¹
  have hRat : mRat ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcρ).ne'
  have hRatPos : 0 < mRat.toReal := by
    rw [show mRat = (ENNReal.ofReal cρ)⁻¹ from rfl, ENNReal.toReal_inv, ENNReal.toReal_ofReal hcρ.le]
    exact inv_pos.mpr hcρ
  have hAEFlat : ∀ᵐ x ∂flat, x ∈ O := ae_restrict_mem hO.measurableSet
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hAEPhys : ∀ᵐ x ∂phys, x ∈ O := hPhysAC.ae_le hAEFlat
  let ρ₀ := O.piecewise ρ (fun _ => 0)
  have hρ₀ : Measurable ρ₀ := measurable_chart_piecewise hO (hρ.continuousOn.mono hOU) 0
  have hρEq : (fun x => ENNReal.ofReal (ρ₀ x)) =ᵐ[flat] (fun x => ENNReal.ofReal (ρ x)) :=
    hAEFlat.mono fun x hx => congrArg ENNReal.ofReal (Set.piecewise_eq_of_mem _ _ _ hx)
  have hFlatLe : flat ≤ mRat • phys := by
    have hp := compact_density_comparison hO.measurableSet ρ₀ hρ₀ cρ hcρ (fun x hx => by
      simpa only [ρ₀, Set.piecewise_eq_of_mem _ _ _ hx] using hLower x (subset_closure hx))
    change flat ≤ mRat • flat.withDensity (fun x => ENNReal.ofReal (ρ₀ x)) at hp
    rw [withDensity_congr_ae hρEq] at hp
    exact hp
  have hFlatAC : flat ≪ phys := Measure.absolutelyContinuous_of_le_smul hFlatLe
  let qLocal := O.piecewise qMap (fun _ => a₀)
  have hqLocal : Measurable qLocal := measurable_chart_piecewise hO (hqCont.mono hOU) a₀
  have hqEq : qLocal =ᵐ[phys] qMap := hAEPhys.mono fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hqMP : MeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqLocal, (Measure.map_congr hqEq).trans hMeasured⟩
  have hqQMP : Measure.QuasiMeasurePreserving qLocal phys μ :=
    ⟨hqLocal, hqMP.map_eq ▸ Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  obtain ⟨Bρ,hBρ⟩ := hCompact.exists_bound_of_continuousOn (hρ.continuousOn.mono hClosure)
  let mUpper := ENNReal.ofReal Bρ
  have hUpper : mUpper ≠ ⊤ := ENNReal.ofReal_ne_top
  have hPhysLe : phys ≤ mUpper • flat := by
    have hDens : (fun x => ENNReal.ofReal (ρ x)) ≤ᵐ[flat] (fun _ => mUpper) := by
      filter_upwards [hAEFlat] with x hx
      exact ENNReal.ofReal_le_ofReal ((le_abs_self (ρ x)).trans (hBρ x (subset_closure hx)))
    exact (withDensity_mono hDens).trans (withDensity_const mUpper).le

  let embed : Core → Jet := ASDDomains.jetMap E J S.atlas g μ Aref Dref p k
  let actual (T : Core) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T.val.val j
  have hActual (T : Core) (j : ℕ) (q : P) : actual T j q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis (tensorAt T j q) := by
    have he := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T.val.val j q (tensorAt T j q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T.val.val T.val.property.1 j q).symm
    simpa only [one_smul] using he
  have hNativeSlot (T : Core) (j : Fin (k+1)) :
      (fun q => (embed T).ofLp j q) =ᵐ[μ] actual T j.val := (T.val.property.2 j).coeFn_toLp
  have hSlotNorm (T : Core) (j : ℕ) (x : V) (hx : x ∈ Uhat) :
      ‖slots T j x‖ = ‖actual T j (qMap x)‖ :=
    (AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a₀ b ASDDomains.coefficientBasis
      (tensorAt T j) (coord x) (hChartSub hx)).trans (congrArg norm (hActual T j (qMap x)).symm)

  obtain ⟨energy, hEnergy, hEnergyValue⟩ := continuous_restricted_energy
    (Z := fun j : Fin (k+1) =>
      CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val) μ ΩO
  have hE (y : Jet) : energy y = (∑ j : Fin (k+1), ∫ q in ΩO, ‖y.ofLp j q‖ ^ 2 ∂μ) ∧
      energy y ≤ ‖y‖ ^ 2 := hEnergyValue y
  have hBoundEach (w : List Axis) : ∃ K : ℝ, ∀ x ∈ closure O, ‖Rec w.length w.get x‖ ≤ K :=
    hCompact.exists_bound_of_continuousOn ((hRec w.length w.get).continuousOn.mono hClosure)
  choose C hC using hBoundEach
  obtain ⟨K,hK,hKW⟩ := finite_word_upper k C
  let Dbound := K ^ 2 * (Fintype.card (Fin (k+1)) : ℝ) * mRat.toReal
  have hDbound : 0 < Dbound := by dsimp [Dbound]; positivity
  have hCoreBound (w : List Axis) (hw : w.length ≤ k) (T : Core) :
      ∃ hm : MemLp (iter w (literal T.val.val)) 2 flat,
        ‖hm.toLp _‖ ^ 2 ≤ Dbound * energy (embed T) := by
    let f := iter w (literal T.val.val)
    let v (j : Fin (k+1)) := fun q : P => (embed T).ofLp j q
    have hfSmooth : ContDiffOn ℝ ∞ f Uhat := jet_smooth hUhat (hLiteralSmooth T) w
    have hf : AEStronglyMeasurable f flat := (hfSmooth.continuousOn.mono hOU).aestronglyMeasurable hO.measurableSet
    have hv (j : Fin (k+1)) : MemLp (v j) 2 (μ.restrict ΩO) :=
      (Lp.memLp ((embed T).ofLp j)).mono_measure Measure.restrict_le_self
    have hSlotsAE : ∀ᵐ x ∂flat, ∀ j : Fin (k+1), v j (qLocal x) = actual T j.val (qLocal x) :=
      ae_all_iff.mpr fun j => hFlatAC.ae_le (hqQMP.ae (hNativeSlot T j))
    have hPoint : ∀ᵐ x ∂flat, ‖f x‖ ≤ K * ∑ j, ‖v j (qLocal x)‖ := by
      filter_upwards [hAEFlat,hSlotsAE] with x hx hvx
      have hu := hOU hx
      let vals : Slots p W w.length := fun j => slots T j.val x
      have hVals : ‖vals‖ ≤ ∑ j : Fin (w.length+1), ‖slots T j.val x‖ := by
        apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).2
        intro j
        exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have hq : qLocal x = qMap x := Set.piecewise_eq_of_mem _ _ _ hx
      calc
        ‖f x‖ = ‖Rec w.length w.get x vals‖ := congrArg norm (hRecValue T w x hu).symm
        _ ≤ ‖Rec w.length w.get x‖ * ‖vals‖ := (Rec w.length w.get x).le_opNorm vals
        _ ≤ K * ∑ j : Fin (w.length+1), ‖slots T j.val x‖ :=
          mul_le_mul ((hC w x (subset_closure hx)).trans (hKW w hw)) hVals (norm_nonneg _) hK.le
        _ ≤ K * ∑ j : Fin (k+1), ‖slots T j.val x‖ :=
          mul_le_mul_of_nonneg_left (shorter_norm_sum hw (fun n => ‖slots T n x‖) (fun _ => norm_nonneg _)) hK.le
        _ = _ := by
          apply congrArg (K * ·)
          exact Finset.sum_congr rfl fun j _ => by rw [hSlotNorm T j.val x hu,hvx j,hq]
    obtain ⟨hm,hEq⟩ := transported_energy hqMP hRat hFlatLe hK.le v hv f hf hPoint
    exact ⟨hm, by simpa only [(hE (embed T)).1] using hEq⟩

  -- The graph and its bound come from the given native smooth core.
  let addCore := core_add E J S.atlas g μ Aref Dref p k
  let smulCore := core_smul E J S.atlas g μ Aref Dref p k
  have addJet := jetMap_add E J S.atlas g μ Aref Dref p k
  have smulJet := jetMap_smul E J S.atlas g μ Aref Dref p k
  have hLiteralAdd (a b' : Core) :
      literal (addCore a b').val.val = literal a.val.val + literal b'.val.val := by
    funext x
    apply PiLp.ext
    intro i
    let v := fun j => dir x (i.1 j)
    change b.repr (fiber x ((a.val.val (qMap x) + b'.val.val (qMap x)) v)) i.2 =
      b.repr (fiber x (a.val.val (qMap x) v)) i.2 + b.repr (fiber x (b'.val.val (qMap x) v)) i.2
    simp only [_root_.add_apply, map_add]
    rfl
  have hLiteralSmul (t : ℝ) (a : Core) :
      literal (smulCore t a).val.val = t • literal a.val.val := by
    funext x
    apply PiLp.ext
    intro i
    let v := fun j => dir x (i.1 j)
    change b.repr (fiber x ((t • a.val.val (qMap x)) v)) i.2 =
      t • b.repr (fiber x (a.val.val (qMap x) v)) i.2
    simp only [_root_.smul_apply, map_smul]
    rfl
  have hReadExist (w : List Axis) (hw : w.length ≤ k) :
      ∃ read : X →L[ℝ] Lp F 2 flat,
        ∀ (a : Core) (x : X), x.val = embed a →
          (fun z => read x z) =ᵐ[flat] iter w (literal a.val.val) := by
    let Rep (pair : Jet × Lp F 2 flat) := ∃ a : Core, embed a = pair.1 ∧
      (fun z => pair.2 z) =ᵐ[flat] iter w (literal a.val.val)
    have fullRep (a : Core) : ∃ y : Lp F 2 flat, Rep (embed a,y) := by
      obtain ⟨hm,_⟩ := hCoreBound w hw a
      exact ⟨hm.toLp _,a,rfl,hm.coeFn_toLp⟩
    have repBound {pair : Jet × Lp F 2 flat} (hp : Rep pair) :
        ‖pair.2‖ ≤ Real.sqrt Dbound * ‖pair.1‖ := by
      obtain ⟨a,ha,hy⟩ := hp
      obtain ⟨hm,hbnd⟩ := hCoreBound w hw a
      have hy' : pair.2 = hm.toLp _ := Lp.ext (hy.trans hm.coeFn_toLp.symm)
      rw [hy', ← ha]
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hDbound.le]
      exact hbnd.trans (mul_le_mul_of_nonneg_left (hE _).2 hDbound.le)
    have repZero : Rep (0,0) := by
      obtain ⟨a,ha⟩ : (0 : Jet) ∈ Set.range embed :=
        AdjointCoreSubspace.jetRange_zero E J S.atlas g μ Aref Dref p k
      obtain ⟨y,hy⟩ := fullRep a
      have hnorm : ‖y‖ ≤ 0 := by simpa only [ha,norm_zero,mul_zero] using repBound hy
      have h0 : y = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
      rwa [ha,h0] at hy
    let Wgraph : Submodule ℝ (Jet × Lp F 2 flat) :=
      { carrier := {pair | Rep pair}
        zero_mem' := repZero
        add_mem' := by
          intro uv uv' huv huv'
          obtain ⟨a,ha,hx⟩ := huv
          obtain ⟨b',hb,hy⟩ := huv'
          have he : EqOn (iter w (literal (addCore a b').val.val))
              (iter w (literal a.val.val) + iter w (literal b'.val.val)) Uhat := by
            rw [hLiteralAdd]
            exact jet_add hUhat (hLiteralSmooth a) (hLiteralSmooth b') w
          refine ⟨addCore a b',(addJet a b').trans (congrArg₂ (·+·) ha hb),?_⟩
          exact ((Lp.coeFn_add ..).trans (hx.add hy)).trans (aeOnQ hO.measurableSet hOU he).symm
        smul_mem' := by
          intro c' uv huv
          obtain ⟨a,ha,hv⟩ := huv
          have he : EqOn (iter w (literal (smulCore c' a).val.val)) (c' • iter w (literal a.val.val)) Uhat := by
            rw [hLiteralSmul]
            exact jet_smul hUhat (hLiteralSmooth a) c' w
          refine ⟨smulCore c' a,(smulJet c' a).trans (congrArg (c' • ·) ha),?_⟩
          exact ((Lp.coeFn_smul c' _).trans (hv.const_smul c')).trans (aeOnQ hO.measurableSet hOU he).symm }
    have hRange : {x : Jet | ∃ y : Lp F 2 flat, (x,y) ∈ Wgraph} = range embed := by
      ext x
      constructor
      · rintro ⟨y,a,ha,_⟩
        exact ⟨a,ha⟩
      · rintro ⟨a,rfl⟩
        exact fullRep a
    have hXclosure : (X : Set Jet) =
        closure {x : Jet | ∃ y : Lp F 2 flat, (x,y) ∈ Wgraph} := by
      rw [hRange]
      exact hX
    obtain ⟨read,_,hRel⟩ := bounded_read_on_native_closure Wgraph X hXclosure (Real.sqrt Dbound)
      (fun x => repBound x.property)
    refine ⟨read,?_⟩
    intro a x hx
    obtain ⟨hm,_⟩ := hCoreBound w hw a
    let y₀ := hm.toLp (iter w (literal a.val.val))
    have hG : (x.val,y₀) ∈ Wgraph := ⟨a,hx.symm,hm.coeFn_toLp⟩
    rw [hRel x y₀ hG]
    exact hm.coeFn_toLp
  choose R hRead using hReadExist
  let read (w : List Axis) : X →L[ℝ] Lp F 2 flat :=
    if h : w.length ≤ k then R w h else 0
  have hCoreRead (a : Core) (x : X) (hx : x.val = embed a) (w : List Axis) (hw : w.length ≤ k) :
      (fun z => read w x z) =ᵐ[flat] iter w (literal a.val.val) := by
    simpa only [read,dite_eq_left hw] using hRead w hw a x hx
  have hDense (x : X) :
      ∃ (a : ℕ → Core) (xs : ℕ → X), (∀ n, (xs n).val = embed (a n)) ∧ Tendsto xs atTop (𝓝 x) := by
    have hx : x.val ∈ closure (range embed) := by
      change x.val ∈ Native
      rw [← hX]
      exact x.property
    obtain ⟨seq,hseq,hl⟩ := mem_closure_iff_seq_limit.mp hx
    choose a ha using hseq
    let xs (n : ℕ) : X := ⟨seq n,by
      change seq n ∈ (X : Set Jet)
      rw [hX]
      exact subset_closure ⟨a n,ha n⟩⟩
    exact ⟨a,xs,fun n => (ha n).symm,tendsto_subtype_rng.mpr hl⟩
  have hReadBound (w : List Axis) (hw : w.length ≤ k) (x : X) :
      ‖read w x‖ ^ 2 ≤ Dbound * energy x.val := by
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hleft := ((((read w).continuous.norm.pow 2).tendsto x).comp hxs)
    have hright := (((hEnergy.comp continuous_subtype_val).const_mul Dbound).tendsto x).comp hxs
    apply le_of_tendsto_of_tendsto hleft hright
    exact Eventually.of_forall fun n => by
      obtain ⟨hm,hbn⟩ := hCoreBound w hw (a n)
      have hEq : read w (xs n) = hm.toLp _ :=
        Lp.ext ((hCoreRead (a n) (xs n) (he n) w hw).trans hm.coeFn_toLp.symm)
      change ‖read w (xs n)‖ ^ 2 ≤ Dbound * energy (xs n).val
      simpa only [hEq,he n] using hbn

  -- Equality on the dense smooth core implies the same compact-test weak identity.
  have hWeak (x : X) (word : List Axis) (i : Axis) (hw : word.length < k)
      (v : V → F) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ O) :
      (∫ y : V, inner ℝ (read (i::word) x y) (v y) ∂flat) =
        -(∫ y : V, inner ℝ (read word x y) (δ i v y) ∂flat) := by
    let left (x : X) := ∫ y : V, inner ℝ (read (i::word) x y) (v y) ∂flat
    let right (x : X) := -(∫ y : V, inner ℝ (read word x y) (δ i v y) ∂flat)
    have hL : Continuous left := (pair_continuous (hv.continuous.memLp_of_hasCompactSupport hc)).comp
      (read (i::word)).continuous
    have hDGlobal : Continuous (δ i v) :=
      (hv.continuous_fderiv (by simp)).clm_apply continuous_const
    have hDComp : HasCompactSupport (δ i v) := hc.fderiv_apply ℝ (d i)
    have hR : Continuous right := ((pair_continuous (hDGlobal.memLp_of_hasCompactSupport hDComp)).comp
      (read word).continuous).neg
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hh (n : ℕ) : left (xs n) = right (xs n) := by
      have h₀ := hCoreRead (a n) (xs n) (he n) word (Nat.le_of_lt hw)
      have h₁ := hCoreRead (a n) (xs n) (he n) (i::word) (Nat.succ_le_of_lt hw)
      have hVL : left (xs n) = ∫ y : V, inner ℝ (iter (i::word) (literal (a n).val.val) y) (v y) ∂flat :=
        integral_congr_ae (h₁.mono fun y h => congrArg (fun t : F => inner ℝ t (v y)) h)
      have hVR : right (xs n) = -(∫ y : V, inner ℝ (iter word (literal (a n).val.val) y) (δ i v y) ∂flat) :=
        congrArg Neg.neg (integral_congr_ae (h₀.mono fun y h => congrArg (fun t : F => inner ℝ t (δ i v y)) h))
      rw [hVL,hVR]
      exact local_weak hUhat hOU (jet_smooth hUhat (hLiteralSmooth (a n)) word) hv hc hs i
    exact tendsto_nhds_unique ((hL.tendsto x).comp hxs)
      (((hR.tendsto x).comp hxs).congr (fun n => (hh n).symm))

  -- Recover the native zeroth tensor in its original CFC coordinates.
  let At (q : P) :=
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)
  let nativeRead (q : P) : At q →ₗ[ℝ] Z :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p)
      ad g q ASDDomains.coefficientBasis
  have hInject (q : P) : Function.Injective (nativeRead q) := by
    intro T₁ T₂ he
    let bt : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
      (CFCMetricReadout.originalMetricONB g q).toBasis.map (PhysicalTangentMetric.PhysicalTangent.toNative g q)
    have hFrame (i : Fin 4) : bt i = CovariantSobolev.metricFrame g q i := by
      change PhysicalTangentMetric.PhysicalTangent.toNative g q (CFCMetricReadout.originalMetricONB g q i) = _
      rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
      exact (PhysicalTangentMetric.PhysicalTangent.toNative g q).apply_symm_apply _
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin p => bt)
    intro a
    apply (CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis).injective
    apply PiLp.ext
    intro i
    have hi := congrArg (fun v : Z => v (a,i)) he
    change CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T₁ (fun j => bt (a j))) i =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (T₂ (fun j => bt (a j))) i
    simp only [hFrame]
    exact hi
  have hInvRead (q : P) : ∃ inv : Z →ₗ[ℝ] At q, inv.comp (nativeRead q) = LinearMap.id :=
    (nativeRead q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hInject q))
  choose inv hinv using hInvRead
  let pullAt (x : V) : At (qMap x) →ₗ[ℝ] F :=
    { toFun := fun T => WithLp.toLp 2 (fun i : I => b.repr
        (fiber x (T (fun j => dir x (i.1 j)))) i.2)
      map_add' := by
        intro t t'
        apply PiLp.ext
        intro i
        let v := fun j => dir x (i.1 j)
        change b.repr (fiber x ((t+t') v)) i.2 =
          b.repr (fiber x (t v)) i.2 + b.repr (fiber x (t' v)) i.2
        simp only [_root_.add_apply, map_add]
        rfl
      map_smul' := by
        intro c' t
        apply PiLp.ext
        intro i
        let v := fun j => dir x (i.1 j)
        change b.repr (fiber x ((c' • t) v)) i.2 = c' • b.repr (fiber x (t v)) i.2
        simp only [_root_.smul_apply, map_smul]
        rfl }
  let Change (x : V) : Z →L[ℝ] F :=
    ((pullAt x).comp (inv (qMap x))).toContinuousLinearMap
  have hChange (x : V) (T : Tensor) : Change x (native0 T (qMap x)) = literal T x := by
    have he : inv (qMap x) (nativeRead (qMap x) (T (qMap x))) = T (qMap x) :=
      LinearMap.congr_fun (hinv (qMap x)) (T (qMap x))
    change pullAt x (inv (qMap x) (nativeRead (qMap x) (T (qMap x)))) = _
    rw [he]
    rfl
  let nativeZero (x : X) : Lp Z 2 μ := x.val.ofLp 0
  have hCore0 (a : Core) : (fun q : P => (embed a).ofLp 0 q) =ᵐ[μ] native0 a.val.val := by
    refine (hNativeSlot a 0).trans (Eventually.of_forall fun q => ?_)
    change actual a 0 q = _
    rw [hActual a 0 q, show tensorAt a 0 = a.val.val from
      AdjointHigherCovariantJets.smoothJetTensor_zero E J g Aref Dref a.val.val a.val.property.1]
    rfl
  have hIncQMP : Measure.QuasiMeasurePreserving (id : V → V) phys flat :=
    ⟨measurable_id, by simpa only [Measure.map_id] using hPhysAC⟩
  have hCoreSame (a : Core) (x : X) (hx : x.val = embed a) :
      (fun z : V => read [] x z) =ᵐ[phys] fun z => Change z (nativeZero x (qLocal z)) := by
    have hN : (fun q : P => nativeZero x q) =ᵐ[μ] native0 a.val.val := by
      change (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] native0 a.val.val
      rw [hx]
      exact hCore0 a
    filter_upwards [hPhysAC.ae_le (hCoreRead a x hx [] (Nat.zero_le _)),hqQMP.ae hN,hqEq] with z hL hR hq
    change read [] x z = literal a.val.val z at hL
    change nativeZero x (qLocal z) = native0 a.val.val (qLocal z) at hR
    rw [hL,hR,hq,hChange]
  have hNativeContinuous : Continuous nativeZero :=
    (PiLp.continuous_apply 2 (fun j : Fin (k+1) =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p j.val) 2 μ)
      0).comp continuous_subtype_val
  have hZero (x : X) : (fun z => read [] x z) =ᵐ[phys]
      (fun z => Change z (nativeZero x (qMap z))) := by
    obtain ⟨a,xs,he,hxs⟩ := hDense x
    have hZ := ae_eq_from_two_lp_limits hIncQMP hqQMP (fun v : F => v) (fun z v => Change z v)
      continuous_id (fun z => (Change z).continuous)
      (((read []).continuous.tendsto x).comp hxs) ((hNativeContinuous.tendsto x).comp hxs)
      (fun n => hCoreSame (a n) (xs n) (he n))
    exact hZ.trans (hqEq.mono fun z hz => congrArg (fun q => Change z (nativeZero x q)) hz)
  refine ⟨Dbound,Change,read,hDbound,fun x _ => hChange x,hZero,?_,?_,hWeak,?_⟩
  · intro w hw x
    exact (hE x.val).1 ▸ hReadBound w hw x
  · intro T x hx
    exact ⟨(hLiteralSmooth T).mono hOU,hCoreRead T x hx⟩
  · intro x word _
    have hp : MemLp (fun q : V => read word x q) 2 phys :=
      ((Lp.memLp (read word x)).smul_measure hUpper).mono_measure hPhysLe
    exact ⟨hp.toLp _,hp.coeFn_toLp⟩


end KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyReadsItsNativeTensorWeakJets
