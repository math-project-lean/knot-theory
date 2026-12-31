import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2EntersTheSameAffinePeriodicJetGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDLeftBodyCutoffCommutesModuloTheSameCompactFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorIsTheSameLiteralLocalJetEvaluation
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped Matrix.Norms.Elementwise _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLeftPhysicalScalarGraphHasTheSameCompactPeriodicComparison

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1194:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_933abab9bae2_B1194_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev V := E4
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev mInv (A : Mat4) : Mat4 := @Inv.inv Mat4 Matrix.inv A
private abbrev Tensor := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
private abbrev BaseLp (Q : Set V) (F : Type*) [NormedAddCommGroup F] :=
  Lp F 2 ((volume : Measure V).restrict Q)
private abbrev JSlots (F : Type*) := F × ((Fin 4 → F) × (Fin 4 → Fin 4 → F))

private def dir (i : Fin 4) : E4 := EuclideanSpace.single i 1

private def bin (A : Mat4) (v w : E4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, v.ofLp i * A i j * w.ofLp j

private def firstValue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : V) (f : Fin 4 → F) : F :=
  ∑ i, u.ofLp i • f i

private def secondValue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : V) (f : Fin 4 → Fin 4 → F) : F :=
  ∑ i, ∑ j, (u.ofLp i * v.ofLp j) • f i j

private theorem sum_basis (v : E4) : (∑ i, v.ofLp i • dir i) = v := by
  simpa only [dir, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private def matrixOf (L : E4 →ₗ[ℝ] E4) : Mat4 :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L

private theorem coord_apply (L : E4 →ₗ[ℝ] E4) (i j : Fin 4) :
    matrixOf L i j = (L (dir j)).ofLp i := by
  simp only [matrixOf, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, dir]
  rfl

private theorem coord_comp (L M : E4 →ₗ[ℝ] E4) :
    matrixOf (L.comp M) = matrixOf L * matrixOf M := by
  exact LinearMap.toMatrix_comp _ _ _ _ _

private theorem coord_id : matrixOf (LinearMap.id : E4 →ₗ[ℝ] E4) = 1 := by
  exact LinearMap.toMatrix_id _

private theorem coord_symm_mul (L : E4 ≃L[ℝ] E4) :
    matrixOf L.symm.toLinearEquiv.toLinearMap * matrixOf L.toLinearEquiv.toLinearMap = 1 := by
  have h : L.symm.toLinearEquiv.toLinearMap.comp L.toLinearEquiv.toLinearMap =
      (LinearMap.id : E4 →ₗ[ℝ] E4) := LinearMap.ext fun x => L.symm_apply_apply x
  rw [← coord_comp, h, coord_id]

private theorem coord_mul_symm (L : E4 ≃L[ℝ] E4) :
    matrixOf L.toLinearEquiv.toLinearMap * matrixOf L.symm.toLinearEquiv.toLinearMap = 1 := by
  simpa only [ContinuousLinearEquiv.symm_symm] using coord_symm_mul L.symm

private theorem gram_matrix (A : Mat4) (L : E4 ≃L[ℝ] E4) :
    (fun i j => bin A (L (dir i)) (L (dir j)) : Mat4) =
      (Matrix.transpose (matrixOf L.toLinearEquiv.toLinearMap)) * A * matrixOf L.toLinearEquiv.toLinearMap := by
  ext i j
  simp only [bin, Matrix.mul_apply, Matrix.transpose_apply, coord_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

private theorem inverse_congruence (A : Mat4) (L : E4 ≃L[ℝ] E4) :
    matrixOf L.toLinearEquiv.toLinearMap *
        mInv (fun i j => bin A (L (dir i)) (L (dir j))) *
        (Matrix.transpose (matrixOf L.toLinearEquiv.toLinearMap)) = mInv A := by
  rw [gram_matrix]
  let M := matrixOf L.toLinearEquiv.toLinearMap
  let N := matrixOf L.symm.toLinearEquiv.toLinearMap
  have hN : mInv M = N := Matrix.inv_eq_left_inv (coord_symm_mul L)
  have hNt : mInv (Matrix.transpose M) = Matrix.transpose N :=
    (Matrix.transpose_nonsing_inv M).symm.trans (congrArg Matrix.transpose hN)
  have hMN : M * N = 1 := coord_mul_symm L
  have hNtMt : (Matrix.transpose N) * (Matrix.transpose M) = 1 := by rw [← Matrix.transpose_mul, hMN, Matrix.transpose_one]
  change M * mInv ((Matrix.transpose M) * A * M) * (Matrix.transpose M) = mInv A
  have hFactor : mInv (Matrix.transpose M * A * M) =
      mInv M * (mInv A * mInv (Matrix.transpose M)) := calc
    _ = mInv M * mInv (Matrix.transpose M * A) := Matrix.mul_inv_rev _ _
    _ = _ := congrArg (fun R : Mat4 => mInv M * R) (Matrix.mul_inv_rev _ _)
  rw [hFactor, hN, hNt]
  calc
    M * (N * (mInv A * (Matrix.transpose N))) * (Matrix.transpose M) = (M * N) * mInv A * ((Matrix.transpose N) * (Matrix.transpose M)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hMN, hNtMt, one_mul, mul_one]

section MatrixContraction

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

private theorem contract_left (M A : Mat4) (F : Fin 4 → Fin 4 → C) :
    (∑ i, ∑ j, (M * A) i j • F i j) = ∑ k, ∑ j, A k j • (∑ i, M i k • F i j) := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  calc
    (∑ i, ∑ j, ∑ k, (M i k * A k j) • F i j) =
        ∑ i, ∑ k, ∑ j, (M i k * A k j) • F i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, (M i k * A k j) • F i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (M i k) (A k j)]

private theorem contract_right (A N : Mat4) (F : Fin 4 → Fin 4 → C) :
    (∑ i, ∑ j, (A * N) i j • F i j) = ∑ i, ∑ k, A i k • (∑ j, N k j • F i j) := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem same_lower (L : E4 ≃L[ℝ] E4) (b : Fin 4 → C →L[ℝ] C) (df : E4 →L[ℝ] C) :
    (∑ i, (∑ j, (L.symm (dir j)).ofLp i • b j) (df (L (dir i)))) =
      ∑ j, b j (df (dir j)) := by
  simp only [sum_apply, smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hsum := sum_basis (L.symm (dir j))
  have happly := congrArg (fun v => b j (df (L v))) hsum
  simpa only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply] using happly

end MatrixContraction

private theorem principal_values {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (g : Mat4) (f : Fin 4 → Fin 4 → F) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      mInv (fun k l => bin g (L (dir k)) (L (dir l))) i j • secondValue (L (dir i)) (L (dir j)) f) =
      ∑ i : Fin 4, ∑ j : Fin 4, mInv g i j • f i j := by
  rw [← inverse_congruence g L, contract_right, contract_left]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [secondValue, Matrix.transpose_apply, coord_apply, Finset.smul_sum, smul_smul]
  rfl

private theorem lower_values {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (b : Fin 4 → F →L[ℝ] F) (f : Fin 4 → F) :
    (∑ i : Fin 4, (∑ j : Fin 4, (L.symm (dir j)).ofLp i • b j)
      (firstValue (L (dir i)) f)) = ∑ j : Fin 4, b j (f j) := by
  let D : V →L[ℝ] F := ∑ i : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (f i)
  have hD (w : V) : D w = firstValue w f := by
    simp only [D, firstValue, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hDb (i : Fin 4) : D (dir i) = f i := by
    rw [hD]
    simp [firstValue, dir, PiLp.single_apply]
  simpa only [hD (L (dir _)), hDb] using same_lower L b D

run_cmd recordBoundary "SAME_INVERSE_GRAM_AND_ARBITRARY_ORDERED_VALUES"

private def scalarMultiplier {B F : Type*} [MeasurableSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure B} (a : B → ℝ) (hm : AEStronglyMeasurable a μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) :
    Lp F 2 μ →L[ℝ] Lp F 2 μ := by
  have hb' (f : Lp F 2 μ) : ∀ᵐ x ∂μ, ‖a x • f x‖ ≤ M * ‖f x‖ :=
    hb.mono fun x hx => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  let h (f : Lp F 2 μ) : MemLp (fun x => a x • f x) 2 μ :=
    (Lp.memLp f).of_le_mul (hm.smul (Lp.aestronglyMeasurable f)) (hb' f)
  let lin : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ :=
    { toFun := fun f => (h f).toLp (fun x => a x • f x)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(h (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          (h f).coeFn_toLp, (h g).coeFn_toLp,
          Lp.coeFn_add ((h f).toLp (fun x => a x • f x)) ((h g).toLp (fun x => a x • g x))]
          with x hfg hx hf hg hadd
        change ((h (f + g)).toLp _) x = _
        rw [hfg, hadd]
        change a x • (f + g) x = ((h f).toLp _) x + ((h g).toLp _) x
        rw [hf, hg, show (f + g) x = f x + g x from hx, smul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(h (c • f)).coeFn_toLp, Lp.coeFn_smul c f, (h f).coeFn_toLp,
          Lp.coeFn_smul c ((h f).toLp (fun x => a x • f x))]
          with x hcf hx hf hc
        change ((h (c • f)).toLp _) x = (c • (h f).toLp _) x
        rw [hcf, hc]
        change a x • (c • f) x = c • ((h f).toLp _) x
        rw [show (c • f) x = c • f x from hx, hf, smul_smul, smul_smul, mul_comm] }
  refine lin.mkContinuous M fun f => ?_
  change ‖(h f).toLp _‖ ≤ M * ‖f‖
  rw [Lp.norm_def, eLpNorm_congr_ae (h f).coeFn_toLp, Lp.norm_def]
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h f).aestronglyMeasurable (hb' f) 2
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hnorm).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM])

private theorem scalarMultiplier_read {B F : Type*} [MeasurableSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure B} (a : B → ℝ) (hm : AEStronglyMeasurable a μ)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ M) (f : Lp F 2 μ) :
    (fun x => scalarMultiplier a hm hM hb f x) =ᵐ[μ] fun x => a x • f x := by
  let h : MemLp (fun x => a x • f x) 2 μ :=
    (Lp.memLp f).of_le_mul (hm.smul (Lp.aestronglyMeasurable f))
      (hb.mono fun x hx => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  change (fun x => h.toLp _ x) =ᵐ[μ] _
  exact h.coeFn_toLp

private theorem bounded_cutoff_multiplier {B F : Type*} [MeasurableSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure B} {wave : B → V}
    (hw : Measurable wave) {a : V → ℝ} (ha : Continuous a) (haK : HasCompactSupport a) :
    ∃ M : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ∀ f : Lp F 2 μ, (fun z => M f z) =ᵐ[μ] fun z => a (wave z) • f z := by
  have hK : IsCompact (tsupport a) := haK
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hB (x : V) : ‖a x‖ ≤ max 0 b := by
    by_cases hx : x ∈ tsupport a
    · exact (hb x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact le_max_left _ _
  let a' := a ∘ wave
  let M : Lp F 2 μ →L[ℝ] Lp F 2 μ := scalarMultiplier a' ((ha.measurable.comp hw).aestronglyMeasurable)
    (le_max_left 0 b) (Eventually.of_forall fun z => hB (wave z))
  exact ⟨M, fun f => scalarMultiplier_read a' _ _ _ f⟩

private def affineHomeo (x0 : V) (L : V ≃L[ℝ] V) : V ≃ₜ V where
  toFun := fun y => x0 + L y
  invFun := fun x => L.symm (x - x0)
  left_inv := fun y => by simp
  right_inv := fun x => by
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

private def part (f : V → ℝ) (i : Fin 4) (x : V) := fderiv ℝ f x (dir i)

private theorem dcomp (x0 : V) (L : V ≃L[ℝ] V) {f : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (x w : V) :
    fderiv ℝ (f ∘ affineHomeo x0 L) x w =
      fderiv ℝ f (affineHomeo x0 L x) (L w) := by
  have hL : HasFDerivAt (affineHomeo x0 L) L.toContinuousLinearMap x :=
    L.toContinuousLinearMap.hasFDerivAt.const_add x0
  rw [((hf.differentiable (by simp) _).hasFDerivAt.comp x hL).fderiv]
  rfl

private theorem derivative_smooth {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (w : V) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem ddcomp (x0 : V) (L : V ≃L[ℝ] V) {f : V → ℝ}
    (hf : ContDiff ℝ ∞ f) (x u v : V) :
    fderiv ℝ (fun y => fderiv ℝ (f ∘ affineHomeo x0 L) y v) x u =
      fderiv ℝ (fun y => fderiv ℝ f y (L v)) (affineHomeo x0 L x) (L u) := by
  have hfun : (fun y => fderiv ℝ (f ∘ affineHomeo x0 L) y v) =
      (fun y => fderiv ℝ f y (L v)) ∘ affineHomeo x0 L := funext fun y => dcomp x0 L hf y v
  rw [hfun, dcomp x0 L (derivative_smooth hf (L v))]

private theorem transfer_haar_ae {A F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure A}
    {Q : Set V} {chart : A → V} {m : ℝ≥0∞} (hm : m ≠ 0)
    (hMp : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (m • (volume : Measure V).restrict Q))
    (ret : BaseLp Q F →L[ℝ] Lp F 2 μ)
    (hre : ∀ a, (fun z => ret a z) =ᵐ[μ] (chart ⁻¹' Q).indicator (fun z => a (chart z)))
    {f : V → F} {a : BaseLp Q F} (he : (fun z => a z) =ᵐ[(volume : Measure V).restrict Q] f) :
    (fun z => ret a z) =ᵐ[μ] (chart ⁻¹' Q).indicator (f ∘ chart) := by
  let U := chart ⁻¹' Q
  have hy : (fun z => a z) =ᵐ[m • (volume : Measure V).restrict Q] f :=
    (Measure.ae_ennreal_smul_measure_iff hm).mpr he
  have hz : ∀ᵐ z ∂μ.restrict U, a (chart z) = f (chart z) :=
    hMp.quasiMeasurePreserving.ae_eq_comp hy
  have hz' := ae_imp_of_ae_restrict hz
  refine (hre a).trans ?_
  filter_upwards [hz'] with z hz'
  by_cases hzU : z ∈ U
  · simp only [U] at hzU
    rw [Set.indicator_of_mem hzU, Set.indicator_of_mem hzU]
    exact hz' hzU
  · exact (Set.indicator_of_notMem hzU _).trans (Set.indicator_of_notMem hzU _).symm

private def rankZeroColor {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ads : C ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) : Tensor →L[ℝ] C :=
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
    (0 : Fin 0 → V)
  ads.symm.toLinearIsometry.toContinuousLinearMap.comp ev

private theorem rankZeroColor_value {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ads : C ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (f : Tensor) :
    rankZeroColor ads f = ads.symm (f 0) := rfl

private def postMeasure {A F C : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure A} {Q : Set V} (ret : BaseLp Q C →L[ℝ] Lp C 2 μ) (encode : F →L[ℝ] C) :
    BaseLp Q F →L[ℝ] Lp C 2 μ :=
  ret.comp (encode.compLpL 2 ((volume : Measure V).restrict Q))

private theorem postMeasure_read {A F C : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure A} {Q : Set V} {chart : A → V} {m : ℝ≥0∞} (hm : m ≠ 0)
    (hMp : MeasurePreserving chart (μ.restrict (chart ⁻¹' Q))
      (m • (volume : Measure V).restrict Q))
    (ret : BaseLp Q C →L[ℝ] Lp C 2 μ) (encode : F →L[ℝ] C)
    (hre : ∀ a, (fun z => ret a z) =ᵐ[μ] (chart ⁻¹' Q).indicator (fun z => a (chart z)))
    {f : V → F} {a : BaseLp Q F} (he : (fun z => a z) =ᵐ[(volume : Measure V).restrict Q] f) :
    (fun z => postMeasure ret encode a z) =ᵐ[μ] (chart ⁻¹' Q).indicator (encode ∘ f ∘ chart) := by
  have hea : (fun z => (encode.compLpL 2 ((volume : Measure V).restrict Q) a) z)
      =ᵐ[(volume : Measure V).restrict Q] encode ∘ f :=
    (encode.coeFn_compLpL a).trans (he.fun_comp encode)
  exact transfer_haar_ae hm hMp ret hre hea

private def projections (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    JSlots (JSlots F →L[ℝ] F) :=
  let fst := ContinuousLinearMap.fst ℝ F ((Fin 4 → F) × (Fin 4 → Fin 4 → F))
  let snd := ContinuousLinearMap.snd ℝ F ((Fin 4 → F) × (Fin 4 → Fin 4 → F))
  let first := (ContinuousLinearMap.fst ℝ (Fin 4 → F) (Fin 4 → Fin 4 → F)).comp snd
  let second := (ContinuousLinearMap.snd ℝ (Fin 4 → F) (Fin 4 → Fin 4 → F)).comp snd
  ⟨fst, fun i => (ContinuousLinearMap.proj i).comp first,
    fun i j => (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp second)⟩

section Masks
variable {B F : Type*} [MeasurableSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure B} {V₀ : Set B}

omit [NormedSpace ℝ F] in
private theorem masked_congr {f g : B → F} (h : EqOn f g V₀) :
    V₀.indicator f =ᵐ[μ] V₀.indicator g :=
  Eventually.of_forall fun x => by
    by_cases hx : x ∈ V₀
    · rw [indicator_of_mem hx, indicator_of_mem hx, h hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

private theorem masked_scalar {f : Lp F 2 μ} {v : B → F}
    (M : Lp F 2 μ →L[ℝ] Lp F 2 μ) (a : B → ℝ)
    (hM : ∀ g : Lp F 2 μ, (fun x => M g x) =ᵐ[μ] fun x => a x • g x)
    (hf : (fun x => f x) =ᵐ[μ] V₀.indicator v) :
    (fun x => M f x) =ᵐ[μ] V₀.indicator (fun x => a x • v x) := by
  filter_upwards [hM f, hf] with x hmx hfx
  by_cases hx : x ∈ V₀
  · rw [hmx, hfx, indicator_of_mem hx, indicator_of_mem hx]
  · rw [hmx, hfx, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]

private theorem masked_linear {f : Lp F 2 μ} {v : B → F}
    (M : Lp F 2 μ →L[ℝ] Lp F 2 μ) (a : B → F →L[ℝ] F)
    (hM : ∀ g : Lp F 2 μ, (fun x => M g x) =ᵐ[μ] fun x => a x (g x))
    (hf : (fun x => f x) =ᵐ[μ] V₀.indicator v) :
    (fun x => M f x) =ᵐ[μ] V₀.indicator (fun x => a x (v x)) := by
  filter_upwards [hM f, hf] with x hmx hfx
  by_cases hx : x ∈ V₀
  · rw [hmx, hfx, indicator_of_mem hx, indicator_of_mem hx]
  · rw [hmx, hfx, indicator_of_notMem hx, indicator_of_notMem hx, map_zero]

omit [NormedSpace ℝ F] in
private theorem masked_add {f g : Lp F 2 μ} {v w : B → F}
    (hf : (fun x => f x) =ᵐ[μ] V₀.indicator v)
    (hg : (fun x => g x) =ᵐ[μ] V₀.indicator w) :
    (fun x => (f+g) x) =ᵐ[μ] V₀.indicator (fun x => v x + w x) := by
  filter_upwards [Lp.coeFn_add f g, hf, hg] with x hfg hfx hgx
  rw [show (f+g) x = f x + g x from hfg, hfx, hgx]
  by_cases hx : x ∈ V₀
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, add_zero]

omit [NormedSpace ℝ F] in
private theorem masked_sum {I : Type*} [Fintype I] (f : I → Lp F 2 μ) (v : I → B → F)
    (hf : ∀ i, (fun x => f i x) =ᵐ[μ] V₀.indicator (v i)) :
    (fun x => (∑ i, f i) x) =ᵐ[μ] V₀.indicator (fun x => ∑ i, v i x) := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ f, ae_all_iff.mpr hf] with x hsum hfx
  by_cases hx : x ∈ V₀
  · simpa only [hfx, indicator_of_mem hx] using hsum
  · simpa only [hfx, indicator_of_notMem hx, Finset.sum_const_zero] using hsum

end Masks

run_cmd recordBoundary "SAME_BOUNDED_HAAR_READS_AND_MASKED_SUMS"


section OrdinaryRead
variable {B F : Type*} [MeasurableSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {μ : Measure B}

private theorem ordinary_smul {f : Lp F 2 μ} {g : B → F} (a : ℝ)
    (h : (fun x => f x) =ᵐ[μ] g) :
    (fun x => (a • f) x) =ᵐ[μ] (fun x => a • g x) :=
  (Lp.coeFn_smul a f).trans (h.fun_comp (a • ·))

omit [NormedSpace ℝ F] in
private theorem ordinary_sum {I : Type*} [Fintype I] (f : I → Lp F 2 μ) (g : I → B → F)
    (h : ∀ i, (fun x => f i x) =ᵐ[μ] g i) :
    (fun x => (∑ i, f i) x) =ᵐ[μ] fun x => ∑ i, g i x := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ f, ae_all_iff.mpr h] with x hx hAll
  simpa only [hAll] using hx

private theorem diagonal_multiplier {f : Lp F 2 μ} (Au : Lp F 2 μ →L[ℝ] Lp F 2 μ)
    (q : Prop) [Decidable q] (a : B → ℝ)
    (hAu : (fun x => Au f x) =ᵐ[μ] fun x => a x • f x) :
    (fun x => (Au - if q then ContinuousLinearMap.id ℝ (Lp F 2 μ) else 0) f x) =ᵐ[μ]
      fun x => (a x - if q then 1 else 0) • f x := by
  by_cases hq : q
  · have hS : (fun x => (Au f - f) x) =ᵐ[μ] fun x => (a x - 1) • f x := by
      filter_upwards [Lp.coeFn_sub (Au f) f, hAu] with x hs ha
      rw [show (Au f - f) x = Au f x - f x from hs, ha, sub_smul, one_smul]
    simpa only [hq, ite_true, sub_apply, ContinuousLinearMap.id_apply] using hS
  · simpa only [hq, ite_false, sub_zero] using hAu

end OrdinaryRead

private theorem rankZero_first {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (ads : A ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (w : E4) (v : Fin 4 → Tensor) :
    rankZeroColor ads (firstValue w v) =
      ads.symm (firstValue w (fun i => v i (0 : Fin 0 → V))) := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
    (0 : Fin 0 → V)
  change ads.symm (ev (firstValue w v)) = _
  simp only [firstValue, map_sum, map_smul]
  rfl

private theorem rankZero_second {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (ads : A ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel) (u w : E4) (v : Fin 4 → Fin 4 → Tensor) :
    rankZeroColor ads (secondValue u w v) =
      ads.symm (secondValue u w (fun i j => v i j (0 : Fin 0 → V))) := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
    (0 : Fin 0 → V)
  change ads.symm (ev (secondValue u w v)) = _
  simp only [secondValue, map_sum, map_smul]
  rfl

private theorem actual_coefficient_contractions {A C : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (ads : A ≃ₗᵢ[ℝ] C) (L : E4 ≃L[ℝ] E4) (g : Mat4)
    (a : Fin 4 → Fin 4 → ℝ) (b : Fin 4 → A →L[ℝ] A) (c : A →L[ℝ] A)
    (lower : Fin 4 → C →L[ℝ] C) (zero : C →L[ℝ] C)
    (ha : ∀ i j, a i j = (if i = j then 1 else 0) -
      mInv (fun k l => bin g (L (dir k)) (L (dir l))) i j)
    (hb : ∀ i v, b i v = ads.symm ((∑ j : Fin 4, (L.symm (dir j)).ofLp i • lower j) (ads v)))
    (hc : ∀ v, c v = ads.symm (zero (ads v)))
    (u0 : C) (u1 : Fin 4 → C) (u2 : Fin 4 → Fin 4 → C) :
    (∑ i : Fin 4, ∑ j : Fin 4, (a i j - (if i = j then 1 else 0)) •
          ads.symm (secondValue (L (dir i)) (L (dir j)) u2)) +
      (∑ i : Fin 4, b i (ads.symm (firstValue (L (dir i)) u1))) + c (ads.symm u0) =
      ads.symm (-(∑ i : Fin 4, ∑ j : Fin 4, mInv g i j • u2 i j) +
        (∑ i : Fin 4, lower i (u1 i)) + zero u0) := by
  have hp (i j : Fin 4) : a i j - (if i = j then 1 else 0) =
      -mInv (fun k l => bin g (L (dir k)) (L (dir l))) i j := by rw [ha]; abel
  have hPrincipal :
      (∑ i : Fin 4, ∑ j : Fin 4, (a i j - (if i = j then 1 else 0)) •
          ads.symm (secondValue (L (dir i)) (L (dir j)) u2)) =
      ads.symm (-(∑ i : Fin 4, ∑ j : Fin 4, mInv g i j • u2 i j)) := by
    rw [← principal_values L g u2]
    simp only [hp, neg_smul, Finset.sum_neg_distrib, map_neg, map_sum, map_smul]
  have hLower : (∑ i : Fin 4, b i (ads.symm (firstValue (L (dir i)) u1))) =
      ads.symm (∑ i : Fin 4, lower i (u1 i)) := by
    rw [← lower_values L lower u1]
    simp only [hb, LinearIsometryEquiv.apply_symm_apply, map_sum]
  rw [hPrincipal, hLower, hc, LinearIsometryEquiv.apply_symm_apply, map_add, map_add]

private theorem a0_form {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Au T : Fin 4 → Fin 4 → H →L[ℝ] H) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      (Au i j - if i = j then ContinuousLinearMap.id ℝ H else 0).comp (T i j)) =
      -(∑ i : Fin 4, T i i) + ∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j) := by
  classical
  have hA (i j : Fin 4) :
      (Au i j - if i = j then ContinuousLinearMap.id ℝ H else 0).comp (T i j) =
        (Au i j).comp (T i j) - if i = j then T i j else 0 := by
    by_cases h : i = j
    · simp only [h, ite_true, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp]
    · simp only [h, ite_false, sub_zero]
  have hDiag : (∑ i : Fin 4, ∑ j : Fin 4, if i = j then T i j else 0) = ∑ i : Fin 4, T i i := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  simp_rw [hA, Finset.sum_sub_distrib, hDiag]
  abel

run_cmd recordBoundary "POINTWISE_NATIVE_COEFFICIENT_COMPARISON_AND_DIAGONAL_FORM"


set_option linter.unusedTactic false in
private theorem uncut_columns {X F C B : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [MeasurableSpace B]
    {μ : Measure B} {Q : Set V}
    (chart : B → V) (w : Fin 4 → V) (read : X →L[ℝ] JSlots (BaseLp Q F))
    (ret : BaseLp Q F →L[ℝ] Lp C 2 μ) (encode : F →L[ℝ] C)
    (hRet : ∀ (f : BaseLp Q F) {g : V → F}, (fun y => f y) =ᵐ[(volume : Measure V).restrict Q] g →
      (fun z => ret f z) =ᵐ[μ] (chart ⁻¹' Q).indicator (encode ∘ g ∘ chart)) :
    ∃ (U0 : X →L[ℝ] Lp C 2 μ) (U1 : Fin 4 → X →L[ℝ] Lp C 2 μ)
        (U2 : Fin 4 → Fin 4 → X →L[ℝ] Lp C 2 μ),
      (∀ x : X, (fun z => U0 x z) =ᵐ[μ] (chart ⁻¹' Q).indicator (fun z => encode ((read x).1 (chart z)))) ∧
      (∀ (x : X) i, (fun z => U1 i x z) =ᵐ[μ] (chart ⁻¹' Q).indicator (fun z =>
        encode (firstValue (w i) (fun k => (read x).2.1 k (chart z))))) ∧
      (∀ (x : X) i j, (fun z => U2 i j x z) =ᵐ[μ] (chart ⁻¹' Q).indicator (fun z =>
        encode (secondValue (w i) (w j) (fun k l => (read x).2.2 k l (chart z))))) := by
  let p := projections (BaseLp Q F)
  let pre1 (i : Fin 4) : X →L[ℝ] BaseLp Q F :=
    ∑ k : Fin 4, (w i).ofLp k • (p.2.1 k).comp read
  let pre2 (i j : Fin 4) : X →L[ℝ] BaseLp Q F :=
    ∑ k : Fin 4, ∑ l : Fin 4, ((w i).ofLp k * (w j).ofLp l) • (p.2.2 k l).comp read
  refine ⟨ret.comp (p.1.comp read), (fun i => ret.comp (pre1 i)),
    (fun i j => ret.comp (pre2 i j)), ?_, ?_, ?_⟩
  · intro x
    exact hRet (read x).1 EventuallyEq.rfl
  · intro x i
    have hPre : pre1 i x = ∑ k : Fin 4, (w i).ofLp k • (read x).2.1 k := by
      simp only [pre1, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
      rfl
    have hReadPre : (fun y => pre1 i x y) =ᵐ[(volume : Measure V).restrict Q]
        (fun y => firstValue (w i) (fun k => (read x).2.1 k y)) := by
      rw [hPre]
      exact ordinary_sum _ _ (fun k => ordinary_smul _ EventuallyEq.rfl)
    exact hRet (pre1 i x) hReadPre
  · intro x i j
    have hPre : pre2 i j x = ∑ k : Fin 4, ∑ l : Fin 4,
        ((w i).ofLp k * (w j).ofLp l) • (read x).2.2 k l := by
      simp only [pre2, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
      rfl
    have hReadPre : (fun y => pre2 i j x y) =ᵐ[(volume : Measure V).restrict Q]
        (fun y => secondValue (w i) (w j) (fun k l => (read x).2.2 k l y)) := by
      rw [hPre]
      exact ordinary_sum _ _ (fun k => ordinary_sum _ _ (fun l => ordinary_smul _ EventuallyEq.rfl))
    exact hRet (pre2 i j x) hReadPre

run_cmd recordBoundary "GENERIC_L2_UNCUT_COLUMNS_TYPED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_physical_native_operator_and_periodic_graph_have_the_literal_compact_left_comparison :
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ U →
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := Lp Cf 2 muQ;
    let Z := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
    ∀ X : Submodule ℝ Jnative, (X : Set Jnative) = Xnative →
      ∀ read : X →L[ℝ] Z,
        (∀ (a : Core) (x : X),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
          ∀ θ : Model 4 → Cf, ContDiffOn ℝ ∞ θ U →
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
              θ z.val v = C.fiberIsometry z (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            (fun z : Model 4 => (read x).1 z) =ᵐ[muQ] θ ∧
            (∀ i, (fun z : Model 4 => (read x).2.1 i z) =ᵐ[muQ]
              (fun z => fderiv ℝ θ z (dir i))) ∧
            ∀ i j, (fun z : Model 4 => (read x).2.2 i j z) =ᵐ[muQ]
              (fun z => fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) z (dir i))) →
      let YJet := ASDDomains.JetSpace μ 0 0;
      let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
      let Mat := Matrix (Fin 4) (Fin 4) ℝ;
      let mi := fun (Gm : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv Gm;
      let eval0 := fun (f : L) (z : Model 4) => f z (0 : Fin 0 → Model 4);
      ∀ (Y : Submodule ℝ YJet), (Y : Set YJet) = Ynative →
      ∀ (readY : Y →L[ℝ] L) (N0 : X →L[ℝ] Y) (Eval : Z →L[ℝ] L),
        readY.comp N0 = Eval.comp read →
      ∀ (gram : Model 4 → Mat) (lower : Fin 4 → Model 4 → ad →L[ℝ] ad)
        (zero : Model 4 → ad →L[ℝ] ad),
        (∀ z ∈ Q, Matrix.PosDef (gram z)) →
        (∀ v : Z, (fun z => eval0 (Eval v) z) =ᵐ[muQ]
          (fun z => -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram z) i j • eval0 (v.2.2 i j) z) +
            (∑ i : Fin 4, lower i z (eval0 (v.2.1 i) z)) + zero z (eval0 v.1 z))) →
      ∀ r : ℕ,
      let A := EuclideanSpace ℝ (Fin r);
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let Tor := UnitAddTorus (Fin 4);
      let muT := (volume : Measure Tor);
      let H := Lp A 2 muT;
      let LC := Lp ℂ 2 muT;
      let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
      let coeff := fun k : Fin r =>
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).compLpL 2 muT;
      let q := fun m : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (m i : ℝ)^2;
      let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : Model 4);
      let box : Set (Model 4) := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
      ∀ (ads : A ≃ₗᵢ[ℝ] ad) (x0 : Model 4) (Laff : Model 4 ≃L[ℝ] Model 4),
        let coord := fun x : Model 4 => x0 + Laff x;
        let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
        0 < jac → Measure.map coord (volume : Measure (Model 4)) = ENNReal.ofReal jac⁻¹ • volume →
        Q ⊆ coord '' box →
        let chart := coord ∘ physRead;
        let V := chart ⁻¹' Q;
        ∀ (χ η : Model 4 → ℝ), ContDiff ℝ ∞ χ → ContDiff ℝ ∞ η →
          tsupport χ ⊆ Q → tsupport η ⊆ Q →
          (∀ z ∈ tsupport χ, η =ᶠ[𝓝 z] (fun _ => 1)) →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((q m : ℂ)⁻¹) * F.repr (coeff k f) m) →
          (∀ (f : H) k i m, F.repr (coeff k (D i f)) m =
            (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) →
          (∀ (f : H) k i j m, F.repr (coeff k (T i j f)) m =
            (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) →
          let v0 := fun (x : X) (y : Model 4) => (read x).1 y (0 : Fin 0 → Model 4);
          let v1 := fun (x : X) (y u : Model 4) =>
            ∑ i : Fin 4, u.ofLp i • (read x).2.1 i y (0 : Fin 0 → Model 4);
          let v2 := fun (x : X) (y u v : Model 4) =>
            ∑ i : Fin 4, ∑ j : Fin 4, (u.ofLp i * v.ofLp j) • (read x).2.2 i j y (0 : Fin 0 → Model 4);
          IsCompactOperator J0 →
          (∀ i, IsCompactOperator (D i)) →
          let d := fun (κ : Model 4 → ℝ) y u => fderiv ℝ κ y u;
          let dd := fun (κ : Model 4 → ℝ) y u v => fderiv ℝ (fun t => d κ t v) y u;
          let u0 := fun (κ : Model 4 → ℝ) x y => ads.symm (κ y • v0 x y);
          let u1 := fun (κ : Model 4 → ℝ) x y u =>
            ads.symm (κ y • v1 x y u + d κ y u • v0 x y);
          let u2 := fun (κ : Model 4 → ℝ) x y u v => ads.symm
            (κ y • v2 x y u v + d κ y u • v1 x y v + (d κ y v • v1 x y u + dd κ y u v • v0 x y));
          let Reads := fun (κ : Model 4 → ℝ) (In : X →L[ℝ] H) =>
            ∀ x : X,
              (fun z : Tor => J0 (In x) z) =ᵐ[muT] V.indicator (fun z => u0 κ x (chart z)) ∧
              (∀ i, (fun z : Tor => D i (In x) z) =ᵐ[muT]
                V.indicator (fun z => u1 κ x (chart z) (Laff (dir i)))) ∧
              ∀ i j, (fun z : Tor => T i j (In x) z) =ᵐ[muT]
                V.indicator (fun z => u2 κ x (chart z) (Laff (dir i)) (Laff (dir j)));
          ∀ (In Bigger : X →L[ℝ] H), Reads χ In → Reads η Bigger →
          let ghat := fun y : Model 4 => (fun i j : Fin 4 =>
            ∑ k : Fin 4, ∑ l : Fin 4,
              (Laff (dir i)).ofLp k * gram (coord y) k l * (Laff (dir j)).ofLp l : Mat);
          let bhat := fun i y =>
            ∑ j : Fin 4, (Laff.symm (dir j)).ofLp i • lower j (coord y);
          ∀ (a : Fin 4 → Fin 4 → Model 4 → ℝ)
            (b : Fin 4 → Model 4 → A →L[ℝ] A) (c : Model 4 → A →L[ℝ] A),
            (∀ y : Model 4, coord y ∈ Q →
              (∀ i j, a i j y = (if i = j then 1 else 0) - mi (ghat y) i j) ∧
              (∀ (i : Fin 4) (v : A), b i y v = ads.symm (bhat i y (ads v))) ∧
              (∀ v : A, c y v = ads.symm (zero (coord y) (ads v)))) →
          ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu M : H →L[ℝ] H),
            (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[muT] fun z => a i j (physRead z) • f z) →
            (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[muT] fun z => b i (physRead z) (f z)) →
            (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[muT] fun z => c (physRead z) (f z)) →
            (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => χ (chart z) • f z) →
            let Pper := -(∑ i : Fin 4, T i i) +
              (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
              (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
            ∃ (IY : Y →L[ℝ] H) (W : X →L[ℝ] H),
              (∀ y : Y, (fun z : Tor => IY y z) =ᵐ[muT]
                V.indicator (fun z => ads.symm (eval0 (readY y) (chart z)))) ∧
              Pper.comp In = M.comp (IY.comp N0) + W ∧ IsCompactOperator W

    := by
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
  dsimp only
  intro _hGeom s Q hQ hQU X _hX read _hCore Y _hY readY N0 Eval hInter
    gram lower zero _hPos hEval r
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  intro ads x0 Laff hJac hVol hBox χ η hχ hη hχQ hηQ hNear J0 D T _hJ _hD _hT hCJ hCD
    In Bigger hIn hBigger a b c hCoef Au Bu Cu M hAu hBu hCu hM
  run_tac liftM (recordBoundary "LITERAL_NATIVE_GRAPH_INPUTS_INTRODUCED")
  let A := EuclideanSpace ℝ (Fin r)
  let Tor := UnitAddTorus (Fin 4)
  let μT := (volume : Measure Tor)
  let H := Lp A 2 μT
  let L := BaseLp Q Tensor
  let wave (z : Tor) : V := WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let aff := affineHomeo x0 Laff
  let coord : V → V := aff
  let chart : Tor → V := coord ∘ wave
  let V₀ := chart ⁻¹' Q
  let m := ((2 * Real.pi)^4)⁻¹ * |LinearMap.det Laff.toLinearEquiv.toLinearMap|⁻¹
  have hm : 0 < m :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hBox' : Q ⊆ coord '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi} := by
    intro x hx
    obtain ⟨z, hz, hEq⟩ := hBox hx
    exact ⟨z, (fun i => ⟨(hz i).1, (hz i).2.le⟩), hEq⟩
  run_tac liftM (recordBoundary "EXACT_B1174_AFFINE_BOX_AND_MASS")
  obtain ⟨hEmb, hMap, _, _, _, ret, _, hRet, _, _, _, _, _, _, _⟩ :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      A x0 Laff hJac hVol Q hQ hBox'
  run_tac liftM (recordBoundary "ACTUAL_B1174_RETURN_APPLIED")
  have hEmb' : MeasurableEmbedding chart := hEmb
  have hMap' : MeasurePreserving chart (μT.restrict V₀)
      (ENNReal.ofReal m • (volume : Measure V).restrict Q) := hMap
  let KColor := BaseLp Q A
  let retColor : KColor →L[ℝ] H := ret
  have hRetColor (g : KColor) : (fun z : Tor => retColor g z) =ᵐ[μT]
      V₀.indicator (fun z => g (chart z)) := hRet g
  run_tac liftM (recordBoundary "B1174_AFFINE_EMBEDDING_RECIPES_TYPED")
  have hMeas : Measurable wave := by
    have he : (aff.symm : V → V) ∘ chart = wave := funext fun z => aff.symm_apply_apply (wave z)
    rw [← he]
    exact aff.symm.continuous.measurable.comp hEmb'.measurable
  run_tac liftM (recordBoundary "EXACT_PERIODIC_COORDINATE_MEASURABLE")
  letI : NormedAddCommGroup A := inferInstance
  letI : NormedSpace ℝ A := inferInstance
  letI : NormedAddCommGroup Tensor := inferInstance
  letI : NormedSpace ℝ Tensor := inferInstance
  let encode : Tensor →L[ℝ] A := rankZeroColor (C := A) ads
  let retA : L →L[ℝ] H :=
    postMeasure (A := Tor) (F := Tensor) (C := A) (μ := μT) (Q := Q) retColor encode
  run_tac liftM (recordBoundary "EXACT_RANK_ZERO_AFFINE_RETURN_TYPED")
  let IY : Y →L[ℝ] H := retA.comp readY
  have hRetA (f : L) {g : V → Tensor} (hg : (fun y => f y) =ᵐ[(volume : Measure V).restrict Q] g) :
      (fun z => retA f z) =ᵐ[μT] V₀.indicator (encode ∘ g ∘ chart) :=
    postMeasure_read (A := Tor) (F := Tensor) (C := A) (μ := μT) (Q := Q)
      (chart := chart) hm0 hMap' retColor encode hRetColor hg
  run_tac liftM (recordBoundary "EXACT_GENERAL_ENCODED_HAAR_READ")
  have hIY (y : Y) : (fun z => IY y z) =ᵐ[μT]
      V₀.indicator (fun z => ads.symm ((readY y) (chart z) (0 : Fin 0 → V))) := by
    have hr := hRetA (readY y) (g := fun x => readY y x) EventuallyEq.rfl
    exact hr
  run_tac liftM (recordBoundary "ACTUAL_B1174_READ_AND_TARGET_RETURN_TYPED")
  obtain ⟨U0,U1,U2,hU₀,hU₁,hU₂⟩ :=
    uncut_columns (X := X) (F := Tensor) (C := A) (B := Tor) (μ := μT) (Q := Q)
      chart (fun i => Laff (dir i)) read retA encode hRetA
  let v0 (x : X) (y : V) := (read x).1 y (0 : Fin 0 → V)
  let v1 (x : X) (y u : V) := firstValue u (fun i => (read x).2.1 i y (0 : Fin 0 → V))
  let v2 (x : X) (y u v : V) := secondValue u v (fun i j => (read x).2.2 i j y (0 : Fin 0 → V))
  let rows0 (x : X) (z : Tor) := ads.symm (v0 x (chart z))
  let rows1 (x : X) (i : Fin 4) (z : Tor) := ads.symm (v1 x (chart z) (Laff (dir i)))
  let rows2 (x : X) (i j : Fin 4) (z : Tor) :=
    ads.symm (v2 x (chart z) (Laff (dir i)) (Laff (dir j)))
  have hU0 (x : X) : (fun z => U0 x z) =ᵐ[μT] V₀.indicator (rows0 x) := hU₀ x
  have hU1 (x : X) (i : Fin 4) : (fun z => U1 i x z) =ᵐ[μT] V₀.indicator (rows1 x i) :=
    (hU₁ x i).trans (masked_congr fun z _ =>
      rankZero_first ads (Laff (dir i)) (fun k => (read x).2.1 k (chart z)))
  have hU2 (x : X) (i j : Fin 4) : (fun z => U2 i j x z) =ᵐ[μT] V₀.indicator (rows2 x i j) :=
    (hU₂ x i j).trans (masked_congr fun z _ =>
      rankZero_second ads (Laff (dir i)) (Laff (dir j)) (fun k l => (read x).2.2 k l (chart z)))
  run_tac liftM (recordBoundary "EXACT_B1174_UNCUT_NATIVE_SOURCE_AND_TARGET_READS")
  let χflat := χ ∘ coord
  let ηflat := η ∘ coord
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add Laff.toContinuousLinearMap.contDiff
  have hχflat : ContDiff ℝ ∞ χflat := hχ.comp hCoord
  have hηflat : ContDiff ℝ ∞ ηflat := hη.comp hCoord
  have hχComp₀ : HasCompactSupport χ := hQ.of_isClosed_subset (isClosed_tsupport _) hχQ
  have hηComp₀ : HasCompactSupport η := hQ.of_isClosed_subset (isClosed_tsupport _) hηQ
  have hχComp : HasCompactSupport χflat := by
    change IsCompact (tsupport (χ ∘ aff))
    rw [tsupport_comp_eq_preimage]
    exact aff.isCompact_preimage.mpr hχComp₀
  have hηComp : HasCompactSupport ηflat := by
    change IsCompact (tsupport (η ∘ aff))
    rw [tsupport_comp_eq_preimage]
    exact aff.isCompact_preimage.mpr hηComp₀
  have hNear' (x : V) (hx : x ∈ tsupport χflat) : ηflat =ᶠ[𝓝 x] (fun _ => 1) := by
    change x ∈ tsupport (χ ∘ aff) at hx
    rw [tsupport_comp_eq_preimage] at hx
    have ha := hNear (coord x) hx
    exact ha.comp_tendsto (hCoord.continuous.continuousAt (x := x))
  choose M1 hM1 using (fun i : Fin 4 =>
    bounded_cutoff_multiplier (F := A) (μ := μT) hMeas
      (derivative_smooth hχflat (dir i)).continuous (hχComp.fderiv_apply ℝ (dir i)))
  choose M2 hM2 using (fun (i j : Fin 4) =>
    bounded_cutoff_multiplier (F := A) (μ := μT) hMeas
      (derivative_smooth (derivative_smooth hχflat (dir j)) (dir i)).continuous
      ((hχComp.fderiv_apply ℝ (dir j)).fderiv_apply ℝ (dir i)))
  obtain ⟨Mη, hMη⟩ := bounded_cutoff_multiplier (F := A) (μ := μT) hMeas hηflat.continuous hηComp
  choose Mη1 hMη1 using (fun i : Fin 4 =>
    bounded_cutoff_multiplier (F := A) (μ := μT) hMeas
      (derivative_smooth hηflat (dir i)).continuous (hηComp.fderiv_apply ℝ (dir i)))
  have hMχ (f : H) : (fun z => M f z) =ᵐ[μT] fun z => χflat (wave z) • f z := hM f
  run_tac liftM (recordBoundary "ACTUAL_CUTOFF_DERIVATIVE_MULTIPLIERS_AND_LARGER_PLATEAU")
  let cut0 (κ : V → ℝ) (x : X) (z : Tor) := ads.symm (κ (chart z) • v0 x (chart z))
  let cut1 (κ : V → ℝ) (x : X) (i : Fin 4) (z : Tor) :=
    ads.symm (κ (chart z) • v1 x (chart z) (Laff (dir i)) +
      fderiv ℝ κ (chart z) (Laff (dir i)) • v0 x (chart z))
  let cut2 (κ : V → ℝ) (x : X) (i j : Fin 4) (z : Tor) :=
    ads.symm (κ (chart z) • v2 x (chart z) (Laff (dir i)) (Laff (dir j)) +
      fderiv ℝ κ (chart z) (Laff (dir i)) • v1 x (chart z) (Laff (dir j)) +
      (fderiv ℝ κ (chart z) (Laff (dir j)) • v1 x (chart z) (Laff (dir i)) +
      fderiv ℝ (fun y => fderiv ℝ κ y (Laff (dir j))) (chart z) (Laff (dir i)) • v0 x (chart z)))
  have product0 (κ : V → ℝ) (K0 : X →L[ℝ] H) (MK : H →L[ℝ] H)
      (hK : ∀ f : H, (fun z => MK f z) =ᵐ[μT] fun z => κ (chart z) • f z)
      (hCut : ∀ x : X, (fun z => K0 x z) =ᵐ[μT] V₀.indicator (cut0 κ x)) :
      K0 = MK.comp U0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    have ha := masked_scalar MK _ hK (hU0 x)
    exact (hCut x).trans ((masked_congr fun z _ => ads.symm.map_smul _ _).trans ha.symm)
  have product1 (κ : V → ℝ) (hκ : ContDiff ℝ ∞ κ) (K1 : X →L[ℝ] H)
      (MK MK1 : H →L[ℝ] H) (i : Fin 4)
      (hK : ∀ f : H, (fun z => MK f z) =ᵐ[μT] fun z => κ (chart z) • f z)
      (hK1 : ∀ f : H, (fun z => MK1 f z) =ᵐ[μT] fun z => part (κ ∘ coord) i (wave z) • f z)
      (hCut : ∀ x : X, (fun z => K1 x z) =ᵐ[μT] V₀.indicator (cut1 κ x i)) :
      K1 = MK.comp (U1 i) + MK1.comp U0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    have ha := masked_add (masked_scalar MK _ hK (hU1 x i))
      (masked_scalar MK1 _ hK1 (hU0 x))
    refine (hCut x).trans ((masked_congr ?_).trans ha.symm)
    intro z _
    have hd : part (κ ∘ coord) i (wave z) = fderiv ℝ κ (chart z) (Laff (dir i)) :=
      dcomp x0 Laff hκ (wave z) (dir i)
    simp only [cut1, rows1, rows0, hd, map_add, map_smul]
  have hJIn : J0.comp In = M.comp U0 := product0 χ _ M hM (fun x => (hIn x).1)
  have hDIn (i : Fin 4) : (D i).comp In = M.comp (U1 i) + (M1 i).comp U0 :=
    product1 χ hχ _ M (M1 i) i hM (hM1 i) (fun x => (hIn x).2.1 i)
  have hJBigger : J0.comp Bigger = Mη.comp U0 :=
    product0 η _ Mη hMη (fun x => (hBigger x).1)
  have hDBigger (i : Fin 4) : (D i).comp Bigger = Mη.comp (U1 i) + (Mη1 i).comp U0 :=
    product1 η hη _ Mη (Mη1 i) i hMη (hMη1 i) (fun x => (hBigger x).2.1 i)
  have hTIn (i j : Fin 4) : (T i j).comp In = M.comp (U2 i j) +
      ((M1 i).comp (U1 j) + (M1 j).comp (U1 i) + (M2 i j).comp U0) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    have ha := masked_add (masked_scalar M _ hM (hU2 x i j))
      (masked_add (masked_add (masked_scalar (M1 i) _ (hM1 i) (hU1 x j))
        (masked_scalar (M1 j) _ (hM1 j) (hU1 x i)))
        (masked_scalar (M2 i j) _ (hM2 i j) (hU0 x)))
    have hh : (fun z => (T i j) (In x) z) =ᵐ[μT] V₀.indicator (cut2 χ x i j) :=
      (hIn x).2.2 i j
    refine hh.trans ((masked_congr ?_).trans ha.symm)
    intro z _
    have hd (k : Fin 4) : fderiv ℝ χflat (wave z) (dir k) =
        fderiv ℝ χ (chart z) (Laff (dir k)) :=
      dcomp x0 Laff hχ (wave z) (dir k)
    have hdd : fderiv ℝ (fun y => fderiv ℝ χflat y (dir j)) (wave z) (dir i) =
        fderiv ℝ (fun y => fderiv ℝ χ y (Laff (dir j))) (chart z) (Laff (dir i)) :=
      ddcomp x0 Laff hχ (wave z) (dir i) (dir j)
    simp only [cut2, rows2, rows1, rows0, χflat, Function.comp_apply, ← hd, ← hdd,
      map_add, map_smul, add_assoc]
    rfl
  run_tac liftM (recordBoundary "SAME_CHI_AND_ETA_GRAPH_PRODUCTS")
  let A0 (i j : Fin 4) := Au i j - if i = j then ContinuousLinearMap.id ℝ H else 0
  let PU := (∑ i : Fin 4, ∑ j : Fin 4, (A0 i j).comp (U2 i j)) +
    (∑ i : Fin 4, (Bu i).comp (U1 i)) + Cu.comp U0
  have hPU : PU = IY.comp N0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    have hA0 (f : H) (i j : Fin 4) : (fun z => A0 i j f z) =ᵐ[μT]
        fun z => (a i j (wave z) - (if i = j then 1 else 0)) • f z :=
      diagonal_multiplier (Au i j) (i = j) (fun z => a i j (wave z)) (hAu f i j)
    have hPrincipal := masked_sum (fun i : Fin 4 => ∑ j : Fin 4, A0 i j (U2 i j x)) _
      (fun i => masked_sum (fun j : Fin 4 => A0 i j (U2 i j x)) _
        (fun j => masked_scalar (A0 i j) _ (fun f => hA0 f i j) (hU2 x i j)))
    have hLower := masked_sum (fun i : Fin 4 => Bu i (U1 i x)) _
      (fun i => masked_linear (Bu i) _ (fun f => hBu f i) (hU1 x i))
    have hZero := masked_linear Cu _ hCu (hU0 x)
    have hCompare := masked_add (masked_add hPrincipal hLower) hZero
    have hReadEq : readY (N0 x) = Eval (read x) :=
      congrArg (fun f : X →L[ℝ] L => f x) hInter
    have hColor : (fun y => encode (Eval (read x) y)) =ᵐ[(volume : Measure V).restrict Q]
        (fun y => ads.symm (-(∑ i : Fin 4, ∑ j : Fin 4, mInv (gram y) i j •
          (read x).2.2 i j y (0 : Fin 0 → V)) +
          (∑ i : Fin 4, lower i y ((read x).2.1 i y (0 : Fin 0 → V))) +
            zero y (v0 x y))) :=
      (hEval (read x)).fun_comp ads.symm
    have hYRead : (fun z => IY (N0 x) z) =ᵐ[μT] V₀.indicator
        (fun z => ads.symm (-(∑ i : Fin 4, ∑ j : Fin 4, mInv (gram (chart z)) i j •
          (read x).2.2 i j (chart z) (0 : Fin 0 → V)) +
          (∑ i : Fin 4, lower i (chart z) ((read x).2.1 i (chart z) (0 : Fin 0 → V))) +
            zero (chart z) (v0 x (chart z)))) := by
      change (fun z => retA (readY (N0 x)) z) =ᵐ[μT] _
      rw [hReadEq]
      exact transfer_haar_ae (A := Tor) (F := A) (μ := μT) (Q := Q)
        (chart := chart) hm0 hMap' retColor hRetColor
        ((encode.coeFn_compLpL (Eval (read x))).trans hColor)
    have hLeft : PU x = ((∑ i : Fin 4, ∑ j : Fin 4, A0 i j (U2 i j x)) +
        (∑ i : Fin 4, Bu i (U1 i x))) + Cu (U0 x) := by
      simp only [PU, add_apply, sum_apply, ContinuousLinearMap.comp_apply]
    change (fun z => PU x z) =ᵐ[μT] fun z => IY (N0 x) z
    rw [hLeft]
    refine hCompare.trans ((masked_congr ?_).trans hYRead.symm)
    intro z hz
    obtain ⟨ha, hb, hc⟩ := hCoef (wave z) hz
    exact actual_coefficient_contractions ads Laff (gram (chart z))
      (fun i j => a i j (wave z)) (fun i => b i (wave z)) (c (wave z))
      (fun i => lower i (chart z)) (zero (chart z)) ha hb hc (v0 x (chart z))
      (fun i => (read x).2.1 i (chart z) (0 : Fin 0 → V))
      (fun i j => (read x).2.2 i j (chart z) (0 : Fin 0 → V))
  run_tac liftM (recordBoundary "PERIODIC_PU_IS_SAME_ACTUAL_IY_NATIVE_OPERATOR")
  let P := (∑ i : Fin 4, ∑ j : Fin 4, (A0 i j).comp (T i j)) +
    (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0
  let K0 := (∑ i : Fin 4, ∑ j : Fin 4, (A0 i j).comp (M2 i j)) +
    (∑ i : Fin 4, (Bu i).comp (M1 i))
  let K1 (j : Fin 4) := ∑ i : Fin 4, (A0 i j + A0 j i).comp (M1 i)
  let W := K0.comp (J0.comp Bigger) + ∑ j : Fin 4, (K1 j).comp ((D j).comp Bigger)
  have hOut : P.comp In = M.comp PU + W ∧ IsCompactOperator W :=
    OriginalASDLeftBodyCutoffCommutesModuloTheSameCompactFirstJets.same_body_left_graph_commutator_is_the_compact_sum_of_the_actual_first_jets
      r X J0 D T hCJ hCD χflat ηflat hχflat hηflat hNear' a b c Au Bu Cu hAu hBu hCu
      M Mη M1 Mη1 M2 hMχ (fun f i => hM1 i f) (fun f i j => hM2 i j f) hMη
      (fun f i => hMη1 i f) U0 U1 U2 In Bigger hJIn hDIn hTIn hJBigger hDBigger
  refine ⟨IY, W, hIY, ?_, hOut.2⟩
  have hP : P = -(∑ i : Fin 4, T i i) +
      (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
      (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0 := by
    unfold P A0
    rw [a0_form]
  simpa only [hP, hPU] using hOut.1

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLeftPhysicalScalarGraphHasTheSameCompactPeriodicComparison
