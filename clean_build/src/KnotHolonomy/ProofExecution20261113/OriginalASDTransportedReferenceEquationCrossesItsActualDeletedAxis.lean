import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisScalarInverseBootstrapsTheSameSolution
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTransportedReferenceEquationCrossesItsActualDeletedAxis

universe u


open KnotHolonomy.ProofExecution20261113

private abbrev X := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev dir (i : Fin 4) : X := EuclideanSpace.single i 1
private abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : X → F) (i : Fin 4) (x : X) : F := fderiv ℝ v x (dir i)

private abbrev Test (W : Set X) (v : X → Ad) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W

private abbrev Flat (W : Set X) := (volume : Measure X).restrict W
private abbrev Density (W : Set X) (r : X → ℝ) :=
  (Flat W).withDensity (fun x => ENNReal.ofReal (r x))

private def markBoundary (stage : String) : IO Unit := do
  let message := s!"AGY68:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_22b5f9e7aed9_AGY68_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd markBoundary "IMPORTS_READY"

private theorem mem_continuous {F : Type*} [NormedAddCommGroup F]
    {W U : Set X} (hW : IsOpen W) (hC : IsCompact (closure W))
    (hCU : closure W ⊆ U) {v : X → F} (hv : ContinuousOn v U) :
    MemLp v 2 (Flat W) := by
  let : IsFiniteMeasure (Flat W) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt (hC.measure_lt_top (μ := (volume : Measure X)))).ne
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (hv.mono hCU)
  exact MemLp.of_bound ((hv.mono (subset_closure.trans hCU)).aestronglyMeasurable hW.measurableSet)
    B ((ae_restrict_mem hW.measurableSet).mono fun x hx => hB x (subset_closure hx))

private theorem samemeasure_memLp {W : Set X} (hW : IsOpen W)
    {r : X → ℝ} {c : ℝ} (hc : 0 < c) (hFloor : ∀ x ∈ W, c ≤ r x)
    (v : Lp Ad 2 (Density W r)) : MemLp (fun x => v x) 2 (Flat W) := by
  let k := ENNReal.ofReal c
  have hk0 : k ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hkT : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hLower : k • Flat W ≤ Density W r := by
    rw [← withDensity_const k]
    apply withDensity_mono
    exact (ae_restrict_mem hW.measurableSet).mono fun x hx => ENNReal.ofReal_le_ofReal (hFloor x hx)
  have hLe : Flat W ≤ k⁻¹ • Density W r := calc
    Flat W = k⁻¹ • (k • Flat W) := by rw [smul_smul, ENNReal.inv_mul_cancel hk0 hkT, one_smul]
    _ ≤ _ := by gcongr
  exact (Lp.memLp v).of_measure_le_smul (ENNReal.inv_ne_top.2 hk0) hLe

private theorem scale_mem {W U : Set X} (hW : IsOpen W) (hC : IsCompact (closure W))
    (hCU : closure W ⊆ U) {a : X → ℝ} (ha : ContinuousOn a U)
    {v : X → Ad} (hv : MemLp v 2 (Flat W)) :
    MemLp (fun x => a x • v x) 2 (Flat W) := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (ha.mono hCU)
  apply hv.of_le_mul (((ha.mono (subset_closure.trans hCU)).aestronglyMeasurable hW.measurableSet).smul
    hv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
  change ‖a x • v x‖ ≤ B * ‖v x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB x (subset_closure hx)) (norm_nonneg _)

private theorem action_mem {W U : Set X} (hW : IsOpen W) (hC : IsCompact (closure W))
    (hCU : closure W ⊆ U) {a : X → EndAd} (ha : ContinuousOn a U)
    {v : X → Ad} (hv : MemLp v 2 (Flat W)) :
    MemLp (fun x => a x (v x)) 2 (Flat W) := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (ha.mono hCU)
  have ham : AEStronglyMeasurable a (Flat W) :=
    (ha.mono (subset_closure.trans hCU)).aestronglyMeasurable hW.measurableSet
  have heval : Continuous (fun p : EndAd × Ad => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply hv.of_le_mul (heval.comp_aestronglyMeasurable (ham.prodMk hv.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
  exact ((a x).le_opNorm (v x)).trans
    (mul_le_mul_of_nonneg_right (hB x (subset_closure hx)) (norm_nonneg _))

private theorem pairing {μ : Measure X} {f g : X → Ad} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ ∧
      (∫ x, inner ℝ (f x) (g x) ∂μ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  have he : (fun x => inner ℝ ((hf.toLp f) x) ((hg.toLp g) x)) =ᵐ[μ]
      (fun x => inner ℝ (f x) (g x)) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr he, ?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae he.symm

private theorem pairing_limit {μ : Measure X} {f : X → Ad} (hf : MemLp f 2 μ)
    (g : ℕ → X → Ad) (hg : ∀ n, MemLp (g n) 2 μ) (g₀ : X → Ad) (h₀ : MemLp g₀ 2 μ)
    (ht : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (f x) (g n x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (f x) (g₀ x) ∂μ)) := by
  have hL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ h₀).mpr ht
  have hp : Continuous (fun v : Lp Ad 2 μ => inner ℝ (hf.toLp f) v) :=
    continuous_const.inner continuous_id
  rw [(pairing hf h₀).2]
  exact ((hp.tendsto (h₀.toLp g₀)).comp hL).congr fun n => (pairing hf (hg n)).2.symm

private theorem density_pair {W : Set X} {r : X → ℝ}
    (hr : AEMeasurable (fun x => ENNReal.ofReal (r x)) (Flat W))
    (hPos : ∀ᵐ x ∂Flat W, 0 ≤ r x) (f g : X → Ad)
    (hInt : Integrable (fun x => inner ℝ (f x) (r x • g x)) (Flat W)) :
    Integrable (fun x => inner ℝ (f x) (g x)) (Density W r) ∧
    (∫ x, inner ℝ (f x) (g x) ∂Density W r) =
      ∫ x, inner ℝ (f x) (r x • g x) ∂Flat W := by
  have hFinite : ∀ᵐ x ∂Flat W, ENNReal.ofReal (r x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hPair : (fun x => (ENNReal.ofReal (r x)).toReal • inner ℝ (f x) (g x)) =ᵐ[Flat W]
      (fun x => inner ℝ (f x) (r x • g x)) := by
    filter_upwards [hPos] with x hx
    rw [ENNReal.toReal_ofReal hx, real_inner_smul_right]
    rfl
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' hr hFinite).2 (hInt.congr hPair.symm),
    (integral_withDensity_eq_integral_toReal_smul₀ hr hFinite _).trans (integral_congr_ae hPair)⟩

private theorem diff_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : X → F} (hv : ContDiff ℝ ∞ v) (i : Fin 4) : ContDiff ℝ ∞ (D v i) :=
  (hv.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiff_const

private theorem diff_on_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X} (hU : IsOpen U) {v : X → F} (hv : ContDiffOn ℝ ∞ v U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (D v i) U :=
  (hv.fderiv_of_isOpen hU (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffOn_const

private theorem diff_test {W : Set X} {v : X → Ad} (hv : Test W v) (i : Fin 4) :
    Test W (D v i) :=
  ⟨diff_smooth hv.1 i, hv.2.1.fderiv_apply (𝕜 := ℝ) (dir i),
    (tsupport_fderiv_apply_subset ℝ (dir i)).trans hv.2.2⟩

private theorem scale_test {U W : Set X} (hU : IsOpen U) (hWU : W ⊆ U)
    {a : X → ℝ} (ha : ContDiffOn ℝ ∞ a U) {v : X → Ad} (hv : Test W v) :
    Test W (fun x => a x • v x) := by
  have hSupp : Function.support (fun x => a x • v x) ⊆ Function.support v :=
    fun _ hx hz => hx (smul_eq_zero_of_right _ hz)
  refine ⟨?_, hv.2.1.mono hSupp, (closure_mono hSupp).trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((ha.smul hv.1.contDiffOn) x hx).contDiffAt (hU.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : Ad))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds
      (fun hvx => hx (hWU (hv.2.2 hvx)))] with y hy
    exact smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

private abbrev Op (gram : X → Mat4) (lower : Fin 4 → X → EndAd) (zero : X → EndAd)
    (v : X → Ad) (x : X) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) • D (D v j) i x) +
    (∑ i : Fin 4, lower i x (D v i x)) + zero x (v x)

private theorem matrix_inv_smooth {U : Set X} {gram : X → Mat4}
    (hg : ContDiffOn ℝ ∞ gram U) (hp : ∀ x ∈ U, (gram x).PosDef) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => @Inv.inv Mat4 Matrix.inv (gram x) i j) U := by
  have detSmooth (g : X → Mat4) (hs : ContDiffOn ℝ ∞ g U) :
      ContDiffOn ℝ ∞ (fun x => (g x).det) U := by
    simp_rw [Matrix.det_apply']
    apply ContDiffOn.sum
    intro σ _
    apply ContDiffOn.mul contDiffOn_const
    apply contDiffOn_prod
    intro k _
    exact (contDiffOn_pi.mp (contDiffOn_pi.mp hs (σ k))) k
  have ha : ContDiffOn ℝ ∞ (fun x => (gram x).adjugate i j) U := by
    simp_rw [Matrix.adjugate_apply]
    apply detSmooth
    apply contDiffOn_pi.mpr
    intro k
    apply contDiffOn_pi.mpr
    intro l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_ne hk] using (contDiffOn_pi.mp (contDiffOn_pi.mp hg k) l)
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((detSmooth gram hg).inv (fun x hx => (hp x hx).det_pos.ne')).mul ha

private theorem op_continuous {U : Set X} {gram : X → Mat4}
    {lower : Fin 4 → X → EndAd} {zero : X → EndAd}
    (hg : ContDiffOn ℝ ∞ gram U) (hp : ∀ x ∈ U, (gram x).PosDef)
    (hl : ∀ i, ContDiffOn ℝ ∞ (lower i) U) (hz : ContDiffOn ℝ ∞ zero U)
    {v : X → Ad} (hv : ContDiff ℝ ∞ v) :
    ContinuousOn (Op gram lower zero v) U := by
  unfold Op
  apply ContinuousOn.add (ContinuousOn.add ?_ ?_) (hz.continuousOn.clm_apply hv.continuous.continuousOn)
  · exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (matrix_inv_smooth hg hp i j).continuousOn.smul
        (diff_smooth (diff_smooth hv j) i).continuous.continuousOn).neg
  · exact continuousOn_finsetSum _ fun i _ =>
      (hl i).continuousOn.clm_apply (diff_smooth hv i).continuous.continuousOn

run_cmd markBoundary "DENSITY_AND_LOCAL_TESTS"

private abbrev Energy (τ : X → ℝ) (a : Fin 4 → Fin 4 → X → ℝ)
    (lower : Fin 4 → X → EndAd) (zero : X → EndAd)
    (u : X → Ad) (du : Fin 4 → X → Ad) (v : X → Ad) (x : X) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 4,
    (a i j x * inner ℝ (du i x) (D v j x) + D (a i j) i x * inner ℝ (u x) (D v j x))) +
  τ x * inner ℝ (u x) ((∑ i : Fin 4, lower i x (D v i x)) + zero x (v x))

private abbrev WeakJets (W : Set X) (u : X → Ad) (du : Fin 4 → X → Ad) :=
  ∀ i v, Test W v →
    (∫ x, inner ℝ (du i x) (v x) ∂Flat W) = -(∫ x, inner ℝ (u x) (D v i x) ∂Flat W)

private theorem principal_ibp {U W : Set X} (hU : IsOpen U) (hW : IsOpen W)
    (hC : IsCompact (closure W)) (hCU : closure W ⊆ U)
    {a : X → ℝ} (ha : ContDiffOn ℝ ∞ a U) {u : X → Ad}
    {du : Fin 4 → X → Ad} (hu : MemLp u 2 (Flat W)) (hdu : ∀ i, MemLp (du i) 2 (Flat W))
    (hJet : WeakJets W u du) {v : X → Ad} (hv : Test W v) (i j : Fin 4) :
    let p := fun x => -inner ℝ (u x) (a x • D (D v j) i x)
    let q := fun x => a x * inner ℝ (du i x) (D v j x) + D a i x * inner ℝ (u x) (D v j x)
    Integrable p (Flat W) ∧ Integrable q (Flat W) ∧
      (∫ x, p x ∂Flat W) = ∫ x, q x ∂Flat W := by
  intro p q
  let z : X → Ad := fun x => a x • D v j x
  have hZ := scale_test hU (subset_closure.trans hCU) ha (diff_test hv j)
  have hPair : Integrable (fun x => inner ℝ (du i x) (z x)) (Flat W) :=
    (pairing (hdu i) (mem_continuous hW hC hCU hZ.1.continuous.continuousOn)).1
  have hD : Integrable (fun x => inner ℝ (u x) (D z i x)) (Flat W) :=
    (pairing hu (mem_continuous hW hC hCU (diff_smooth hZ.1 i).continuous.continuousOn)).1
  have hCross : Integrable (fun x => inner ℝ (u x) (D a i x • D v j x)) (Flat W) :=
    (pairing hu (mem_continuous hW hC hCU
      ((diff_on_smooth hU ha i).continuousOn.smul
        (diff_smooth hv.1 j).continuous.continuousOn))).1
  have hPrincipal := (pairing hu (mem_continuous hW hC hCU
    (ha.continuousOn.smul (diff_smooth (diff_smooth hv.1 j) i).continuous.continuousOn))).1.neg
  have hDer : p =ᵐ[Flat W] fun x => -inner ℝ (u x) (D z i x) + inner ℝ (u x) (D a i x • D v j x) := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    have hxu := hCU (subset_closure hx)
    have had := ((ha x hxu).contDiffAt (hU.mem_nhds hxu)).differentiableAt (by simp)
    have hvd := (diff_smooth hv.1 j).differentiable (by simp) x
    change -inner ℝ (u x) (a x • D (D v j) i x) =
      -inner ℝ (u x) (fderiv ℝ (fun y => a y • D v j y) x (dir i)) +
        inner ℝ (u x) (D a i x • D v j x)
    rw [fderiv_fun_smul had hvd, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, inner_add_right]
    ring
  have hq : (fun x => inner ℝ (du i x) (z x) + inner ℝ (u x) (D a i x • D v j x)) = q := by
    funext x
    simp only [z, q, real_inner_smul_right]
  refine ⟨hPrincipal, hq ▸ hPair.add hCross, ?_⟩
  calc
    (∫ x, p x ∂Flat W) =
        ∫ x, -inner ℝ (u x) (D z i x) + inner ℝ (u x) (D a i x • D v j x) ∂Flat W :=
          integral_congr_ae hDer
    _ = -(∫ x, inner ℝ (u x) (D z i x) ∂Flat W) +
        ∫ x, inner ℝ (u x) (D a i x • D v j x) ∂Flat W := by
      calc
        _ = (∫ x, (- (fun y => inner ℝ (u y) (D z i y))) x ∂Flat W) +
            ∫ x, inner ℝ (u x) (D a i x • D v j x) ∂Flat W := integral_add hD.neg hCross
        _ = _ := by
          simpa only [Pi.neg_apply] using congrArg
            (fun t : ℝ => t + ∫ x, inner ℝ (u x) (D a i x • D v j x) ∂Flat W)
            (integral_neg (fun y => inner ℝ (u y) (D z i y)))
    _ = (∫ x, inner ℝ (du i x) (z x) ∂Flat W) +
        ∫ x, inner ℝ (u x) (D a i x • D v j x) ∂Flat W := by rw [hJet i z hZ]
    _ = ∫ x, q x ∂Flat W :=
      (integral_add hPair hCross).symm.trans
        (congrArg (fun g : X → ℝ => ∫ x, g x ∂Flat W) hq)

private theorem energy_identity {U W : Set X} (hU : IsOpen U) (hW : IsOpen W)
    (hC : IsCompact (closure W)) (hCU : closure W ⊆ U)
    {τ : X → ℝ} (hτ : ContDiffOn ℝ ∞ τ U) (hτpos : ∀ x ∈ U, 0 < τ x)
    {gram : X → Mat4} {lower : Fin 4 → X → EndAd} {zero : X → EndAd}
    (hg : ContDiffOn ℝ ∞ gram U) (hp : ∀ x ∈ U, (gram x).PosDef)
    (hl : ∀ i, ContDiffOn ℝ ∞ (lower i) U) (hz : ContDiffOn ℝ ∞ zero U)
    {u : X → Ad} {du : Fin 4 → X → Ad} (hu : MemLp u 2 (Flat W))
    (hdu : ∀ i, MemLp (du i) 2 (Flat W)) (hJet : WeakJets W u du)
    {v : X → Ad} (hv : Test W v) :
    let a := fun i j x => τ x * (@Inv.inv Mat4 Matrix.inv (gram x) i j)
    Integrable (Energy τ a lower zero u du v) (Flat W) ∧
    Integrable (fun x => inner ℝ (u x) (Op gram lower zero v x)) (Density W τ) ∧
    (∫ x, inner ℝ (u x) (Op gram lower zero v x) ∂Density W τ) =
      ∫ x, Energy τ a lower zero u du v x ∂Flat W := by
  intro a
  let p := fun i j x => -inner ℝ (u x) (a i j x • D (D v j) i x)
  let q := fun i j x =>
    a i j x * inner ℝ (du i x) (D v j x) + D (a i j) i x * inner ℝ (u x) (D v j x)
  let low := fun x => τ x * inner ℝ (u x) ((∑ i : Fin 4, lower i x (D v i x)) + zero x (v x))
  have hs (i j : Fin 4) : ContDiffOn ℝ ∞ (a i j) U :=
    hτ.mul (matrix_inv_smooth hg hp i j)
  have hParts (i j : Fin 4) : Integrable (p i j) (Flat W) ∧ Integrable (q i j) (Flat W) ∧
      (∫ x, p i j x ∂Flat W) = ∫ x, q i j x ∂Flat W :=
    principal_ibp hU hW hC hCU (hs i j) hu hdu hJet hv i j
  have hLowC : ContinuousOn (fun x => τ x •
      ((∑ i : Fin 4, lower i x (D v i x)) + zero x (v x))) U :=
    hτ.continuousOn.smul ((continuousOn_finsetSum _ fun i _ =>
      (hl i).continuousOn.clm_apply (diff_smooth hv.1 i).continuous.continuousOn).add
        (hz.continuousOn.clm_apply hv.1.continuous.continuousOn))
  have hLow : Integrable low (Flat W) := by
    simpa only [low, real_inner_smul_right] using
      (pairing hu (mem_continuous hW hC hCU hLowC)).1
  have hP (i : Fin 4) : Integrable (fun x => ∑ j : Fin 4, p i j x) (Flat W) :=
    integrable_finsetSum _ fun j _ => (hParts i j).1
  have hQ (i : Fin 4) : Integrable (fun x => ∑ j : Fin 4, q i j x) (Flat W) :=
    integrable_finsetSum _ fun j _ => (hParts i j).2.1
  have hSumP : Integrable (fun x => ∑ i : Fin 4, ∑ j : Fin 4, p i j x) (Flat W) :=
    integrable_finsetSum _ fun i _ => hP i
  have hSumQ : Integrable (fun x => ∑ i : Fin 4, ∑ j : Fin 4, q i j x) (Flat W) :=
    integrable_finsetSum _ fun i _ => hQ i
  have hRead : (fun x => inner ℝ (u x) (τ x • Op gram lower zero v x)) =
      fun x => (∑ i : Fin 4, ∑ j : Fin 4, p i j x) + low x := by
    funext x
    simp only [Op, p, low, a, real_inner_smul_right, inner_add_right, inner_neg_right, inner_sum]
    simp only [mul_add, mul_neg, Finset.mul_sum, mul_assoc, Finset.sum_neg_distrib]
    ring
  have hτm : AEMeasurable (fun x => ENNReal.ofReal (τ x)) (Flat W) :=
    ((hτ.continuousOn.mono (subset_closure.trans hCU)).aemeasurable hW.measurableSet).ennreal_ofReal
  have hτn : ∀ᵐ x ∂Flat W, 0 ≤ τ x :=
    (ae_restrict_mem hW.measurableSet).mono fun x hx => (hτpos x (hCU (subset_closure hx))).le
  have hWeighted := density_pair hτm hτn u (Op gram lower zero v) (hRead ▸ hSumP.add hLow)
  refine ⟨hSumQ.add hLow, hWeighted.1, hWeighted.2.trans ?_⟩
  rw [hRead, integral_add hSumP hLow, integral_add hSumQ hLow,
    integral_finsetSum _ (fun i _ => hP i), integral_finsetSum _ (fun i _ => hQ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (hParts i j).1),
    integral_finsetSum _ (fun j _ => (hParts i j).2.1)]
  exact Finset.sum_congr rfl fun j _ => (hParts i j).2.2

run_cmd markBoundary "EXACT_WEIGHTED_FIRST_ORDER_INTEGRATION_BY_PARTS"

private theorem energy_limit {U W : Set X} (hU : IsOpen U) (hW : IsOpen W)
    (hC : IsCompact (closure W)) (hCU : closure W ⊆ U)
    {τ : X → ℝ} (hτ : ContinuousOn τ U) {a : Fin 4 → Fin 4 → X → ℝ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) U)
    {lower : Fin 4 → X → EndAd} {zero : X → EndAd}
    (hl : ∀ i, ContinuousOn (lower i) U) (hz : ContinuousOn zero U)
    {u : X → Ad} {du : Fin 4 → X → Ad} (hu : MemLp u 2 (Flat W))
    (hdu : ∀ i, MemLp (du i) 2 (Flat W))
    (vn : ℕ → X → Ad) (v : X → Ad) (hn : ∀ n, ContDiff ℝ ∞ (vn n)) (hv : ContDiff ℝ ∞ v)
    (hVal : Tendsto (fun n => eLpNorm (vn n - v) 2 (Flat W)) atTop (𝓝 0))
    (hDer : ∀ i, Tendsto (fun n => eLpNorm (D (vn n) i - D v i) 2 (Flat W)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, Energy τ a lower zero u du (vn n) x ∂Flat W) atTop
      (𝓝 (∫ x, Energy τ a lower zero u du v x ∂Flat W)) := by
  let A := fun i j x => a i j x • du i x
  let B := fun i j x => D (a i j) i x • u x
  let L := fun i x => τ x • (lower i x).adjoint (u x)
  let Z := fun x => τ x • (zero x).adjoint (u x)
  have adjCont {c : X → EndAd} (hc : ContinuousOn c U) :
      ContinuousOn (fun x => (c x).adjoint) U :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Ad) (F := Ad)).continuous.comp_continuousOn hc
  have hA (i j : Fin 4) : MemLp (A i j) 2 (Flat W) :=
    scale_mem hW hC hCU (ha i j).continuousOn (hdu i)
  have hB (i j : Fin 4) : MemLp (B i j) 2 (Flat W) :=
    scale_mem hW hC hCU (diff_on_smooth hU (ha i j) i).continuousOn hu
  have hL (i : Fin 4) : MemLp (L i) 2 (Flat W) :=
    scale_mem hW hC hCU hτ (action_mem hW hC hCU (adjCont (hl i)) hu)
  have hZ : MemLp Z 2 (Flat W) :=
    scale_mem hW hC hCU hτ (action_mem hW hC hCU (adjCont hz) hu)
  let Comb := fun (q : X → Ad) =>
    (∑ i : Fin 4, ∑ j : Fin 4, (
      (∫ x, inner ℝ (A i j x) (D q j x) ∂Flat W) +
      (∫ x, inner ℝ (B i j x) (D q j x) ∂Flat W))) +
    ((∑ i : Fin 4, ∫ x, inner ℝ (L i x) (D q i x) ∂Flat W) +
      ∫ x, inner ℝ (Z x) (q x) ∂Flat W)
  have hRead (q : X → Ad) (hq : ContDiff ℝ ∞ q) :
      (∫ x, Energy τ a lower zero u du q x ∂Flat W) = Comb q := by
    have hD (i : Fin 4) := mem_continuous hW hC hCU (diff_smooth hq i).continuous.continuousOn
    have hV := mem_continuous hW hC hCU hq.continuous.continuousOn
    have hI₁ (i j : Fin 4) := (pairing (hA i j) (hD j)).1
    have hI₂ (i j : Fin 4) := (pairing (hB i j) (hD j)).1
    have hI₃ (i : Fin 4) := (pairing (hL i) (hD i)).1
    have hI₄ := (pairing hZ hV).1
    have hSum₁ (i : Fin 4) : Integrable (fun x =>
        ∑ j : Fin 4, (inner ℝ (A i j x) (D q j x) + inner ℝ (B i j x) (D q j x))) (Flat W) :=
      integrable_finsetSum _ fun j _ => (hI₁ i j).add (hI₂ i j)
    have hSum₂ := integrable_finsetSum Finset.univ (fun i _ => hSum₁ i)
    have hSum₃ := integrable_finsetSum Finset.univ (fun i _ => hI₃ i)
    have he : Energy τ a lower zero u du q = fun x =>
        (∑ i : Fin 4, ∑ j : Fin 4, (inner ℝ (A i j x) (D q j x) + inner ℝ (B i j x) (D q j x))) +
        ((∑ i : Fin 4, inner ℝ (L i x) (D q i x)) + inner ℝ (Z x) (q x)) := by
      funext x
      simp only [Energy, A, B, L, Z, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
        inner_add_right, inner_sum, mul_add, Finset.mul_sum]
    have hPrincipal :
        (∫ x, ∑ i : Fin 4, ∑ j : Fin 4,
          (inner ℝ (A i j x) (D q j x) + inner ℝ (B i j x) (D q j x)) ∂Flat W) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          ((∫ x, inner ℝ (A i j x) (D q j x) ∂Flat W) +
           (∫ x, inner ℝ (B i j x) (D q j x) ∂Flat W)) := by
      rw [integral_finsetSum _ (fun i _ => hSum₁ i)]
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum Finset.univ (fun j _ => (hI₁ i j).add (hI₂ i j))).trans
        (Finset.sum_congr rfl fun j _ => integral_add (hI₁ i j) (hI₂ i j))
    have hLower :
        (∫ x, (∑ i : Fin 4, inner ℝ (L i x) (D q i x)) + inner ℝ (Z x) (q x) ∂Flat W) =
          (∑ i : Fin 4, ∫ x, inner ℝ (L i x) (D q i x) ∂Flat W) +
          ∫ x, inner ℝ (Z x) (q x) ∂Flat W :=
      (integral_add hSum₃ hI₄).trans (congrArg (fun t : ℝ =>
        t + ∫ x, inner ℝ (Z x) (q x) ∂Flat W) (integral_finsetSum _ fun i _ => hI₃ i))
    rw [he]
    exact (integral_add hSum₂ (hSum₃.add hI₄)).trans (congrArg₂ (· + ·) hPrincipal hLower)
  have hD i := mem_continuous hW hC hCU (diff_smooth hv i).continuous.continuousOn
  have hDn n i := mem_continuous hW hC hCU (diff_smooth (hn n) i).continuous.continuousOn
  have hV := mem_continuous hW hC hCU hv.continuous.continuousOn
  have hVn n := mem_continuous hW hC hCU (hn n).continuous.continuousOn
  have hFirst (i j : Fin 4) :=
    (pairing_limit (hA i j) (fun n => D (vn n) j) (fun n => hDn n j) (D v j) (hD j) (hDer j)).add
      (pairing_limit (hB i j) (fun n => D (vn n) j) (fun n => hDn n j) (D v j) (hD j) (hDer j))
  have hSecond (i : Fin 4) :=
    pairing_limit (hL i) (fun n => D (vn n) i) (fun n => hDn n i) (D v i) (hD i) (hDer i)
  have hLast := pairing_limit hZ vn hVn v hV hVal
  have hComb : Tendsto (fun n => Comb (vn n)) atTop (𝓝 (Comb v)) :=
    (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hFirst i j).add
      ((tendsto_finsetSum _ fun i _ => hSecond i).add hLast)
  rw [hRead v hv]
  exact hComb.congr fun n => (hRead (vn n) (hn n)).symm

private theorem density_pair_continuous {U W : Set X} (hW : IsOpen W)
    (hC : IsCompact (closure W)) (hCU : closure W ⊆ U)
    {r : X → ℝ} (hr : ContinuousOn r U) (hrPos : ∀ x ∈ U, 0 < r x)
    {f g : X → Ad} (hf : MemLp f 2 (Flat W)) (hg : ContinuousOn g U) :
    Integrable (fun x => inner ℝ (f x) (g x)) (Density W r) ∧
    (∫ x, inner ℝ (f x) (g x) ∂Density W r) =
      ∫ x, inner ℝ (f x) (r x • g x) ∂Flat W := by
  have hWS : W ⊆ U := subset_closure.trans hCU
  exact density_pair ((hr.mono hWS).aemeasurable hW.measurableSet).ennreal_ofReal
    ((ae_restrict_mem hW.measurableSet).mono fun x hx => (hrPos x (hWS hx)).le) f g
    (pairing hf (mem_continuous hW hC hCU (hr.smul hg))).1

private abbrev Axis : Set X := {x | ASDGeometry.normalProjection x = 0}
private abbrev Cut (n : ℕ) (v : X → Ad) (x : X) : Ad :=
  KnotHolonomy.Dots.Development.SingularAnalysis.DiagonalCutoff.planeCutoff
    ((n : ℝ) + 1) (ASDGeometry.normalProjection x) • v x

private theorem axis_jets_and_cuts (W : Set X) (hW : IsOpen W) :
    (∀ (v : X → Ad), Test W v →
      (∀ n, Test (W \ Axis) (Cut n v)) ∧
      Tendsto (fun n => eLpNorm (Cut n v - v) 2 (Flat W)) atTop (𝓝 0) ∧
      ∀ i : Fin 4, Tendsto (fun n => eLpNorm (D (Cut n v) i - D v i) 2 (Flat W)) atTop (𝓝 0)) ∧
    ∀ (u : X → Ad) (du : Fin 4 → X → Ad), MemLp u 2 (Flat W) →
      (∀ i, MemLp (du i) 2 (Flat W)) →
      (∀ i v, Test (W \ Axis) v →
        (∫ x, inner ℝ (du i x) (v x) ∂Flat W) = -(∫ x, inner ℝ (u x) (D v i x) ∂Flat W)) →
      WeakJets W u du := by
  have hp :=
    OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis.the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets
  have h := hp.2 Ad W hW
  refine ⟨h.1, ?_⟩
  intro u du hu hdu hOff i v hv
  exact (h.2 u du hu hdu hOff i v hv).2.2

private theorem extend_shifted {U W : Set X} (hU : IsOpen U) (hW : IsOpen W)
    (hC : IsCompact (closure W)) (hCU : closure W ⊆ U)
    {τ : X → ℝ} (hτ : ContDiffOn ℝ ∞ τ U) (hτpos : ∀ x ∈ U, 0 < τ x)
    {gram : X → Mat4} {lower : Fin 4 → X → EndAd} {zero : X → EndAd}
    (hg : ContDiffOn ℝ ∞ gram U) (hp : ∀ x ∈ U, (gram x).PosDef)
    (hl : ∀ i, ContDiffOn ℝ ∞ (lower i) U) (hz : ContDiffOn ℝ ∞ zero U)
    {u f : X → Ad} {du : Fin 4 → X → Ad}
    (hu : MemLp u 2 (Flat W)) (hf : MemLp f 2 (Flat W))
    (hdu : ∀ i, MemLp (du i) 2 (Flat W)) (hJet : WeakJets W u du)
    (hOff : ∀ v, Test (W \ Axis) v →
      (∫ x, inner ℝ (u x) (Op gram lower zero v x) ∂Density W τ) =
        ∫ x, inner ℝ (f x) (v x) ∂Density W τ)
    {v : X → Ad} (hv : Test W v) :
    (∫ x, inner ℝ (u x) (Op gram lower zero v x) ∂Density W τ) =
      ∫ x, inner ℝ (f x) (v x) ∂Density W τ := by
  let a := fun i j x => τ x * (@Inv.inv Mat4 Matrix.inv (gram x) i j)
  let E := Energy τ a lower zero u du
  have hEn {ψ : X → Ad} (hs : Test W ψ) :
      (∫ x, inner ℝ (u x) (Op gram lower zero ψ x) ∂Density W τ) =
        ∫ x, E ψ x ∂Flat W :=
    (energy_identity hU hW hC hCU hτ hτpos hg hp hl hz hu hdu hJet hs).2.2
  let F := fun x => τ x • f x
  have hF : MemLp F 2 (Flat W) := scale_mem hW hC hCU hτ.continuousOn hf
  have hRead {ψ : X → Ad} (hs : ContDiff ℝ ∞ ψ) :
      (∫ x, inner ℝ (f x) (ψ x) ∂Density W τ) = ∫ x, inner ℝ (F x) (ψ x) ∂Flat W := by
    rw [(density_pair_continuous hW hC hCU hτ.continuousOn hτpos hf hs.continuous.continuousOn).2]
    simp only [F, real_inner_smul_left, real_inner_smul_right]
  obtain ⟨hCut, hVal, hDer⟩ := (axis_jets_and_cuts W hW).1 v hv
  have hSmooth n := (hCut n).1
  have hALimit : Tendsto (fun n => ∫ x, E (Cut n v) x ∂Flat W) atTop
      (𝓝 (∫ x, E v x ∂Flat W)) :=
    energy_limit hU hW hC hCU hτ.continuousOn (fun i j => hτ.mul (matrix_inv_smooth hg hp i j))
      (fun i => (hl i).continuousOn) hz.continuousOn hu hdu (fun n => Cut n v) v hSmooth hv.1 hVal hDer
  have hFLimit := pairing_limit hF (fun n => Cut n v)
    (fun n => mem_continuous hW hC hCU (hSmooth n).continuous.continuousOn) v
    (mem_continuous hW hC hCU hv.1.continuous.continuousOn) hVal
  have hEq (n : ℕ) :
      (∫ x, E (Cut n v) x ∂Flat W) = ∫ x, inner ℝ (F x) (Cut n v x) ∂Flat W := by
    have hTest : Test W (Cut n v) :=
      ⟨(hCut n).1, (hCut n).2.1, (hCut n).2.2.trans sdiff_subset⟩
    exact (hEn hTest).symm.trans ((hOff _ (hCut n)).trans (hRead (hSmooth n)))
  exact (hEn hv).trans ((tendsto_nhds_unique hALimit (hFLimit.congr fun n => (hEq n).symm)).trans
    (hRead hv.1).symm)

run_cmd markBoundary "LOG_CUTOFF_LIMIT_FOR_THE_SAME_MEASURED_TESTS"

private abbrev Q (w : X → ℝ) (gram : X → Mat4) (lower : Fin 4 → X → EndAd)
    (zero : X → EndAd) (v : X → Ad) (x : X) : Ad :=
  (w x)^2 • Op gram lower zero (fun y => ((w y)⁻¹)^2 • v y) x

private theorem full_reference_equation {U W : Set X} (hU : IsOpen U) (hW : IsOpen W)
    (hC : IsCompact (closure W)) (hCU : closure W ⊆ U)
    {r w : X → ℝ} (hr : ContDiffOn ℝ ∞ r U) (hrPos : ∀ x ∈ U, 0 < r x)
    (hw : ContDiffOn ℝ ∞ w U) (hwPos : ∀ x ∈ U, 0 < w x)
    {gram : X → Mat4} {lower : Fin 4 → X → EndAd} {zero : X → EndAd}
    (hg : ContDiffOn ℝ ∞ gram U) (hp : ∀ x ∈ U, (gram x).PosDef)
    (hl : ∀ i, ContDiffOn ℝ ∞ (lower i) U) (hz : ContDiffOn ℝ ∞ zero U)
    {u f : X → Ad} {du : Fin 4 → X → Ad}
    (hu : MemLp u 2 (Flat W)) (hf : MemLp f 2 (Flat W))
    (hdu : ∀ i, MemLp (du i) 2 (Flat W)) (hJet : WeakJets W u du)
    (hOff : ∀ v, Test (W \ Axis) v →
      (∫ x, inner ℝ (u x) (Q w gram lower zero v x) ∂Density W r) =
        ∫ x, inner ℝ (f x) (v x) ∂Density W r) :
    ∀ v, Test W v →
      Integrable (fun x => inner ℝ (u x) (Q w gram lower zero v x)) (Density W r) ∧
      Integrable (fun x => inner ℝ (f x) (v x)) (Density W r) ∧
      (∫ x, inner ℝ (u x) (Q w gram lower zero v x) ∂Density W r) =
        ∫ x, inner ℝ (f x) (v x) ∂Density W r := by
  let τ := fun x => r x * (w x)^2
  let unweight := fun (v : X → Ad) x => ((w x)⁻¹)^2 • v x
  have hWS : W ⊆ U := subset_closure.trans hCU
  have hτ : ContDiffOn ℝ ∞ τ U := hr.mul (hw.pow 2)
  have hτPos : ∀ x ∈ U, 0 < τ x := fun x hx => mul_pos (hrPos x hx) (pow_pos (hwPos x hx) _)
  have hInv : ContDiffOn ℝ ∞ (fun x => ((w x)⁻¹)^2) U :=
    (hw.inv (fun x hx => (hwPos x hx).ne')).pow 2
  have hUnweight {v : X → Ad} (hv : Test W v) : Test W (unweight v) :=
    scale_test hU hWS hInv hv
  have hMove (v : X → Ad) (hv : Test W v) :
      Integrable (fun x => inner ℝ (u x) (Q w gram lower zero v x)) (Density W r) ∧
      Integrable (fun x => inner ℝ (f x) (v x)) (Density W r) ∧
      ((∫ x, inner ℝ (u x) (Q w gram lower zero v x) ∂Density W r) =
        ∫ x, inner ℝ (u x) (Op gram lower zero (unweight v) x) ∂Density W τ) ∧
      ((∫ x, inner ℝ (f x) (v x) ∂Density W r) =
        ∫ x, inner ℝ (f x) (unweight v x) ∂Density W τ) := by
    have hOp := op_continuous hg hp hl hz (hUnweight hv).1
    have hQ : ContinuousOn (Q w gram lower zero v) U := (hw.pow 2).continuousOn.smul hOp
    have hp₁ := density_pair_continuous hW hC hCU hr.continuousOn hrPos hu hQ
    have hp₂ := density_pair_continuous hW hC hCU hτ.continuousOn hτPos hu hOp
    have hf₁ := density_pair_continuous hW hC hCU hr.continuousOn hrPos hf hv.1.continuous.continuousOn
    have hf₂ := density_pair_continuous hW hC hCU hτ.continuousOn hτPos hf
      (hUnweight hv).1.continuous.continuousOn
    refine ⟨hp₁.1, hf₁.1, hp₁.2.trans ?_, hf₁.2.trans ?_⟩
    · rw [hp₂.2]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by simp only [Q, unweight, τ, smul_smul]
    · rw [hf₂.2]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
      have hn := (hwPos x (hWS hx)).ne'
      have he : τ x • unweight v x = r x • v x := by
        simp only [τ, unweight, smul_smul]
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, mul_one]
      rw [he]
  have hShift (ψ : X → Ad) (hψ : Test (W \ Axis) ψ) :
      (∫ x, inner ℝ (u x) (Op gram lower zero ψ x) ∂Density W τ) =
        ∫ x, inner ℝ (f x) (ψ x) ∂Density W τ := by
    let ψw := fun x => (w x)^2 • ψ x
    have hψw : Test (W \ Axis) ψw := scale_test hU (sdiff_subset.trans hWS) (hw.pow 2) hψ
    have hTest : Test W ψw := ⟨hψw.1, hψw.2.1, hψw.2.2.trans sdiff_subset⟩
    have hBack : unweight ψw = ψ := by
      funext x
      by_cases hx : x ∈ U
      · simp only [unweight, ψw, smul_smul]
        rw [← mul_pow, inv_mul_cancel₀ (hwPos x hx).ne', one_pow, one_smul]
      · have hzv := image_eq_zero_of_notMem_tsupport (f := ψ)
          (fun hxv => hx (hWS (sdiff_subset (hψ.2.2 hxv))))
        simp only [unweight, ψw, hzv, smul_zero]
    have hSame := hMove ψw hTest
    rw [hBack] at hSame
    exact hSame.2.2.1.symm.trans ((hOff ψw hψw).trans hSame.2.2.2)
  intro v hv
  have hSame := hMove v hv
  have hExtended := extend_shifted hU hW hC hCU hτ hτPos hg hp hl hz hu hf hdu hJet hShift (hUnweight hv)
  exact ⟨hSame.1, hSame.2.1, hSame.2.2.1.trans (hExtended.trans hSame.2.2.2.symm)⟩

run_cmd markBoundary "FULL_AXIS_ADJOINT_AND_EXACT_CONJUGATION"

set_option linter.unusedVariables false in
private def originalJudgment : Prop :=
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  0 < ν →
  let J := S.adjoint;
  let V := Model 4;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let vol := (volume : Measure V);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
  let Diff := fun (v : V → ad) (i : Fin 4) (x : V) => fderiv ℝ v x (d i);
  let Test := fun (O : Set V) (v : V → ad) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Δref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    ∀ (W : Set V), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
    ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
      (∀ z : Off, w z.val = S.weight (pc z)) →
    ∀ (gram : V → Mat) (lower : Fin 4 → V → ad →L[ℝ] ad) (zero : V → ad →L[ℝ] ad),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let ginv := fun x : V => @Inv.inv Mat Matrix.inv (gram x);
      let Pcover := fun (v : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, (ginv x i j) •
          fderiv ℝ (fun y => Diff v j y) x (d i)) +
        (∑ i : Fin 4, lower i x (Diff v i x)) + zero x (v x);
      (∀ (a : Tensor) (v : V → ad), CovariantSobolev.SmoothTensor ad a → ContDiffOn ℝ ∞ v U →
        (∀ z : Off, v z.val = C.fiberIsometry z (a (pc z) 0)) →
        ∀ z : Off, Pcover v z.val =
          C.fiberIsometry z (((S.weight (pc z))⁻¹) • Δref (fun q => S.weight q • a q) (pc z) 0)) →
      let Qstar := fun (v : V → ad) (x : V) =>
        (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
      let flat := vol.restrict W;
      let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
      let τ := fun x : V => ρ x * (w x)^2;
      let physShift := flat.withDensity (fun x => ENNReal.ofReal (τ x));
      let aij := fun i j (x : V) => τ x * ginv x i j;
      let energy := fun (u : Lp ad 2 phys) (du : Fin 4 → Lp ad 2 flat) (v : V → ad) (x : V) =>
        (∑ i : Fin 4, ∑ j : Fin 4, (
          aij i j x * inner ℝ (du i x) (Diff v j x) +
          fderiv ℝ (aij i j) x (d i) * inner ℝ (u x) (Diff v j x))) +
        τ x * inner ℝ (u x) ((∑ i : Fin 4, lower i x (Diff v i x)) + zero x (v x));
      ContDiffOn ℝ ∞ τ U ∧ (∀ x ∈ U, 0 < τ x) ∧
      ∃ Cb > (0 : ℝ),
        ∀ (u f : Lp ad 2 phys) (du : Fin 4 → Lp ad 2 flat),
          (∀ (i : Fin 4) (v : V → ad), Test (W \ AX) v →
            (∫ x : V, inner ℝ (du i x) (v x) ∂flat) =
              -(∫ x : V, inner ℝ (u x) (Diff v i x) ∂flat)) →
          (∀ (v : V → ad), Test (W \ AX) v →
            (∫ x : V, inner ℝ (u x) (Qstar v x) ∂phys) =
              ∫ x : V, inner ℝ (f x) (v x) ∂phys) →
          MemLp (fun x : V => u x) 2 flat ∧ MemLp (fun x : V => f x) 2 flat ∧
          (∀ (i : Fin 4) (v : V → ad), Test W v →
            (∫ x : V, inner ℝ (du i x) (v x) ∂flat) =
              -(∫ x : V, inner ℝ (u x) (Diff v i x) ∂flat)) ∧
          (∀ v : V → ad, Test W v →
            Integrable (energy u du v) flat ∧
            Integrable (fun x : V => inner ℝ (u x) (Pcover v x)) physShift ∧
            (∫ x : V, inner ℝ (u x) (Pcover v x) ∂physShift) =
              ∫ x : V, energy u du v x ∂flat) ∧
          (∀ v : V → ad, Test W v →
            Integrable (fun x : V => inner ℝ (u x) (Qstar v x)) phys ∧
            Integrable (fun x : V => inner ℝ (f x) (v x)) phys ∧
            (∫ x : V, inner ℝ (u x) (Qstar v x) ∂phys) =
              ∫ x : V, inner ℝ (f x) (v x) ∂phys) ∧
          ∃ uShift fShift : Lp ad 2 physShift,
            (fun x : V => uShift x) =ᵐ[flat] (fun x : V => u x) ∧
            (fun x : V => fShift x) =ᵐ[flat] (fun x : V => f x) ∧
            ‖uShift‖ ≤ Cb * ‖u‖ ∧ ‖fShift‖ ≤ Cb * ‖f‖ ∧
            ∀ v : V → ad, Test W v →
              (∫ x : V, inner ℝ (uShift x) (Pcover v x) ∂physShift) =
                ∫ x : V, inner ℝ (fShift x) (v x) ∂physShift


run_cmd markBoundary "ORIGINAL_CONTRACT_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
theorem the_same_measured_reference_solution_and_source_supply_the_full_axis_weak_equation :
    originalJudgment.{u} := by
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
  intro E g Dref ad _hGeom hν J V Mat vol d AX Diff TestOriginal Tensor Δref s C U Off pc ρ
    W hW hC hCU w hw hwPos hwRead gram lower zero hg hp hl hz ginv Pcover _hPcover
    Qstar flat phys τ physShift aij energy
  have hU : IsOpen U := C.uniformizing_open
  obtain ⟨hr, hrPos, _, _⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  obtain ⟨c, hc, hFloor⟩ :=
    original_cone_volume_density_compact_lower_bound hν (S.metricData.surfaceMetrics s) (closure W) hC
  have hParent :=
    OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation.the_same_actual_full_axis_pair_changes_to_the_weight_squared_density
      S s hν W hW hC hCU w hw hwPos hwRead gram lower zero
  have hτ : ContDiffOn ℝ ∞ τ U := hParent.1
  have hτPos : ∀ x ∈ U, 0 < τ x := hParent.2.1
  have hUniform := hParent.2.2.2.2.2.2.2
  obtain ⟨Cb, hCb, hShift⟩ := hUniform
  refine ⟨hτ, hτPos, Cb, hCb, ?_⟩
  intro u f du hJetsOff hEqOff
  have hu : MemLp (fun x : X => u x) 2 (Flat W) :=
    samemeasure_memLp hW hc (fun x hx => hFloor x (subset_closure hx)) u
  have hf : MemLp (fun x : X => f x) 2 (Flat W) :=
    samemeasure_memLp hW hc (fun x hx => hFloor x (subset_closure hx)) f
  have hdu (i : Fin 4) : MemLp (fun x : X => du i x) 2 (Flat W) := Lp.memLp (du i)
  have hJets : WeakJets W (fun x => u x) (fun i x => du i x) :=
    (axis_jets_and_cuts W hW).2 (fun x => u x) (fun i x => du i x) hu hdu hJetsOff
  have hI (v : X → Ad) (hv : Test W v) :=
    energy_identity hU hW hC hCU hτ hτPos hg hp hl hz hu hdu hJets hv
  have hFull (v : X → Ad) (hv : Test W v) :=
    full_reference_equation hU hW hC hCU hr.contDiffOn (fun x _ => hrPos x)
      hw hwPos hg hp hl hz hu hf hdu hJets hEqOff v hv
  refine ⟨hu, hf, hJets, hI, hFull, ?_⟩
  obtain ⟨us, fs, hRet⟩ := hShift u f hFull
  refine ⟨us, fs, hRet.2.2.1, hRet.2.2.2.1, hRet.2.2.2.2.1, hRet.2.2.2.2.2.1, ?_⟩
  intro v hv
  exact (hRet.2.2.2.2.2.2 v hv).2.2

run_cmd markBoundary "B1463_SAME_FULL_AXIS_PAIR_AND_UNIFORM_NORM_BOUND"
run_cmd markBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDTransportedReferenceEquationCrossesItsActualDeletedAxis
