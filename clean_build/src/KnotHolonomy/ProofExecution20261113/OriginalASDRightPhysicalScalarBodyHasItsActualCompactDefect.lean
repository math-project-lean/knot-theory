import KnotHolonomy.ProofExecution20261113.OriginalASDNativeOperatorOfTheSamePeriodicReturnIsItsDeckAveragedValue
import KnotHolonomy.ProofExecution20261113.OriginalASDSameDeckProjectionPreservesTheActualPhysicalSquareCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetHasItsActualLocalInvariantCoverRead
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped InnerProductSpace _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDRightPhysicalScalarBodyHasItsActualCompactDefect

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1195:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c6e478529589_B1195_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V := Model 4
private abbrev Color := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev Tensor := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) Ad
private abbrev Deck := (V ≃ₗᵢ[ℝ] V) × (Ad ≃ₗᵢ[ℝ] Ad)
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev dir (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)

private def encode (ads : Color ≃ₗᵢ[ℝ] Ad) : Color →L[ℝ] Tensor :=
  (continuousMultilinearCurryFin0 ℝ V Ad).symm.toLinearIsometry.toContinuousLinearMap.comp
    ads.toLinearIsometry.toContinuousLinearMap

private theorem encode_apply (ads : Color ≃ₗᵢ[ℝ] Ad) (v : Color) :
    encode ads v = ContinuousMultilinearMap.uncurry0 ℝ V (ads v) := rfl

private theorem encode_decode (ads : Color ≃ₗᵢ[ℝ] Ad) (t : Tensor) :
    encode ads (ads.symm (t (0 : Fin 0 → V))) = t := by
  rw [encode_apply, LinearIsometryEquiv.apply_symm_apply]
  exact ContinuousMultilinearMap.uncurry0_curry0 t

private theorem affine_ae {A : Type} [MeasurableSpace A] {μ : Measure A} {ν : Measure V}
    {S : Set A} {p : A → V} {q : V → A} {mass : ℝ≥0∞}
    (hEmb : MeasurableEmbedding p) (hMass : mass ≠ 0)
    (hMP : MeasurePreserving p (μ.restrict S) (mass • ν)) (hInv : ∀ z, q (p z) = z)
    {pred : A → Prop} (hp : ∀ᵐ z ∂μ, pred z) :
    ∀ᵐ x ∂ν, pred (q x) := by
  have ht : ∀ᵐ z ∂μ.restrict S, pred (q (p z)) :=
    (ae_restrict_of_ae hp).mono fun z hz => by simpa only [hInv z] using hz
  have hc := (hEmb.ae_map_iff (p := fun x => pred (q x))).2 ht
  rw [hMP.map_eq, Measure.ae_ennreal_smul_measure_iff hMass] at hc
  exact hc

private def ZeroOutside {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} (A : Set E) (f : Lp F 2 μ) : Prop :=
  ∀ᵐ z ∂μ, z ∉ A → f z = 0

private theorem zeroOutside_add {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {A : Set E} {f g : Lp F 2 μ}
    (hf : ZeroOutside A f) (hg : ZeroOutside A g) : ZeroOutside A (f + g) := by
  filter_upwards [Lp.coeFn_add f g, hf, hg] with z hz hzf hzg hzA
  exact (show (f + g) z = f z + g z from hz).trans (by rw [hzf hzA, hzg hzA, add_zero])

private theorem zeroOutside_neg {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {A : Set E} {f : Lp F 2 μ}
    (hf : ZeroOutside A f) : ZeroOutside A (-f) := by
  filter_upwards [Lp.coeFn_neg f, hf] with z hz hfz hzA
  exact (show (-f) z = -f z from hz).trans (by rw [hfz hzA, neg_zero])

private theorem zeroOutside_sum {I E F : Type*} [Fintype I] [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {A : Set E} (f : I → Lp F 2 μ)
    (hf : ∀ i, ZeroOutside A (f i)) : ZeroOutside A (∑ i, f i) := by
  have hfirst : ∀ᵐ z ∂μ, ∀ i, z ∉ A → f i z = 0 := ae_all_iff.mpr hf
  filter_upwards [Lp.coeFn_finsetSum Finset.univ f, hfirst] with z hz hzf hzA
  exact (show (∑ i, f i) z = (∑ i, ⇑(f i)) z from hz).trans (by simp only [Finset.sum_apply, fun i => hzf i hzA, Finset.sum_const_zero])

private theorem zeroOutside_op {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F]
    {μ : Measure E} {A : Set E} {f g : Lp F 2 μ} (φ : E → F → F)
    (hφ : ∀ z, φ z 0 = 0) (hr : (fun z => g z) =ᵐ[μ] fun z => φ z (f z))
    (hf : ZeroOutside A f) : ZeroOutside A g := by
  filter_upwards [hr, hf] with z hz hzf hzA
  exact hz.trans ((congrArg (φ z) (hzf hzA)).trans (hφ z))

private theorem cutoff_zero_germ {χ : V → ℝ} {coord : V → V} (hCoord : Continuous coord)
    {x : V} (hx : coord x ∉ tsupport χ) :
    let κ := χ ∘ coord;
    κ x = 0 ∧ (∀ i, fderiv ℝ κ x (dir i) = 0) ∧
      ∀ i j, fderiv ℝ (fun y => fderiv ℝ κ y (dir j)) x (dir i) = 0 := by
  intro κ
  have hOpen : IsOpen ((tsupport χ)ᶜ) := (isClosed_tsupport χ).isOpen_compl
  have ha : κ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(hOpen.preimage hCoord).mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport (f := χ) hy
  have hb (j : Fin 4) : (fun y => fderiv ℝ κ y (dir j)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [ha.fderiv (𝕜 := ℝ)] with y hy
    rw [hy, fderiv_const_apply, zero_apply]
  refine ⟨ha.eq_of_nhds, ?_, ?_⟩
  · intro i
    exact (hb i).eq_of_nhds
  · intro i j
    rw [((hb j).fderiv_eq (𝕜 := ℝ)), fderiv_const_apply, zero_apply]

run_cmd recordBoundary "ACTUAL_HAAR_PULL_AE_AND_CUTOFF_ZERO_GERM"

private theorem average_ae_congr {μ : Measure V} (Γ : Subgroup Deck) [Fintype Γ]
    (hMP : ∀ h : Γ, MeasurePreserving (h.val.1.symm : V → V) μ μ)
    {a b : V → Tensor} (h : a =ᵐ[μ] b) :
    fullCoverTensorDeckAverage 0 Γ a =ᵐ[μ] fullCoverTensorDeckAverage 0 Γ b := by
  have hAll : ∀ᵐ x ∂μ, ∀ g : Γ, a (g.val.1.symm x) = b (g.val.1.symm x) :=
    ae_all_iff.mpr fun g => (hMP g).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [hAll] with x hx
  simp only [fullCoverTensorDeckAverage, fullCoverTensorDeckTransform, hx]

private theorem average_cutoff_square {Q : Set V} (Γ : Subgroup Deck) [Fintype Γ]
    (χ : V → ℝ) (hχ : ∀ h : Γ, ∀ x, χ (h.val.1.symm x) = χ x)
    (f : V → Tensor) (hf : ∀ g : Γ, fullCoverTensorDeckTransform 0 g.val f =ᵐ[volume.restrict Q] f) :
    fullCoverTensorDeckAverage 0 Γ (fun x => (χ x)^2 • f x) =ᵐ[volume.restrict Q]
      (fun x => (χ x)^2 • f x) := by
  have hAll : ∀ᵐ x ∂(volume : Measure V).restrict Q,
      ∀ h : Γ, fullCoverTensorDeckValue 0 h.val (f (h.val.1.symm x)) = f x :=
    ae_all_iff.mpr hf
  filter_upwards [hAll] with x hx
  have hCard : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Γ ≠ 0)
  simp only [fullCoverTensorDeckAverage, fullCoverTensorDeckTransform, map_smul, hχ, hx,
    Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hCard, one_smul]

private theorem square_cutoff_smooth {Q U : Set V} (hU : IsOpen U) (hQU : Q ⊆ U)
    {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχQ : tsupport χ ⊆ Q)
    {θ : V → Tensor} (hθ : ContDiffOn ℝ ∞ θ U) :
    let w := fun x => (χ x)^2 • θ x;
    ContDiff ℝ ∞ w ∧ tsupport w ⊆ tsupport χ ∧
      w = fun x => @ite Tensor (x ∈ U) (Classical.propDecidable _) ((χ x)^2 • θ x) 0 := by
  intro w
  have hS : tsupport w ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hxc
    apply hx
    change (χ x)^2 • θ x = 0
    rw [image_eq_zero_of_notMem_tsupport hxc, zero_pow (by decide : 2 ≠ 0)]
    exact zero_smul ℝ (θ x)
  refine ⟨?_, hS, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hχ.contDiffAt.pow 2).smul ((hθ x hx).contDiffAt (hU.mem_nhds hx))
    · have hx0 : x ∉ tsupport w := fun h => hx (hQU (hχQ (hS h)))
      have he : w =ᶠ[𝓝 x] fun _ => (0 : Tensor) := by
        filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hx0] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact contDiffAt_const.congr_of_eventuallyEq he
  · funext x
    by_cases hx : x ∈ U
    · simp only [w, hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      exact image_eq_zero_of_notMem_tsupport (fun h => hx (hQU (hχQ (hS h))))

private theorem smooth_ae_deck_fixed {Q : Set V} (hQ : MeasurableSet Q)
    (g : Deck) (hQpres : MapsTo (g.1 : V → V) Q Q) {w : V → Tensor}
    (hw : Continuous w) (hwQ : tsupport w ⊆ Q)
    (h : fullCoverTensorDeckTransform 0 g w =ᵐ[volume.restrict Q] w) :
    fullCoverTensorDeckTransform 0 g w = w := by
  have hFull : fullCoverTensorDeckTransform 0 g w =ᵐ[(volume : Measure V)] w := by
    have hOn := (ae_restrict_iff' hQ).mp h
    filter_upwards [hOn] with x hx
    by_cases hxQ : x ∈ Q
    · exact hx hxQ
    · have hyQ : g.1.symm x ∉ Q := by
        intro hy
        exact hxQ (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hQpres hy)
      have hx0 : w x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxQ (hwQ h))
      have hy0 : w (g.1.symm x) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyQ (hwQ h))
      simp only [fullCoverTensorDeckTransform, hx0, hy0, map_zero]
  have hc : Continuous (fullCoverTensorDeckTransform 0 g w) :=
    (fullCoverTensorDeckValue 0 g).continuous.comp (hw.comp g.1.symm.continuous)
  exact Measure.eq_of_ae_eq hFull hc hw

private theorem exact_average_fixed (Γ : Subgroup Deck) [Fintype Γ] (w : V → Tensor)
    (hw : ∀ h : Γ, fullCoverTensorDeckTransform 0 h.val w = w) :
    fullCoverTensorDeckAverage 0 Γ w = w := by
  funext x
  have hCard : (Fintype.card Γ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Γ ≠ 0)
  simp only [fullCoverTensorDeckAverage, hw, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hCard, one_smul]

run_cmd recordBoundary "ACTUAL_DECK_AVERAGE_AND_SMOOTH_SQUARE_SUPPORT"

section AffinePull
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev torusVolume : Measure Torus := volume
private abbrev physicalRead (z : Torus) : V := WithLp.toLp 2 ((2 * Real.pi) •
  (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
private abbrev affineCoord (x0 : V) (L : V ≃L[ℝ] V) (x : V) : V := x0 + L x
private abbrev affineChart (x0 : V) (L : V ≃L[ℝ] V) := affineCoord x0 L ∘ physicalRead
private abbrev affineInv (x0 : V) (L : V ≃L[ℝ] V) (x : V) : Torus := fun i =>
  ((((L.symm (x - x0)).ofLp i / (2 * Real.pi)) : ℝ) : UnitAddCircle)
private abbrev affineJac (L : V ≃L[ℝ] V) := |LinearMap.det L.toLinearEquiv.toLinearMap|

private theorem affine_pull_color
    (x0 : V) (L : V ≃L[ℝ] V) (hJac : 0 < affineJac L)
    (hvol : Measure.map (affineCoord x0 L) (volume : Measure V) =
      ENNReal.ofReal (affineJac L)⁻¹ • volume)
    (Q : Set V) (hQ : IsCompact Q)
    (hBox : Q ⊆ affineCoord x0 L '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi}) :
    let μQ := (volume : Measure V).restrict Q;
    let chart := affineChart x0 L;
    let τ := affineInv x0 L;
    ∃ Pull : Lp Color 2 torusVolume →L[ℝ] Lp Color 2 μQ,
      (∀ f : Lp Color 2 torusVolume,
        (fun x => Pull f x) =ᵐ[μQ] fun x => f (τ x)) ∧
      (∀ x ∈ Q, chart (τ x) = x) ∧
      ∀ pred : Torus → Prop, (∀ᵐ z ∂torusVolume, pred z) → ∀ᵐ x ∂μQ, pred (τ x) := by
  intro μQ chart τ
  obtain ⟨hEmb, hMap, hLeft, hRight, pullColor, _, hColor, _, _, _, _, _, _, _, _⟩ :=
    OriginalASDAffineHaarReturnPreservesTheActualRestrictedWeakPairing.actual_affine_return_and_read_preserve_the_same_restricted_weak_test_pairing
      Color x0 L hJac hvol Q hQ hBox
  let mass := ((2 * Real.pi)^4)⁻¹ * (affineJac L)⁻¹
  have hm : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  have hMap' : MeasurePreserving chart (torusVolume.restrict (chart ⁻¹' Q)) (ENNReal.ofReal mass • μQ) :=
    hMap
  refine ⟨pullColor, hColor, hRight, ?_⟩
  intro pred hp
  exact affine_ae hEmb (ENNReal.ofReal_pos.mpr hm).ne' hMap' hLeft hp


run_cmd recordBoundary "ACTUAL_AFFINE_COLOR_PULL_AND_FIXED_INVERSE"

private theorem pointwise_l2_postcompose {X Z E F : Type}
    [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {ν : Measure Z} {τ : Z → X}
    (pull : Lp E 2 μ →L[ℝ] Lp E 2 ν)
    (hPull : ∀ f : Lp E 2 μ, (fun z => pull f z) =ᵐ[ν] fun z => f (τ z))
    (out : E →L[ℝ] F) :
    ∃ P : Lp E 2 μ →L[ℝ] Lp F 2 ν,
      ∀ f : Lp E 2 μ, (fun z => P f z) =ᵐ[ν] fun z => out (f (τ z)) := by
  let mapOut : Lp E 2 ν →L[ℝ] Lp F 2 ν := out.compLpL 2 ν
  refine ⟨mapOut.comp pull, fun f => ?_⟩
  exact (out.coeFn_compLpL (pull f)).trans ((hPull f).mono fun z hz => congrArg out hz)

run_cmd recordBoundary "POINTWISE_L2_POSTCOMPOSITION_IN_EXACT_NORMED_TYPES"

section TensorPull
attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace

set_option linter.unusedTactic false in
private theorem actual_pull (ads : Color ≃ₗᵢ[ℝ] Ad)
    (x0 : V) (L : V ≃L[ℝ] V) (hJac : 0 < affineJac L)
    (hvol : Measure.map (affineCoord x0 L) (volume : Measure V) =
      ENNReal.ofReal (affineJac L)⁻¹ • volume)
    (Q : Set V) (hQ : IsCompact Q)
    (hBox : Q ⊆ affineCoord x0 L '' {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi}) :
    let μQ := (volume : Measure V).restrict Q;
    let chart := affineChart x0 L;
    let τ := affineInv x0 L;
    ∃ Pull : Lp Color 2 torusVolume →L[ℝ] Lp Tensor 2 μQ,
      (∀ f : Lp Color 2 torusVolume,
        (fun x => Pull f x) =ᵐ[μQ] fun x => encode ads (f (τ x))) ∧
      (∀ x ∈ Q, chart (τ x) = x) ∧
      ∀ pred : Torus → Prop, (∀ᵐ z ∂torusVolume, pred z) → ∀ᵐ x ∂μQ, pred (τ x) := by
  intro μQ chart τ
  obtain ⟨pull, hPull, hRight, hFrom⟩ := affine_pull_color x0 L hJac hvol Q hQ hBox
  run_tac liftM (recordBoundary "SAME_COLOR_PULL_SELECTED")
  obtain ⟨P, hP⟩ := pointwise_l2_postcompose (E := Color) (F := Tensor) (τ := τ) pull hPull (encode ads)
  run_tac liftM (recordBoundary "SAME_L2_TENSOR_POSTCOMPOSITION_SELECTED")
  exact ⟨P, hP, hRight, hFrom⟩

end TensorPull
end AffinePull

run_cmd recordBoundary "ACTUAL_AFFINE_HAAR_PULL_BOUNDED_AND_FIXED_INVERSE"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 0;
    ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U →
    let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := MeasureTheory.Lp Fc 2 muQ;
    let Jnative := ASDDomains.JetSpace μ 0 0;
    let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
    let covered : Set P := Subtype.val ⁻¹' (ASDGeometry.uniformizingMap G ν C.chart '' Q);
    let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 0;
    let lift := fun (a : Core) (θ : Model 4 → Fc) =>
      ContDiffOn ℝ ∞ θ U ∧ ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
        (v : Fin 0 → Model 4), θ z.val v = C.fiberIsometry z
          (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)));
    ∀ (Y : Submodule ℝ Jnative), (Y : Set Jnative) = Ynative →
    ∀ (read : Y →L[ℝ] L),
      (∀ (a : Core) (y : Y), y.val = coreJet a →
        ∀ θ : Model 4 → Fc, lift a θ → (fun z => read y z) =ᵐ[muQ] θ) →
    ∀ (Gamma : Subgroup (((Model 4) ≃ₗᵢ[ℝ] (Model 4)) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
      (∀ h : Gamma, MapsTo (h.val.1 : Model 4 → Model 4) Q Q) →
      (∀ h : Gamma, MeasurePreserving (h.val.1.symm : Model 4 → Model 4) muQ muQ) →
      (∀ k : ℤ, ∃ h : Gamma,
        (∀ z : Model 4, h.val.1 z = ASDAdjoint.deckCoordinates ν k z) ∧
        (∀ v : ad, h.val.2 v = C.isotropy k v)) →
      (∀ h : Gamma, ∃ j : ℤ,
        (∀ z : Model 4, h.val.1 z = ASDAdjoint.deckCoordinates ν j z) ∧
        (∀ v : ad, h.val.2 v = C.isotropy j v)) →
      (∀ (y : Y) (h : Gamma),
        (fun z : Model 4 => fullCoverTensorDeckValue 0 h.val (read y (h.val.1.symm z))) =ᵐ[muQ]
          (fun z : Model 4 => read y z)) →
    ∀ (χ η : Model 4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
      (∀ (k : ℤ) (z : Model 4), χ (ASDAdjoint.deckCoordinates ν k z) = χ z) →
      ContDiff ℝ ∞ η → tsupport η ⊆ Q → Set.EqOn η (fun _ => 1) (tsupport χ) →
      let avg := fun (θ : Model 4 → Fc) => fullCoverTensorDeckAverage 0 Gamma θ;
      let localized := fun (θ : Model 4 → Fc) => avg (fun z => η z • θ z);
      let supported := fun (y : Y) => (fun p : P => y.val 0 p) =ᵐ[μ.restrict coveredᶜ] 0;
      ∀ (Ret : L →L[ℝ] Y),
        (∀ f : L, supported (Ret f)) →
        (∀ f : L, (fun z => read (Ret f) z) =ᵐ[muQ] localized (fun z => f z)) →
        (∀ (f : L) (θ : Model 4 → Fc), ContDiff ℝ ∞ θ →
          (fun z => f z) =ᵐ[muQ] θ →
          ∃ a : Core, a.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (localized θ) ∧
            (Ret f).val = coreJet a) →
        (∀ y : Y, supported y → read y = 0 → y = 0) →
      let XJet := ASDDomains.JetSpace μ 0 2;
      let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
      ∀ (X : Submodule ℝ XJet), (X : Set XJet) = Xnative →
      let V := Model 4;
      let Ctor := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension);
      letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
      let Tor := UnitAddTorus (Fin 4);
      let muT := (volume : Measure Tor);
      let H := Lp Ctor 2 muT;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let physRead := fun z : Tor => (WithLp.toLp 2 ((2 * Real.pi) •
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : V);
      let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi};
      ∀ (ads : Ctor ≃ₗᵢ[ℝ] ad) (x0 : V) (Laff : V ≃L[ℝ] V),
        let coord := fun x : V => x0 + Laff x;
        let jac := |LinearMap.det Laff.toLinearEquiv.toLinearMap|;
        0 < jac → Measure.map coord (volume : Measure V) = ENNReal.ofReal jac⁻¹ • volume →
        Q ⊆ coord '' box →
        let chart := coord ∘ physRead;
        let chartInv := fun x : V => fun i : Fin 4 =>
          ((((Laff.symm (x - x0)).ofLp i / (2 * Real.pi)) : ℝ) : UnitAddCircle);
        let region := chart ⁻¹' Q;
        let enc := fun (v : Ctor) => ContinuousMultilinearMap.uncurry0 ℝ V (ads v);
        let eval0 := fun (f : L) (z : V) => f z (0 : Fin 0 → V);
        let κ := χ ∘ coord;
        let dκ := fun i z => fderiv ℝ κ z (dir i);
        let ddκ := fun i j z => fderiv ℝ (dκ j) z (dir i);
        ∀ (R : H →L[ℝ] X) (N0 : X →L[ℝ] Y) (IY : Y →L[ℝ] H),
          (∀ y : Y, (fun z : Tor => IY y z) =ᵐ[muT]
            region.indicator (fun z => ads.symm (eval0 (read y) (chart z)))) →
          (∀ f : H, supported (N0 (R f))) →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
        ∀ (a : Fin 4 → Fin 4 → V → ℝ) (b : Fin 4 → V → Ctor →L[ℝ] Ctor)
          (c : V → Ctor →L[ℝ] Ctor),
        ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
          (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[muT] fun z => a i j (physRead z) • f z) →
          (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[muT] fun z => b i (physRead z) (f z)) →
          (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[muT] fun z => c (physRead z) (f z)) →
          let Pper := -(∑ i : Fin 4, T i i) +
            (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
            (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
        ∀ (M Scut Inv : H →L[ℝ] H) (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => χ (chart z) • f z) →
          (∀ (f : H) i, (fun z : Tor => M1 i f z) =ᵐ[muT] fun z => dκ i (physRead z) • f z) →
          (∀ (f : H) i j, (fun z : Tor => M2 i j f z) =ᵐ[muT] fun z => ddκ i j (physRead z) • f z) →
          J0.comp Scut = M.comp J0 →
          (∀ i, (D i).comp Scut = M.comp (D i) + (M1 i).comp J0) →
          (∀ i j, (T i j).comp Scut = M.comp (T i j) +
            ((M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J0)) →
          (∀ f : H, (fun x : V => read (N0 (R f)) x) =ᵐ[muQ]
            avg (fun x : V => enc (Pper (Scut f) (chartInv x)))) →
          let B := R.comp (Inv.comp (M.comp IY));
          let ER := M.comp M - Pper.comp (Scut.comp (Inv.comp M));
          IsCompactOperator ER →
          let square := fun (θ : V → Fc) (z : V) =>
            @ite Fc (z ∈ U) (Classical.propDecidable _) ((χ z)^2 • θ z) 0;
          ∃ (CutSquare KY : Y →L[ℝ] Y),
            CutSquare - N0.comp B = KY ∧ IsCompactOperator KY ∧
            (∀ y : Y, supported (CutSquare y) ∧
              (fun z : V => read (CutSquare y) z) =ᵐ[muQ] (fun z => (χ z)^2 • read y z)) ∧
            ∀ (a : Core) (y : Y), y.val = coreJet a →
              ∀ θ : V → Fc, lift a θ →
                ∃ aχ : Core, aχ.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (square θ) ∧
                  (CutSquare y).val = coreJet aχ

run_cmd recordBoundary "ORIGINAL_LITERAL_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
/-- The native right body comparison has precisely the same physical square
and the descent of the actual compact periodic right defect. -/
theorem same_native_scalar_right_composition_has_its_actual_physical_square_and_compact_defect :
    literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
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
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  run_tac liftM (recordBoundary "ORIGINAL_GEOMETRY_INSTANCES_RETAINED")
  intro E J g Aref Dref ad μ hGeom Adj Tan AdjMap TanMap hAdj hTan s C U Core
    Q hQ hQU Fc muQ L Jnative Ynative covered coreJet lift Y hY read hCoreRead
    Gamma instGamma hDeck hMPdeck hDeckExact hDeckBack hInvariant χ η hχ hχQ hχDeck hη hηQ hηOne
    avg localized ysupp Ret hRetSupp hRetRead hRetCore hRetInject XJet Xnative X hX
    Vnative Ctor Tor muT H dNative xp box ads x0 Laff coord jac hjac hvol hBox
    chart τ region enc eval0 κ dκ ddκ R N0 IY hIY hN0Supp
    J0 D T aCoef bCoef cCoef Au Bu Cu hAu hBu hCu Pper
    M Scut Inv M1 M2 hM hM1 hM2 hCut0 hCut1 hCut2 hNative B ER hER square
  run_tac liftM (recordBoundary "EXACT_ORIGINAL_DATA_NAMED_WITHOUT_REDUCING_TYPE")
  let e := encode ads
  obtain ⟨Pull, hPull0, hRight0, hFrom⟩ := actual_pull ads x0 Laff hjac hvol Q hQ hBox
  have hPull (f : H) : (fun x => Pull f x) =ᵐ[muQ] (fun x => e (f (τ x))) := hPull0 f
  have hChartRight (x : V) (hx : x ∈ Q) : chart (τ x) = x := hRight0 x hx
  have fromHaar {pred : Torus → Prop} (hp : ∀ᵐ z ∂muT, pred z) : ∀ᵐ x ∂muQ, pred (τ x) :=
    hFrom pred hp
  run_tac liftM (recordBoundary "ACTUAL_AFFINE_PULL_INSTANTIATED_ON_NATIVE_BLOCK")
  let CutSquare : Y →L[ℝ] Y := Ret.comp (Pull.comp ((M.comp M).comp IY))
  let KY : Y →L[ℝ] Y := Ret.comp (Pull.comp (ER.comp IY))
  have hCompact : IsCompactOperator KY :=
    ((hER.comp_clm IY).clm_comp Pull).clm_comp Ret
  run_tac liftM (recordBoundary "ACTUAL_B1174_BOUNDED_HAAR_PULL_AND_SAME_COMPACT_PERIODIC_DEFECT")
  let rsupp := chart ⁻¹' tsupport χ
  have hCoord : Continuous coord := continuous_const.add Laff.continuous
  have hκ (z : Torus) (hz : z ∉ rsupp) := cutoff_zero_germ hCoord (x := xp z) hz
  have hMzero (f : H) : ZeroOutside rsupp (M f) :=
    (hM f).mono fun z hz hsz => hz.trans (by
      change κ (xp z) • f z = 0
      have hzero : κ (xp z) = 0 := (hκ z hsz).1
      rw [hzero, zero_smul])
  have hM1zero (i : Fin 4) (f : H) : ZeroOutside rsupp (M1 i f) :=
    (hM1 f i).mono fun z hz hsz => hz.trans (by
      change fderiv ℝ κ (xp z) (dir i) • f z = 0
      rw [(hκ z hsz).2.1 i, zero_smul])
  have hM2zero (i j : Fin 4) (f : H) : ZeroOutside rsupp (M2 i j f) :=
    (hM2 f i j).mono fun z hz hsz => hz.trans (by
      change fderiv ℝ (fun t => fderiv ℝ κ t (dir j)) (xp z) (dir i) • f z = 0
      rw [(hκ z hsz).2.2 i j, zero_smul])
  have hPzero (f : H) : ZeroOutside rsupp (Pper (Scut f)) := by
    have hJt : ZeroOutside rsupp (J0 (Scut f)) := by
      have he : J0 (Scut f) = M (J0 f) := DFunLike.congr_fun hCut0 f
      rw [he]
      exact hMzero _
    have hDt (i : Fin 4) : ZeroOutside rsupp (D i (Scut f)) := by
      have he : D i (Scut f) = M (D i f) + M1 i (J0 f) := DFunLike.congr_fun (hCut1 i) f
      rw [he]
      exact zeroOutside_add (hMzero _) (hM1zero i _)
    have hTt (i j : Fin 4) : ZeroOutside rsupp (T i j (Scut f)) := by
      have he : T i j (Scut f) = M (T i j f) + (M1 i (D j f) + M1 j (D i f) + M2 i j (J0 f)) :=
        DFunLike.congr_fun (hCut2 i j) f
      rw [he]
      exact zeroOutside_add (hMzero _) (zeroOutside_add
        (zeroOutside_add (hM1zero i _) (hM1zero j _)) (hM2zero i j _))
    have hAt (i j : Fin 4) : ZeroOutside rsupp (Au i j (T i j (Scut f))) :=
      zeroOutside_op (fun z v => aCoef i j (xp z) • v) (fun _ => smul_zero _)
        (hAu _ i j) (hTt i j)
    have hBt (i : Fin 4) : ZeroOutside rsupp (Bu i (D i (Scut f))) :=
      zeroOutside_op (fun z v => bCoef i (xp z) v) (fun z => map_zero (bCoef i (xp z)))
        (hBu _ i) (hDt i)
    have hCt : ZeroOutside rsupp (Cu (J0 (Scut f))) :=
      zeroOutside_op (fun z v => cCoef (xp z) v) (fun z => map_zero (cCoef (xp z)))
        (hCu _) hJt
    simp only [Pper, add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply]
    exact zeroOutside_add (zeroOutside_add (zeroOutside_add
      (zeroOutside_neg (zeroOutside_sum _ fun i => hTt i i))
      (zeroOutside_sum _ fun i => zeroOutside_sum _ (hAt i)))
      (zeroOutside_sum _ hBt)) hCt
  have hηSupport (x : V) (hx : x ∈ tsupport χ) : η x = 1 := hηOne hx
  have dropEta (f : H) (hf : ZeroOutside rsupp f) :
      (fun x => η x • Pull f x) =ᵐ[muQ] (fun x => e (f (τ x))) := by
    have hF : ∀ᵐ x ∂muQ, τ x ∉ rsupp → f (τ x) = 0 := fromHaar hf
    filter_upwards [hPull f, hF, ae_restrict_mem (μ := (volume : Measure V)) hQ.isClosed.measurableSet] with x hp hz hx
    change η x • Pull f x = e (f (τ x))
    rw [hp]
    by_cases hS : x ∈ tsupport χ
    · rw [hηSupport x hS]
      exact one_smul ℝ (e (f (τ x)))
    · have hT : τ x ∉ rsupp := by
        change chart (τ x) ∉ tsupport χ
        rw [hChartRight x hx]
        exact hS
      rw [hz hT, map_zero]
      exact smul_zero (A := Tensor) (η x)
  have ysupp_sub {v w : Y} (hv : ysupp v) (hw : ysupp w) : ysupp (v-w) := by
    change (fun p : P => ((v.val 0) - (w.val 0)) p) =ᵐ[μ.restrict coveredᶜ] 0
    have hsub : ∀ᵐ p ∂μ.restrict coveredᶜ,
        ((v.val 0) - (w.val 0)) p = (v.val 0) p - (w.val 0) p :=
      ae_restrict_of_ae (Lp.coeFn_sub (v.val 0) (w.val 0))
    change (fun p : P => (v.val 0) p) =ᵐ[μ.restrict coveredᶜ] 0 at hv
    change (fun p : P => (w.val 0) p) =ᵐ[μ.restrict coveredᶜ] 0 at hw
    filter_upwards [hsub, hv, hw] with p h0 hvp hwp
    change (v.val 0) p = 0 at hvp
    change (w.val 0) p = 0 at hwp
    change ((v.val 0) - (w.val 0)) p = 0
    rw [h0, hvp, hwp, sub_zero]
  have native_eq {v w : Y} (hv : ysupp v) (hw : ysupp w) (h : read v = read w) : v = w := by
    apply sub_eq_zero.mp
    apply hRetInject (v-w) (ysupp_sub hv hw)
    rw [map_sub, h, sub_self]
  have hReturn (f : H) : Ret (Pull (Pper (Scut f))) = N0 (R f) := by
    apply native_eq (hRetSupp _) (hN0Supp f)
    apply Lp.ext
    exact ((hRetRead _).trans
      (average_ae_congr Gamma hMPdeck (dropEta _ (hPzero f)))).trans (hNative f).symm
  have hRightEq : CutSquare - N0.comp B = KY := by
    apply ContinuousLinearMap.ext
    intro y
    change Ret (Pull (M (M (IY y)))) - N0 (R (Inv (M (IY y)))) =
      Ret (Pull (M (M (IY y)) - Pper (Scut (Inv (M (IY y))))))
    rw [← hReturn (Inv (M (IY y))), map_sub, map_sub]
  run_tac liftM (recordBoundary "SUPPORTED_RIGHT_COMPOSITION_AND_IDENTICAL_DESCENDED_DEFECT")
  have hχInv (h : Gamma) (x : V) : χ (h.val.1.symm x) = χ x := by
    obtain ⟨j, hj, _⟩ := hDeckBack h
    have hh := hχDeck j (h.val.1.symm x)
    rw [← hj, LinearIsometryEquiv.apply_symm_apply] at hh
    exact hh.symm
  have hMtwice (f : H) : (fun z => M (M f) z) =ᵐ[muT] fun z => (χ (chart z))^2 • f z := by
    filter_upwards [hM (M f), hM f] with z h0 h1
    change M (M f) z = (χ (chart z))^2 • f z
    rw [h0, h1, smul_smul, pow_two]
  have hPullSq (y : Y) : (fun x => Pull (M (M (IY y))) x) =ᵐ[muQ] fun x => (χ x)^2 • read y x := by
    have hMM := fromHaar (hMtwice (IY y))
    have hYae := fromHaar (hIY y)
    filter_upwards [hPull (M (M (IY y))), hMM, hYae, ae_restrict_mem (μ := (volume : Measure V))
      hQ.isClosed.measurableSet] with x hP hM2 hY0 hQx
    have hr : τ x ∈ region := by
      change chart (τ x) ∈ Q
      rw [hChartRight x hQx]
      exact hQx
    change IY y (τ x) = region.indicator (fun z => ads.symm (read y (chart z) (0 : Fin 0 → V))) (τ x) at hY0
    rw [Set.indicator_of_mem hr, hChartRight x hQx] at hY0
    change M (M (IY y)) (τ x) = (χ (chart (τ x)))^2 • IY y (τ x) at hM2
    change Pull (M (M (IY y))) x = (χ x)^2 • read y x
    rw [hP, hM2, hChartRight x hQx, hY0, map_smul]
    exact congrArg ((χ x)^2 • ·) (encode_decode ads (read y x))
  have eta_square (θ : V → Tensor) (x : V) :
      η x • ((χ x)^2 • θ x) = (χ x)^2 • θ x := by
    by_cases hx : x ∈ tsupport χ
    · rw [hηSupport x hx]
      exact one_smul ℝ ((χ x)^2 • θ x)
    · have hzero : (χ x)^2 • θ x = 0 := by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0)]
        exact zero_smul ℝ (θ x)
      exact (congrArg (η x • ·) hzero).trans ((smul_zero (η x)).trans hzero.symm)
  have hSquareRead (y : Y) :
      (fun x => read (CutSquare y) x) =ᵐ[muQ] fun x => (χ x)^2 • read y x := by
    have he : (fun x => η x • Pull (M (M (IY y))) x) =ᵐ[muQ] fun x => (χ x)^2 • read y x :=
      (hPullSq y).mono fun x hx => (congrArg (η x • ·) hx).trans (eta_square (fun z => read y z) x)
    exact (hRetRead _).trans ((average_ae_congr Gamma hMPdeck he).trans
      (average_cutoff_square Gamma χ hχInv (fun z => read y z) (hInvariant y)))
  run_tac liftM (recordBoundary "SAME_MEASURED_PHYSICAL_SQUARE_ON_ORIGINAL_Y")
  refine ⟨CutSquare, KY, hRightEq, hCompact, fun y => ⟨hRetSupp _, hSquareRead y⟩, ?_⟩
  intro a y hy θ hlo
  let w (x : V) : Tensor := (χ x)^2 • θ x
  have hU : IsOpen U := C.chart.chart.open_source.preimage
    (ASDGeometry.normalUniformizingCoordinates_continuous ν)
  obtain ⟨hw, hwS, hwEq⟩ := square_cutoff_smooth hU hQU hχ hχQ hlo.1
  have hCore : (fun x => read y x) =ᵐ[muQ] θ := hCoreRead a y hy θ hlo
  have hRep : (fun x => Pull (M (M (IY y))) x) =ᵐ[muQ] w :=
    (hPullSq y).trans (hCore.mono fun x hx => congrArg ((χ x)^2 • ·) hx)
  have hFixed (h : Gamma) : fullCoverTensorDeckTransform 0 h.val w = w := by
    apply smooth_ae_deck_fixed hQ.isClosed.measurableSet h.val (hDeck h) hw.continuous (hwS.trans hχQ)
    have hAlong := (hMPdeck h).quasiMeasurePreserving.ae_eq_comp hCore
    filter_upwards [hAlong, hInvariant y h, hCore] with x ha hb hc
    change fullCoverTensorDeckValue 0 h.val ((χ (h.val.1.symm x))^2 • θ (h.val.1.symm x)) =
      (χ x)^2 • θ x
    change read y (h.val.1.symm x) = θ (h.val.1.symm x) at ha
    rw [map_smul, hχInv h x, ← ha, hb, hc]
  have hLoc : avg (fun x => η x • w x) = w := by
    rw [show (fun x => η x • w x) = w from funext (eta_square θ)]
    exact exact_average_fixed Gamma w hFixed
  obtain ⟨aχ, hA, hJet⟩ := hRetCore (Pull (M (M (IY y))) ) w hw hRep
  refine ⟨aχ, ?_, hJet⟩
  change aχ.val.val = actualOriginalCoverTensorDescend S hGeom s 0 (avg (fun x => η x • w x)) at hA
  have hW : w = square θ := hwEq
  have hf : (avg (fun x => η x • w x)) = square θ := hLoc.trans hW
  exact hA.trans (congrArg (fun φ : V → Tensor => actualOriginalCoverTensorDescend S hGeom s 0 φ) hf)
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRightPhysicalScalarBodyHasItsActualCompactDefect
