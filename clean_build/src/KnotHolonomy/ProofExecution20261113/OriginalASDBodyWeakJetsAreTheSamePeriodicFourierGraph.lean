import KnotHolonomy.ProofExecution20261113.OriginalASDActualPeriodicBodyHighGraphHasBothCompactCutoffCommutators
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet
import KnotHolonomy.ProofExecution20261113.FourTorusFourierTailFromActualDerivatives

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph

private abbrev Coord := EuclideanSpace ℝ (Fin 4)
private abbrev Component := Fin 3 × Fin 4
private abbrev Value := EuclideanSpace ℝ Component
private abbrev Mode := Fin 4 → ℤ
private abbrev Torus := UnitAddTorus (Fin 4)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Haar := (volume : Measure Torus)
private abbrev PeriodicLp := Lp Value 2 Haar
private abbrev period : ℝ := 2 * Real.pi
private abbrev mass : ℝ := (period ^ 4)⁻¹
private abbrev haarBox : Set Coord := {x | ∀ j : Fin 4, x.ofLp j ∈ Ioc (-Real.pi) Real.pi}
private abbrev boxRead (z : Torus) : Coord := WithLp.toLp 2
  (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1)
private abbrev toTorus (x : Coord) : Torus := fun j => ((x.ofLp j / period : ℝ) : UnitAddCircle)
private abbrev coordinate (j : Fin 4) : Coord := EuclideanSpace.single j (1 : ℝ)

private theorem toTorus_boxRead (z : Torus) : toTorus (boxRead z) = z := by
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ))
  have hp : period ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  funext j
  change ((period * (e z).1 j / period : ℝ) : UnitAddCircle) = z j
  rw [mul_div_cancel_left₀ _ hp]
  exact congrFun (e.symm_apply_apply z) j

private theorem measurable_toTorus : Measurable toTorus := by
  apply Measurable.of_eval
  intro j
  change Measurable (fun x : Coord => ((x.ofLp j / period : ℝ) : UnitAddCircle))
  fun_prop

private theorem lp_energy {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure X} (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x : X, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The same physical read gives zero extension into the torus, restriction back, and the exact Haar factor. -/
private theorem body_transports {O : Set Coord} (hO : MeasurableSet O) (hOB : O ⊆ haarBox)
    (hRead : MeasurePreserving boxRead Haar (ENNReal.ofReal mass • (volume : Measure Coord).restrict haarBox))
    (hReader : ∀ x ∈ haarBox, boxRead (toTorus x) = x) :
    let μ := (volume : Measure Coord).restrict O
    let F := Lp Value 2 μ
    ∃ (P : F →L[ℝ] PeriodicLp) (R : PeriodicLp →L[ℝ] F),
      (∀ v : F, (fun z : Torus => P v z) =ᵐ[Haar] fun z => O.indicator (fun x : Coord => v x) (boxRead z)) ∧
      (∀ u : PeriodicLp, (fun q : Coord => R u q) =ᵐ[μ] fun q => u (toTorus q)) ∧
      R.comp P = ContinuousLinearMap.id ℝ F ∧
      (∀ v : F, ‖P v‖ ^ 2 = mass * ‖v‖ ^ 2) ∧
      (∀ u : PeriodicLp, (∀ᵐ z : Torus ∂Haar, boxRead z ∉ O → u z = 0) → P (R u) = u) ∧
      (∀ (v : F) (f : Coord → Value), Continuous f →
        (∫ z : Torus, inner ℝ (P v z) (f (boxRead z)) ∂Haar) =
          mass * ∫ x : Coord, inner ℝ (v x) (f x) ∂μ) ∧
      Measure.QuasiMeasurePreserving toTorus μ Haar := by
  intro μ F
  let κ := ENNReal.ofReal mass
  let σ := κ • (volume : Measure Coord).restrict haarBox
  have hmPos : 0 < mass := inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)
  have hκ0 : κ ≠ 0 := (ENNReal.ofReal_pos.mpr hmPos).ne'
  have hκtop : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hσO : σ.restrict O = κ • μ := by
    rw [show σ = κ • (volume : Measure Coord).restrict haarBox from rfl,
      Measure.restrict_smul, Measure.restrict_restrict_of_subset hOB]
  have hLe : μ ≤ κ⁻¹ • σ := by
    change μ ≤ κ⁻¹ • κ • (volume : Measure Coord).restrict haarBox
    rw [smul_smul, ENNReal.inv_mul_cancel hκ0 hκtop, one_smul]
    exact Measure.restrict_mono hOB le_rfl
  have ht : MeasurePreserving toTorus σ Haar := by
    refine ⟨measurable_toTorus, ?_⟩
    change Measure.map toTorus (ENNReal.ofReal mass • (volume : Measure Coord).restrict haarBox) = Haar
    rw [← hRead.map_eq, Measure.map_map measurable_toTorus hRead.measurable,
      show toTorus ∘ boxRead = id from funext toTorus_boxRead, Measure.map_id]
  have hAC : μ ≪ σ := Measure.absolutelyContinuous_of_le_smul hLe
  have hQ : Measure.QuasiMeasurePreserving toTorus μ Haar := ht.quasiMeasurePreserving.mono_left hAC
  have hAE : ∀ᵐ q ∂μ, q ∈ O := ae_restrict_mem hO
  have hRestrictAE {p : Coord → Prop} (hp : ∀ᵐ q ∂μ, p q) :
      ∀ᵐ q ∂σ, q ∈ O → p q :=
    (ae_restrict_iff' hO).mp (by rwa [hσO, Measure.ae_ennreal_smul_measure_eq hκ0])
  have hm (v : F) : MemLp (O.indicator (fun q => v q)) 2 σ := by
    apply (memLp_indicator_iff_restrict hO).2
    rw [hσO]
    exact (Lp.memLp v).smul_measure hκtop
  let zeroExtend (v : F) := (hm v).toLp (O.indicator (fun q => v q))
  have hZero (v : F) : (fun q : Coord => zeroExtend v q) =ᵐ[σ] O.indicator (fun q => v q) :=
    (hm v).coeFn_toLp
  have hAdd (v v' : F) : zeroExtend (v + v') = zeroExtend v + zeroExtend v' := by
    apply Lp.ext
    filter_upwards [hZero (v + v'), hZero v, hZero v',
      Lp.coeFn_add (zeroExtend v) (zeroExtend v'), hRestrictAE (Lp.coeFn_add v v')] with q h₀ h₁ h₂ h₃ h₄
    rw [h₀,h₃,Pi.add_apply,h₁,h₂]
    by_cases hq : q ∈ O
    · simpa only [Set.indicator_of_mem hq,Pi.add_apply] using h₄ hq
    · simp only [Set.indicator_of_notMem hq,add_zero]
  have hSmul (a : ℝ) (v : F) : zeroExtend (a • v) = a • zeroExtend v := by
    apply Lp.ext
    filter_upwards [hZero (a • v), hZero v, Lp.coeFn_smul a (zeroExtend v),
      hRestrictAE (Lp.coeFn_smul a v)] with q h₀ h₁ h₂ h₃
    rw [h₀,h₂,Pi.smul_apply,h₁]
    by_cases hq : q ∈ O
    · simpa only [Set.indicator_of_mem hq,Pi.smul_apply] using h₃ hq
    · simp only [Set.indicator_of_notMem hq,smul_zero]
  have hZeroNorm (v : F) : ‖zeroExtend v‖ ^ 2 = mass * ‖v‖ ^ 2 := by
    rw [lp_energy, lp_energy]
    calc
      _ = ∫ q : Coord, O.indicator (fun x => ‖v x‖ ^ 2) q ∂σ := by
        apply integral_congr_ae
        filter_upwards [hZero v] with q hq
        rw [hq]
        by_cases hx : q ∈ O
        · simp only [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
      _ = _ := by
        rw [integral_indicator hO, hσO, integral_smul_measure, ENNReal.toReal_ofReal hmPos.le]
        rfl
  let ext : F →L[ℝ] Lp Value 2 σ := LinearMap.mkContinuous
    { toFun := zeroExtend, map_add' := hAdd, map_smul' := hSmul } (Real.sqrt mass) (fun v => by
      change ‖zeroExtend v‖ ≤ Real.sqrt mass * ‖v‖
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [hZeroNorm,mul_pow,Real.sq_sqrt hmPos.le])
  let P : F →L[ℝ] PeriodicLp :=
    (Lp.compMeasurePreservingₗᵢ ℝ boxRead hRead).toContinuousLinearMap.comp ext
  let cut : Lp Value 2 σ →L[ℝ] F := Lp.LpToLpOfMeasureLeSMul (ENNReal.inv_ne_top.mpr hκ0) hLe
  let R : PeriodicLp →L[ℝ] F :=
    cut.comp (Lp.compMeasurePreservingₗᵢ ℝ toTorus ht).toContinuousLinearMap
  have hP (v : F) : (fun z : Torus => P v z) =ᵐ[Haar]
      fun z => O.indicator (fun q : Coord => v q) (boxRead z) :=
    (Lp.coeFn_compMeasurePreserving (ext v) hRead).trans (hRead.quasiMeasurePreserving.ae (hZero v))
  have hR (u : PeriodicLp) : (fun q : Coord => R u q) =ᵐ[μ] fun q => u (toTorus q) :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul (ENNReal.inv_ne_top.mpr hκ0) hLe
      (Lp.compMeasurePreserving toTorus ht u)).trans
      (hAC.ae_le (Lp.coeFn_compMeasurePreserving u ht))
  refine ⟨P,R,hP,hR,?_,?_,?_,?_,hQ⟩
  · apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [hR (P v), hQ.ae (hP v), hAE] with q h₁ h₂ hq
    change R (P v) q = v q
    change P v (toTorus q) = O.indicator (fun x => v x) (boxRead (toTorus q)) at h₂
    rw [h₁,h₂,hReader q (hOB hq),Set.indicator_of_mem hq]
  · intro v
    change ‖(Lp.compMeasurePreservingₗᵢ ℝ boxRead hRead) (ext v)‖ ^ 2 = _
    rw [LinearIsometry.norm_map]
    exact hZeroNorm v
  · intro u hu
    apply Lp.ext
    filter_upwards [hP (R u), hRead.quasiMeasurePreserving.ae (hRestrictAE (hR u)), hu] with z h₁ h₂ h₃
    change boxRead z ∈ O → R u (boxRead z) = u (toTorus (boxRead z)) at h₂
    by_cases hq : boxRead z ∈ O
    · rw [h₁,Set.indicator_of_mem hq,h₂ hq,toTorus_boxRead]
    · rw [h₁,Set.indicator_of_notMem hq,h₃ hq]
  · intro v f hf
    let paired (q : Coord) := inner ℝ (O.indicator (fun x => v x) q) (f q)
    have hp : AEStronglyMeasurable paired σ := (hm v).aestronglyMeasurable.inner hf.aestronglyMeasurable
    have hp' : AEStronglyMeasurable paired (Measure.map boxRead Haar) := hRead.map_eq.symm ▸ hp
    calc
      _ = ∫ z : Torus, paired (boxRead z) ∂Haar :=
        integral_congr_ae ((hP v).mono fun z hz => congrArg (fun y => inner ℝ y (f (boxRead z))) hz)
      _ = ∫ q : Coord, paired q ∂σ := by
        rw [← integral_map hRead.measurable.aemeasurable hp', hRead.map_eq]
      _ = ∫ q : Coord, O.indicator (fun x => inner ℝ (v x) (f x)) q ∂σ := by
        apply integral_congr_ae
        filter_upwards with q
        by_cases hx : q ∈ O
        · simp [paired,Set.indicator_of_mem hx]
        · simp [paired,Set.indicator_of_notMem hx]
      _ = _ := by
        rw [integral_indicator hO,hσO,integral_smul_measure,ENNReal.toReal_ofReal hmPos.le]
        rfl

open private physicalCoeff physicalCoeff_value weak_deriv_fourier_coeff vectorCore vectorCore_smooth
  vectorCore_direction vectorCap vectorCap_value vectorCap_tendsto from
  KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet

private abbrev Axis := Fin 4
private abbrev Word := List Axis
private abbrev BodyMeasure (O : Set Coord) := (volume : Measure Coord).restrict O
private abbrev BodyLp (O : Set Coord) := Lp Value 2 (BodyMeasure O)
private abbrev direction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (i : Axis) (f : Coord → Y) (x : Coord) := fderiv ℝ f x (coordinate i)
private abbrev coefficient (u : PeriodicLp) (j : Component) (k : Mode) :=
  UnitAddTorus.mFourierCoeff (fun z : Torus => (WithLp.ofLp (u z) j : ℂ)) k
private abbrev multiplier (i : Axis) (k : Mode) := Complex.I * (k i : ℂ)

private abbrev FinComponent := Fin (Fintype.card Component)
private abbrev FinValue := EuclideanSpace ℝ FinComponent
private abbrev FinLp := Lp FinValue 2 Haar
private noncomputable def componentIndex : Component ≃ FinComponent := Fintype.equivFin Component
private def componentOrder : Value ≃ₗᵢ[ℝ] FinValue :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ componentIndex
private abbrev up : Value →L[ℝ] FinValue := componentOrder.toContinuousLinearEquiv.toContinuousLinearMap
private abbrev down : FinValue →L[ℝ] Value := componentOrder.symm.toContinuousLinearEquiv.toContinuousLinearMap
private abbrev reindexLp : PeriodicLp →L[ℝ] FinLp := up.compLpL 2 Haar
private abbrev restoreLp : FinLp →L[ℝ] PeriodicLp := down.compLpL 2 Haar

private theorem reindex_coefficient (u : PeriodicLp) (s : Component) (k : Mode) :
    UnitAddTorus.mFourierBasis.repr (physicalCoeff (componentIndex s) (reindexLp u)) k =
      coefficient u s k := by
  rw [UnitAddTorus.mFourierBasis_repr]
  unfold UnitAddTorus.mFourierCoeff
  apply integral_congr_ae
  filter_upwards [physicalCoeff_value (componentIndex s) (reindexLp u), up.coeFn_compLpL u] with z h₁ h₂
  rw [h₁,h₂]
  have he : (up (u z)).ofLp (componentIndex s) = (u z).ofLp s := by
    change (u z).ofLp (componentIndex.symm (componentIndex s)) = (u z).ofLp s
    rw [Equiv.symm_apply_apply]
  rw [he]

private theorem directional_linear {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : Coord → X} {x : Coord}
    (h : DifferentiableAt ℝ f x) (i : Axis) : direction i (L ∘ f) x = L (direction i f x) := by
  exact congrArg (fun D : Coord →L[ℝ] Y => D (coordinate i))
    (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv

private theorem directional_continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Coord → X} (hf : ContDiff ℝ ∞ f) (i : Axis) : Continuous (direction i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem compact_plateau {O K : Set Coord} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ η : Coord → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ O ∧
      ∀ x ∈ K, η =ᶠ[𝓝 x] (fun _ => 1) := by
  obtain ⟨V,hV,hKV,hVO,hcV⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨W,hW,hVW,hWO,hcW⟩ := exists_open_between_and_isCompact_closure hcV hO hVO
  obtain ⟨η,hη,_,hsupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hW hcV.isClosed hVW
  have hts : tsupport η = closure W := congrArg closure hsupp
  refine ⟨η,hη,?_,?_,fun x hx => ?_⟩
  · rwa [HasCompactSupport,hts]
  · exact hts ▸ hWO
  · filter_upwards [hV.mem_nhds (hKV hx)] with y hy
    exact (hOne y).mp (subset_closure hy)

private abbrev WeakJets (O : Set Coord) (r : ℕ) (jets : Word → BodyLp O) : Prop :=
  ∀ (word : Word) (i : Axis), word.length < r →
    ∀ v : Coord → Value, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
      (∫ q : Coord, inner ℝ (jets (i :: word) q) (v q) ∂(BodyMeasure O)) =
        -(∫ q : Coord, inner ℝ (jets word q) (direction i v q) ∂(BodyMeasure O))

private theorem pair_on_support {O K : Set Coord} (v : BodyLp O)
    (hz : ∀ᵐ q : Coord ∂(BodyMeasure O), q ∉ K → v q = 0)
    {f g : Coord → Value} (hfg : EqOn f g K) :
    (∫ q : Coord, inner ℝ (v q) (f q) ∂(BodyMeasure O)) =
      ∫ q : Coord, inner ℝ (v q) (g q) ∂(BodyMeasure O) := by
  apply integral_congr_ae
  filter_upwards [hz] with q hq
  by_cases hk : q ∈ K
  · rw [hfg hk]
  · simp [hq hk]

/-- The compact plateau lets every smooth periodic test use the exact local weak identity. -/
private theorem body_to_periodic_step {O K : Set Coord} {P : BodyLp O →L[ℝ] PeriodicLp}
    (hPair : ∀ (v : BodyLp O) (f : Coord → Value), Continuous f →
      (∫ z : Torus, inner ℝ (P v z) (f (boxRead z)) ∂Haar) =
        mass * ∫ x : Coord, inner ℝ (v x) (f x) ∂(BodyMeasure O))
    {r : ℕ} {jets : Word → BodyLp O} (hWeak : WeakJets O r jets)
    (hSupport : ∀ word, word.length ≤ r → ∀ᵐ q : Coord ∂(BodyMeasure O), q ∉ K → jets word q = 0)
    {η : Coord → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηO : tsupport η ⊆ O)
    (hηK : ∀ x ∈ K, η =ᶠ[𝓝 x] (fun _ => 1))
    (word : Word) (i : Axis) (hw : word.length < r) (test : Coord → Value) (htest : ContDiff ℝ ∞ test) :
    (∫ z : Torus, inner ℝ (P (jets (i :: word)) z) (test (boxRead z)) ∂Haar) =
      -(∫ z : Torus, inner ℝ (P (jets word) z) (direction i test (boxRead z)) ∂Haar) := by
  let ψ : Coord → Value := fun q => η q • test q
  have hs : tsupport ψ ⊆ tsupport η := tsupport_smul_subset_left η test
  have hψc : HasCompactSupport ψ := hηc.of_isClosed_subset (isClosed_tsupport ψ) hs
  have hGerm {q : Coord} (hq : q ∈ K) : ψ =ᶠ[𝓝 q] test := by
    filter_upwards [hηK q hq] with y hy
    change η y • test y = test y
    rw [hy,one_smul]
  rw [hPair _ _ htest.continuous, hPair _ _ (directional_continuous htest i),
    pair_on_support _ (hSupport (i :: word) (Nat.succ_le_of_lt hw)) (fun q hq => (hGerm hq).eq_of_nhds.symm),
    pair_on_support _ (hSupport word hw.le)
      (fun q hq => congrArg (fun L : Coord →L[ℝ] Value => L (coordinate i)) (hGerm hq).fderiv_eq.symm),
    hWeak word i hw ψ (hη.smul htest) hψc (hs.trans hηO), mul_neg]

private theorem fourier_step {u u' : PeriodicLp} (i : Axis)
    (hWeak : ∀ v : Coord → Value, ContDiff ℝ ∞ v →
      (∫ z : Torus, inner ℝ (u' z) (v (boxRead z)) ∂Haar) =
        -(∫ z : Torus, inner ℝ (u z) (direction i v (boxRead z)) ∂Haar))
    (s : Component) (k : Mode) :
    coefficient u' s k = multiplier i k * coefficient u s k := by
  have hFinite : ∀ v : Coord → FinValue, ContDiff ℝ ∞ v →
      (∀ k : Mode, ∀ x : Coord, v (x + WithLp.toLp 2 (fun j => period * (k j : ℝ))) = v x) →
      (∫ z : Torus, inner ℝ (reindexLp u' z) (v (boxRead z)) ∂Haar) =
        -(∫ z : Torus, inner ℝ (reindexLp u z) (direction i v (boxRead z)) ∂Haar) := by
    intro v hv _
    let test : Coord → Value := down ∘ v
    have ht : ContDiff ℝ ∞ test := down.contDiff.comp hv
    have hInner (a : Value) (b : FinValue) : inner ℝ (up a) b = inner ℝ a (down b) := by
      change inner ℝ (componentOrder a) b = inner ℝ a (componentOrder.symm b)
      rw [← componentOrder.inner_map_map, componentOrder.apply_symm_apply]
    have hL : (∫ z : Torus, inner ℝ (reindexLp u' z) (v (boxRead z)) ∂Haar) =
        ∫ z : Torus, inner ℝ (u' z) (test (boxRead z)) ∂Haar := by
      apply integral_congr_ae
      filter_upwards [up.coeFn_compLpL u'] with z hz
      rw [hz,hInner]
      rfl
    have hR : (∫ z : Torus, inner ℝ (reindexLp u z) (direction i v (boxRead z)) ∂Haar) =
        ∫ z : Torus, inner ℝ (u z) (direction i test (boxRead z)) ∂Haar := by
      apply integral_congr_ae
      filter_upwards [up.coeFn_compLpL u] with z hz
      rw [hz,hInner,directional_linear down (hv.differentiable (by simp) _) i]
    rw [hL,hR]
    exact hWeak test ht
  have h := weak_deriv_fourier_coeff (reindexLp u) (reindexLp u') i hFinite (componentIndex s) k
  rw [reindex_coefficient,reindex_coefficient] at h
  exact h

private theorem compact_inner_integrable {f v : Coord → Value} (hf : Continuous f)
    (hv : Continuous v) (hc : HasCompactSupport v) :
    Integrable (fun x => inner ℝ (f x) (v x)) (volume : Measure Coord) := by
  apply (hf.inner hv).integrable_of_hasCompactSupport
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport v)
  intro x hx
  by_contra hn
  exact hx (show inner ℝ (f x) (v x) = 0 from by
    rw [image_eq_zero_of_notMem_tsupport hn,inner_zero_right])

private theorem weak_for_smooth_pair {O : Set Coord} {f v : Coord → Value} (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ O) (i : Axis) :
    (∫ q : Coord, inner ℝ (direction i f q) (v q) ∂(BodyMeasure O)) =
      -(∫ q : Coord, inner ℝ (f q) (direction i v q) ∂(BodyMeasure O)) := by
  have hδ := tsupport_fderiv_apply_subset (f := v) ℝ (coordinate i)
  have hI := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Coord)) (v := coordinate i) (B := innerSL ℝ)
    (compact_inner_integrable (directional_continuous hf i) hv.continuous hc)
    (compact_inner_integrable hf.continuous (directional_continuous hv i) (hc.fderiv_apply ℝ (coordinate i)))
    (compact_inner_integrable hf.continuous hv.continuous hc)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hv.differentiable (by simp) x)
  have hL : (∫ q : Coord, inner ℝ (direction i f q) (v q) ∂(BodyMeasure O)) =
      ∫ q : Coord, inner ℝ (direction i f q) (v q) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),inner_zero_right]
  have hR : (∫ q : Coord, inner ℝ (f q) (direction i v q) ∂(BodyMeasure O)) =
      ∫ q : Coord, inner ℝ (f q) (direction i v q) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    change inner ℝ (f x) (fderiv ℝ v x (coordinate i)) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs (hδ h))),inner_zero_right]
  rw [hL,hR, ← neg_neg (∫ q : Coord, inner ℝ (direction i f q) (v q))]
  exact congrArg Neg.neg hI.symm

private theorem continuous_pairing {O : Set Coord} {v : Coord → Value}
    (hv : MemLp v 2 (BodyMeasure O)) :
    Continuous (fun a : BodyLp O => ∫ x : Coord, inner ℝ (a x) (v x) ∂(BodyMeasure O)) := by
  have hE (a : BodyLp O) : (∫ x : Coord, inner ℝ (a x) (v x) ∂(BodyMeasure O)) =
      inner ℝ a (hv.toLp v) := by
    rw [L2.inner_def]
    exact integral_congr_ae (hv.coeFn_toLp.symm.mono fun x hx => congrArg (fun v => inner ℝ (a x) v) hx)
  simpa only [hE,id_eq] using (continuous_id.inner continuous_const :
    Continuous (fun a : BodyLp O => inner ℝ a (hv.toLp v)))

/-- Finite Fourier truncations share the original jets and converge before applying the physical restriction. -/
private theorem periodic_to_body_step {O : Set Coord} (hO : MeasurableSet O) (hOB : O ⊆ haarBox)
    (hReader : ∀ x ∈ haarBox, boxRead (toTorus x) = x)
    {R : PeriodicLp →L[ℝ] BodyLp O}
    (hR : ∀ u : PeriodicLp, (fun q : Coord => R u q) =ᵐ[BodyMeasure O] fun q => u (toTorus q))
    (hQ : Measure.QuasiMeasurePreserving toTorus (BodyMeasure O) Haar)
    {u u' : PeriodicLp} (i : Axis)
    (hStep : ∀ s k, coefficient u' s k = multiplier i k * coefficient u s k)
    (v : Coord → Value) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ O) :
    (∫ q : Coord, inner ℝ (R u' q) (v q) ∂(BodyMeasure O)) =
      -(∫ q : Coord, inner ℝ (R u q) (direction i v q) ∂(BodyMeasure O)) := by
  let approximant (a : PeriodicLp) (n : ℕ) : PeriodicLp := restoreLp (vectorCap (reindexLp a) n)
  let smooth (a : PeriodicLp) (n : ℕ) : Coord → Value := down ∘ vectorCore (reindexLp a) n
  have hRound (a : PeriodicLp) : restoreLp (reindexLp a) = a := by
    apply Lp.ext
    filter_upwards [down.coeFn_compLpL (reindexLp a),up.coeFn_compLpL a] with z h₁ h₂
    rw [h₁,h₂]
    exact componentOrder.symm_apply_apply (a z)
  have hLim (a : PeriodicLp) : Tendsto (approximant a) atTop (𝓝 a) := by
    have h := (restoreLp.continuous.tendsto _).comp (vectorCap_tendsto (reindexLp a))
    rw [hRound a] at h
    exact h
  have hSmooth (a : PeriodicLp) (n : ℕ) : ContDiff ℝ ∞ (smooth a n) :=
    down.contDiff.comp (vectorCore_smooth (reindexLp a) n)
  have hFiniteStep (s : FinComponent) (k : Mode) :
      UnitAddTorus.mFourierBasis.repr (physicalCoeff s (reindexLp u')) k =
        multiplier i k * UnitAddTorus.mFourierBasis.repr (physicalCoeff s (reindexLp u)) k := by
    rw [← componentIndex.apply_symm_apply s, reindex_coefficient,reindex_coefficient]
    exact hStep _ _
  have hDiff (n : ℕ) (x : Coord) : direction i (smooth u n) x = smooth u' n x := by
    change direction i (down ∘ vectorCore (reindexLp u) n) x = _
    rw [directional_linear down ((vectorCore_smooth (reindexLp u) n).differentiable (by simp) x) i]
    exact congrArg down (vectorCore_direction (reindexLp u) (reindexLp u') n i hFiniteStep x)
  have hPeriodicValue (a : PeriodicLp) (n : ℕ) : (fun z : Torus => approximant a n z) =ᵐ[Haar]
      fun z => smooth a n (boxRead z) := by
    filter_upwards [down.coeFn_compLpL (vectorCap (reindexLp a) n),
      vectorCap_value (reindexLp a) n] with z h₁ h₂
    rw [h₁,h₂]
    rfl
  have hRestrictedValue (a : PeriodicLp) (n : ℕ) :
      (fun q : Coord => R (approximant a n) q) =ᵐ[BodyMeasure O] smooth a n := by
    filter_upwards [hR (approximant a n), hQ.ae (hPeriodicValue a n), ae_restrict_mem hO] with q h₁ h₂ hq
    change approximant a n (toTorus q) = smooth a n (boxRead (toTorus q)) at h₂
    rw [h₁,h₂,hReader q (hOB hq)]
  let left (a : BodyLp O) := ∫ q : Coord, inner ℝ (a q) (v q) ∂(BodyMeasure O)
  let right (a : BodyLp O) := -(∫ q : Coord, inner ℝ (a q) (direction i v q) ∂(BodyMeasure O))
  have hl : Continuous left := continuous_pairing (hv.continuous.memLp_of_hasCompactSupport hc)
  have hr : Continuous right :=
    (continuous_pairing ((directional_continuous hv i).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (coordinate i)))).neg
  have hAt (n : ℕ) : left (R (approximant u' n)) = right (R (approximant u n)) := by
    have hL : left (R (approximant u' n)) =
        ∫ q : Coord, inner ℝ (smooth u' n q) (v q) ∂(BodyMeasure O) :=
      integral_congr_ae ((hRestrictedValue u' n).mono fun q hq => congrArg (fun z => inner ℝ z (v q)) hq)
    have hR' : right (R (approximant u n)) =
        -(∫ q : Coord, inner ℝ (smooth u n q) (direction i v q) ∂(BodyMeasure O)) :=
      congrArg Neg.neg (integral_congr_ae ((hRestrictedValue u n).mono fun q hq =>
        congrArg (fun z => inner ℝ z (direction i v q)) hq))
    rw [hL,hR']
    simpa only [hDiff n] using weak_for_smooth_pair (hSmooth u n) hv hc hs i
  change left (R u') = right (R u)
  exact tendsto_nhds_unique ((hl.tendsto _).comp ((R.continuous.tendsto _).comp (hLim u')))
    (((hr.tendsto _).comp ((R.continuous.tendsto _).comp (hLim u))).congr fun n => (hAt n).symm)

private abbrev WordIndex (r : ℕ) := Σ n : Fin (r+1), Fin n.val → Axis

private abbrev indexWord (r : ℕ) (w : Word) (hw : w.length ≤ r) : WordIndex r :=
  ⟨⟨w.length,Nat.lt_succ_of_le hw⟩,w.get⟩

private theorem word_of_index {r : ℕ} (w : Word) (hw : w.length ≤ r) :
    List.ofFn (indexWord r w hw).2 = w := List.ofFn_getElem

private theorem word_length {r : ℕ} (a : WordIndex r) : (List.ofFn a.2).length ≤ r := by
  simpa only [List.length_ofFn] using Nat.le_of_lt_succ a.1.isLt

private theorem word_injective (r : ℕ) : Function.Injective (fun a : WordIndex r => List.ofFn a.2) := by
  rintro ⟨⟨n,hn⟩,v⟩ ⟨⟨m,hm⟩,u⟩ hu
  have he : n = m := by simpa only [List.length_ofFn] using congrArg List.length hu
  subst m
  have hv : v = u := List.ofFn_injective hu
  subst u
  rfl

private theorem index_of_word {r : ℕ} (a : WordIndex r) (h : (List.ofFn a.2).length ≤ r) :
    indexWord r (List.ofFn a.2) h = a :=
  word_injective r (word_of_index (List.ofFn a.2) h)

private abbrev wordProduct (w : Word) (k : Mode) : ℂ :=
  (w.map fun i => multiplier i k).prod

private theorem word_product {r : ℕ} (a : WordIndex r) (k : Mode) :
    wordProduct (List.ofFn a.2) k = ∏ i : Fin a.1.val, multiplier (a.2 i) k := by
  simp only [wordProduct,List.map_ofFn,List.prod_ofFn,Function.comp_apply]

/-- The ordered recurrence allows every word of admissible length, including the empty slot. -/
private theorem word_coefficients (r : ℕ) (jets : Word → PeriodicLp)
    (hStep : ∀ w i, w.length < r → ∀ s k,
      coefficient (jets (i :: w)) s k = multiplier i k * coefficient (jets w) s k) :
    ∀ w, w.length ≤ r → ∀ s k, coefficient (jets w) s k =
      wordProduct w k * coefficient (jets []) s k := by
  intro w
  induction w with
  | nil =>
    intro _ s k
    simp only [wordProduct,List.map_nil,List.prod_nil,one_mul]
  | cons i w ih =>
    intro hw s k
    have hlt : w.length < r := Nat.lt_of_succ_le hw
    rw [hStep w i hlt s k, ih hlt.le s k]
    simp only [wordProduct,List.map_cons,List.prod_cons,mul_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Compactly supported body weak jets and the original all-order periodic graph have the same slots. -/
theorem the_same_supported_body_weak_jets_and_periodic_fourier_graph_are_exactly_equivalent :
let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let μbox := (volume : Measure E).restrict haarBox;
    MeasurePreserving readBox ν (ENNReal.ofReal ((w ^ 4)⁻¹) • μbox) →
    (∀ x ∈ haarBox, readBox (toT x) = x) →
    let Words := fun r : ℕ => Σ k : Fin (r + 1), Fin k.val → Fin 4;
    let G := fun (r : ℕ) => PiLp 2 (fun _ : Words r => H);
    let zword := fun r : ℕ => (⟨⟨0, Nat.succ_pos r⟩, fun i : Fin 0 => Fin.elim0 i⟩ : Words r);
    let mword := fun (r : ℕ) (a : Words r) (k : Fin 4 → ℤ) =>
      ∏ i : Fin a.1.val, mult (a.2 i) k;
    let jeth := fun (r : ℕ) (z : G r) =>
      ∀ (a : Words r) (i : I) (k : Fin 4 → ℤ),
        fc (WithLp.ofLp z a) i k = mword r a k * fc (WithLp.ofLp z (zword r)) i k;
    ∀ (S : ∀ r : ℕ, Submodule ℝ (G r)), (∀ r z, z ∈ S r ↔ jeth r z) →
      ∀ O : Set E, IsOpen O → O ⊆ box →
        let μ := (volume : Measure E).restrict O;
        let F := Lp C 2 μ;
        let δ := fun (i : Fin 4) (v : E → C) x => fderiv ℝ v x (d i);
        let Weak := fun (r : ℕ) (jets : List (Fin 4) → F) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < r →
            ∀ v : E → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O →
              (∫ q : E, inner ℝ (jets (i::word) q) (v q) ∂μ) =
                -(∫ q : E, inner ℝ (jets word q) (δ i v q) ∂μ);
        ∃ (periodize : F →L[ℝ] H) (restrictBody : H →L[ℝ] F),
          (∀ v : F, (fun z : T => periodize v z) =ᵐ[ν]
            fun z => O.indicator (fun q : E => v q) (readBox z)) ∧
          (∀ u : H, (fun q : E => restrictBody u q) =ᵐ[μ] fun q => u (toT q)) ∧
          restrictBody.comp periodize = ContinuousLinearMap.id ℝ F ∧
          (∀ v : F, ‖periodize v‖ ^ 2 = ((w ^ 4)⁻¹) * ‖v‖ ^ 2) ∧
          (∀ u : H, (∀ᵐ z : T ∂ν, readBox z ∉ O → u z = 0) →
            periodize (restrictBody u) = u) ∧
          ∀ (r : ℕ) (K : Set E), IsCompact K → K ⊆ O →
            (∀ (jets : List (Fin 4) → F), Weak r jets →
              (∀ word, word.length ≤ r → ∀ᵐ q : E ∂μ, q ∉ K → jets word q = 0) →
              ∃ u : S r,
                (∀ a : Words r,
                  WithLp.ofLp (u : G r) a = periodize (jets (List.ofFn a.2))) ∧
                ‖u‖ ^ 2 = ((w ^ 4)⁻¹) * ∑ a : Words r, ‖jets (List.ofFn a.2)‖ ^ 2) ∧
            ∀ (u : S r),
              (∀ a : Words r, ∀ᵐ z : T ∂ν, readBox z ∉ K →
                WithLp.ofLp (u : G r) a z = 0) →
              ∃ jets : List (Fin 4) → F,
                Weak r jets ∧
                (∀ a : Words r, jets (List.ofFn a.2) = restrictBody (WithLp.ofLp (u : G r) a)) ∧
                (∀ word, word.length ≤ r → ∀ᵐ q : E ∂μ, q ∉ K → jets word q = 0) ∧
                (∀ a : Words r, periodize (jets (List.ofFn a.2)) = WithLp.ofLp (u : G r) a)

:= by
  classical
  intro E I C d w box _closedBox HBox T ν readBox toT H fc mult μbox hRead hReader
  intro Words G zword mword jeth S hS O hO hOBox μ F δ Weak
  have hOB : O ⊆ haarBox := fun x hx j => Ioo_subset_Ioc_self (hOBox hx j)
  obtain ⟨periodize,restrictBody,hPeriodize,hRestrict,hLeft,hNorm,hRight,hPair,hQ⟩ :=
    body_transports hO.measurableSet hOB hRead hReader
  refine ⟨periodize,restrictBody,hPeriodize,hRestrict,hLeft,hNorm,hRight,?_⟩
  intro r K hK hKO
  constructor
  · intro jets hWeak hSupport
    obtain ⟨η,hη,hηc,hηO,hηK⟩ := compact_plateau hO hK hKO
    let slots (word : Word) : PeriodicLp := periodize (jets word)
    have hStep (word : Word) (i : Axis) (hw : word.length < r) (s : Component) (k : Mode) :
        coefficient (slots (i :: word)) s k = multiplier i k * coefficient (slots word) s k :=
      fourier_step i (body_to_periodic_step hPair hWeak hSupport hη hηc hηO hηK word i hw) s k
    let z : G r := WithLp.toLp 2 (fun a : Words r => slots (List.ofFn a.2))
    have hz : z ∈ S r := by
      apply (hS r z).2
      intro a s k
      have h := word_coefficients r slots hStep (List.ofFn a.2) (word_length a) s k
      rw [word_product] at h
      have hEmpty : List.ofFn (zword r).2 = [] := List.ofFn_zero
      change coefficient (slots (List.ofFn a.2)) s k = _ * coefficient (slots (List.ofFn (zword r).2)) s k
      rw [hEmpty]
      exact h
    refine ⟨⟨z,hz⟩,fun _ => rfl,?_⟩
    change ‖z‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => hNorm (jets (List.ofFn a.2))
  · intro u hSupport
    let slots (word : Word) : PeriodicLp :=
      if hw : word.length ≤ r then (u : G r).ofLp (indexWord r word hw) else 0
    let jets (word : Word) : BodyLp O := restrictBody (slots word)
    have hSlot (a : Words r) : slots (List.ofFn a.2) = (u : G r).ofLp a := by
      simp only [slots,dite_eq_left (word_length a),index_of_word]
    have hMult (word : Word) (hw : word.length ≤ r) (s : Component) (k : Mode) :
        coefficient (slots word) s k = wordProduct word k * coefficient ((u : G r).ofLp (zword r)) s k := by
      let a := indexWord r word hw
      have h := (hS r (u : G r)).1 u.property a s k
      change coefficient ((u : G r).ofLp a) s k
        = (∏ j : Fin a.1.val, multiplier (a.2 j) k) * coefficient ((u : G r).ofLp (zword r)) s k at h
      rw [← word_product a k, show List.ofFn a.2 = word from word_of_index word hw] at h
      simpa only [slots,dite_eq_left hw] using h
    have hStep (word : Word) (i : Axis) (hw : word.length < r) (s : Component) (k : Mode) :
        coefficient (slots (i :: word)) s k = multiplier i k * coefficient (slots word) s k := by
      rw [hMult (i :: word) (Nat.succ_le_of_lt hw),hMult word hw.le]
      simp only [wordProduct,List.map_cons,List.prod_cons,mul_assoc]
    refine ⟨jets,?_,?_,?_,?_⟩
    · intro word i hw v hv hc hs
      exact periodic_to_body_step hO.measurableSet hOB hReader hRestrict hQ i (hStep word i hw) v hv hc hs
    · intro a
      exact congrArg restrictBody (hSlot a)
    · intro word hw
      have hq : ∀ᵐ z : Torus ∂Haar, boxRead z ∉ K → slots word z = 0 := by
        simpa only [slots,dite_eq_left hw] using hSupport (indexWord r word hw)
      filter_upwards [hRestrict (slots word), hQ.ae hq, ae_restrict_mem hO.measurableSet] with q h₁ h₂ hqO
      intro hqK
      change jets word q = 0
      rw [show jets word q = slots word (toTorus q) from h₁]
      change boxRead (toTorus q) ∉ K → slots word (toTorus q) = 0 at h₂
      have hChart : boxRead (toTorus q) = q := hReader q (hOB hqO)
      exact h₂ (hChart.symm ▸ hqK)
    · intro a
      change periodize (restrictBody (slots (List.ofFn a.2))) = _
      rw [hSlot a]
      exact hRight _ ((hSupport a).mono fun z hz hno => hz (fun h => hno (hKO h)))


end KnotHolonomy.ProofExecution20261113.OriginalASDBodyWeakJetsAreTheSamePeriodicFourierGraph
