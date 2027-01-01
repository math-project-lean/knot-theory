import KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram
import KnotHolonomy.ContractRevision20261125.P003.P033E06OriginalNormalFiniteJet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open scoped Topology ENNReal ContDiff Manifold
open Set MeasureTheory Filter
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactTestStages NativeMollifiers NativeMollifierApproximation
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeCoverDensity
open KnotHolonomy.ContractRevision20261125.P003.P033I10NativeNormalizedCover
open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalCompactWeakJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
private abbrev X := NativeE 4

private theorem original_density_pos (S : ASDSetup.Raw.{u} d nu omega)
    (p : Completion.Surface d) (z : X) :
    0 < originalFullCoverGramDensity S p z := by
  change 0 < metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (KnotHolonomy.P002I02.originalFullCoverMetric S p z)
  exact metricDensity_pos _ _
    (KnotHolonomy.P002I02.originalFullCoverMetric_symmetric S p z)
    (KnotHolonomy.P002I02.originalFullCoverMetric_positive S p z)

theorem originalNormalCompactMeasure_bounds
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (L : Set X) (hL : IsCompact L)
    (hLV : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p)) :
    ∃ (lo hi : ℝ≥0∞), lo ≠ 0 ∧ lo ≠ ⊤ ∧ hi ≠ ⊤ ∧
      lo • ((volume : Measure X).restrict L) ≤ (originalNormalNormalizedCoverMeasure S p).restrict L ∧
      (originalNormalNormalizedCoverMeasure S p).restrict L ≤ hi • ((volume : Measure X).restrict L) := by
  let ρ : X → ℝ := originalFullCoverGramDensity S p
  let V : Set X := ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p)
  have hv : MeasurableSet V :=
    (ASDGeometry.normalUniformizingCoordinates_continuous nu).measurable
      (S.metricData.normalCharts p).chart.open_source.measurableSet
  have hρ : Continuous ρ := originalFullCoverGramDensity_continuous S hS p
  have hpos (z : X) : 0 < ρ z := original_density_pos S p z
  have hinv : Continuous (fun z : X => (ρ z)⁻¹) := hρ.inv₀ (fun z => (hpos z).ne')
  obtain ⟨A,hA⟩ := hL.exists_bound_of_continuousOn hinv.continuousOn
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn hρ.continuousOn
  let a : ℝ := (1 + max 0 A)⁻¹
  let b : ℝ := 1 + max 0 B
  have ha' : 0 < 1 + max 0 A := by have := le_max_left 0 A; linarith
  have ha : 0 < a := inv_pos.mpr ha'
  have hzA (z : X) (hz : z ∈ L) : a ≤ ρ z := by
    have hnorm : |(ρ z)⁻¹| ≤ A := by simpa only [Real.norm_eq_abs] using hA z hz
    have hi : (ρ z)⁻¹ ≤ 1 + max 0 A :=
      (le_abs_self _).trans (hnorm.trans ((le_max_right 0 A).trans (by linarith)))
    have hp' : 0 < (ρ z)⁻¹ := inv_pos.mpr (hpos z)
    simpa only [inv_inv] using (inv_le_inv₀ ha' hp').mpr hi
  have hzB (z : X) (hz : z ∈ L) : ρ z ≤ b := by
    have hnorm : |ρ z| ≤ B := by simpa only [Real.norm_eq_abs] using hB z hz
    exact (le_abs_self _).trans (hnorm.trans ((le_max_right 0 B).trans (by dsimp [b]; linarith)))
  let c : ℝ≥0∞ := (nu : ℝ≥0∞)⁻¹
  let lo : ℝ≥0∞ := c * ENNReal.ofReal a
  let hi : ℝ≥0∞ := c * ENNReal.ofReal b
  have hn : (nu : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.metric.1.ne'
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hn
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  refine ⟨lo,hi,mul_ne_zero hc0 (ne_of_gt (ENNReal.ofReal_pos.mpr ha)),
    ENNReal.mul_ne_top hct ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top hct ENNReal.ofReal_ne_top,?_⟩
  have hmeasure (T : Set X) (hT : MeasurableSet T) :
      (originalNormalNormalizedCoverMeasure S p).restrict L T =
        c * ∫⁻ z in T ∩ L, ENNReal.ofReal (ρ z) := by
    have hTL := hT.inter hL.isClosed.measurableSet
    have he : (T ∩ L) ∩ V = T ∩ L := inter_eq_left.mpr (inter_subset_right.trans hLV)
    change ((c • ((volume : Measure X).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict V).restrict L) T = _
    rw [Measure.restrict_smul, Measure.smul_apply, Measure.restrict_apply hT,
      Measure.restrict_apply hTL, withDensity_apply _ (hTL.inter hv), he, smul_eq_mul]
  constructor
  · apply Measure.le_iff.mpr
    intro T hT
    have hTL := hT.inter hL.isClosed.measurableSet
    rw [Measure.smul_apply, Measure.restrict_apply hT, hmeasure T hT]
    simp only [smul_eq_mul,lo,mul_assoc]
    gcongr
    calc
      ENNReal.ofReal a * (volume : Measure X) (T ∩ L) =
          ∫⁻ _ in T ∩ L, ENNReal.ofReal a := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) hTL] with z hz
        exact ENNReal.ofReal_le_ofReal (hzA z hz.2)
  · apply Measure.le_iff.mpr
    intro T hT
    have hTL := hT.inter hL.isClosed.measurableSet
    rw [hmeasure T hT, Measure.smul_apply, Measure.restrict_apply hT]
    simp only [smul_eq_mul,hi,mul_assoc]
    gcongr
    calc
      _ ≤ ∫⁻ _ in T ∩ L, ENNReal.ofReal b := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure X)) hTL] with z hz
        exact ENNReal.ofReal_le_ofReal (hzB z hz.2)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

def compactOrdinaryJet {L : Set X} {r m : ℕ}
    (f : testStage 4 r L) (a : JetIndex 4 m) : X → NativeE r :=
  fun x => iteratedFDeriv ℝ a.1.val f.val x (reverseBasisTuple 4 a.1.val a.2)

theorem compactOrdinaryJet_zero {L : Set X} {r m : ℕ}
    (f : testStage 4 r L) : compactOrdinaryJet f (zeroJetIndex 4 m) = f.val := by
  funext x
  simp only [compactOrdinaryJet,zeroJetIndex,iteratedFDeriv_zero_apply]

def weightedStageJetDist (S : ASDSetup.Raw.{u} d nu omega)
    (p : Completion.Surface d) (L : Set X) {r m : ℕ}
    (f g : testStage 4 r L) (a : JetIndex 4 m) : ℝ :=
  (eLpNorm (fun x => compactOrdinaryJet f a x - compactOrdinaryJet g a x)
    2 ((originalNormalNormalizedCoverMeasure S p).restrict L)).toReal

private theorem jet_smooth_zero {L : Set X} {r : ℕ} (hL : IsCompact L)
    (f : testStage 4 r L) (n : ℕ) (a : Fin n → Fin 4) :
    ContDiff ℝ ∞ (fun x => iteratedFDeriv ℝ n f.val x (reverseBasisTuple 4 n a)) ∧
    ∀ x ∉ L, iteratedFDeriv ℝ n f.val x (reverseBasisTuple 4 n a) = 0 := by
  induction n with
  | zero =>
    have h : ContDiff ℝ ∞ f.val ∧ (∀ x ∉ L, f.val x = 0) := ⟨f.property.1,f.property.2⟩
    simpa only [iteratedFDeriv_zero_apply] using h
  | succ n ih =>
    let a₀ : Fin n → Fin 4 := Fin.init a
    let j : Fin 4 := a (Fin.last n)
    let F : X → NativeE r := fun x => iteratedFDeriv ℝ n f.val x (reverseBasisTuple 4 n a₀)
    let v : X := EuclideanSpace.basisFun (Fin 4) ℝ j
    have eq (x : X) : iteratedFDeriv ℝ (n+1) f.val x (reverseBasisTuple 4 (n+1) a) =
        fderiv ℝ F x v := by
      have ha : Fin.snoc a₀ j = a := Fin.snoc_init_self a
      simpa only [F,v,ha] using (fderiv_reverseJetCoefficient 4 r n f.val f.property.1 a₀ j x).symm
    obtain ⟨hf,hz⟩ := ih a₀
    have hs : tsupport F ⊆ L := closure_minimal
      (fun x hx => by by_contra h; exact hx (hz x h)) hL.isClosed
    simp only [eq]
    refine ⟨(hf.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
    intro x hx
    have he : x ∉ tsupport F := fun hh => hx (hs hh)
    rw [fderiv_of_notMem_tsupport ℝ he]
    rfl

private theorem jet_memLp {L : Set X} {r m : ℕ} (hL : IsCompact L)
    (f : testStage 4 r L) (a : JetIndex 4 m) :
    MemLp (compactOrdinaryJet f a) 2 (volume : Measure X) :=
  (jet_smooth_zero hL f a.1.val a.2).1.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.intro hL (jet_smooth_zero hL f a.1.val a.2).2)

private theorem restriction_same {r : ℕ} {L : Set X} (hL : MeasurableSet L)
    (v : X → NativeE r) (hz : ∀ x ∉ L, v x = 0) :
    eLpNorm v 2 ((volume : Measure X).restrict L) = eLpNorm v 2 volume := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hL]
  congr 1
  funext x
  by_cases hx : x ∈ L
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx,hz x hx]

private theorem bound_norm_toReal {r : ℕ} {μ ν : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (h : μ ≤ c • ν) (v : X → NativeE r) (hv : MemLp v 2 ν) :
    (eLpNorm v 2 μ).toReal ≤ (c ^ ((1 / (2 : ℝ≥0∞)).toReal)).toReal * (eLpNorm v 2 ν).toReal := by
  let b : ℝ≥0∞ := c ^ ((1 / (2 : ℝ≥0∞)).toReal)
  have hb : b ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hc).ne
  have hle := eLpNorm_mono_measure (p := (2 : ℝ≥0∞)) v h
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hv.aestronglyMeasurable] at hle
  change eLpNorm v 2 μ ≤ b * eLpNorm v 2 ν at hle
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hb hv.eLpNorm_ne_top) hle
  simpa only [ENNReal.toReal_mul] using this

private theorem measure_smul_monotone {μ ν : Measure X} (h : μ ≤ ν) (c : ℝ≥0∞) :
    c • μ ≤ c • ν := by
  apply Measure.le_iff.mpr
  intro T hT
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h T) (by positivity : 0 ≤ c)

private theorem pair_congr {r : ℕ} (w : ChartL2 4 r) (v : X → NativeE r)
    (h : (fun x => w x) =ᵐ[volume] v) (φ : compactTests 4 r) :
    weakTestPair 4 r w φ = ∫ x, inner ℝ (v x) (φ.val x) := by
  unfold weakTestPair
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

private theorem diff_Lp_rep {r : ℕ} (u v : ChartL2 4 r) (g : X → NativeE r)
    (hg : (fun x => u x) =ᵐ[volume] g) :
    (fun x => g x - v x) =ᵐ[volume] fun x => (u - v) x := by
  filter_upwards [hg,Lp.coeFn_sub u v] with x hx hs
  rw [hs]
  change g x - v x = u x - v x
  rw [hx]

private theorem norm_from_Lp_rep {r : ℕ} (u v : ChartL2 4 r) (g : X → NativeE r)
    (hg : (fun x => u x) =ᵐ[volume] g) :
    (eLpNorm (fun x => g x - v x) 2 (volume : Measure X)).toReal = ‖u - v‖ := by
  rw [eLpNorm_congr_ae (diff_Lp_rep u v g hg),Lp.norm_def]

theorem originalNormalCompactWeakJets_exists
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (p : Completion.Surface d) (L : Set X) (hL : IsCompact L)
    (hLV : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.metricData.normalCharts p))
    (r m : ℕ) (f : ℕ → testStage 4 r L)
    (hC : ∀ a : JetIndex 4 m, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k → weightedStageJetDist S p L (f j) (f k) a < ε) :
    ∃ J : NativeEuclideanL2.WeakJetData 4 r m,
      (L.indicator (fun x => J.slot (zeroJetIndex 4 m) x)
        =ᵐ[volume] fun x => J.slot (zeroJetIndex 4 m) x) ∧
      (∀ a : JetIndex 4 m,
        Tendsto (fun N => (eLpNorm (fun x => compactOrdinaryJet (f N) a x -
          J.slot a x) 2 (volume : Measure X)).toReal) atTop (𝓝 0)) ∧
      (∀ a : JetIndex 4 m,
        Tendsto (fun N => (eLpNorm (fun x => compactOrdinaryJet (f N) a x -
          J.slot a x) 2 ((originalNormalNormalizedCoverMeasure S p).restrict L)).toReal)
          atTop (𝓝 0)) := by
  classical
  let μ := (originalNormalNormalizedCoverMeasure S p).restrict L
  let ν := (volume : Measure X).restrict L
  obtain ⟨lo,hi,hlo0,hlot,hhit,hl,hhi⟩ := originalNormalCompactMeasure_bounds S hS p L hL hLV
  have hv : ν ≤ lo⁻¹ • μ := by
    have h := measure_smul_monotone hl lo⁻¹
    rw [smul_smul,ENNReal.inv_mul_cancel hlo0 hlot,one_smul] at h
    exact h
  have hμ : μ ≤ hi • (volume : Measure X) :=
    hhi.trans (measure_smul_monotone Measure.restrict_le_self hi)
  have hac : μ ≪ (volume : Measure X) := Measure.absolutelyContinuous_of_le_smul hμ
  let c : ℝ := ((lo⁻¹) ^ ((1 / (2 : ℝ≥0∞)).toReal)).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  let U (N : ℕ) (a : JetIndex 4 m) : ChartL2 4 r :=
    (jet_memLp hL (f N) a).toLp (compactOrdinaryJet (f N) a)
  have hU (N : ℕ) (a : JetIndex 4 m) : (fun x => U N a x) =ᵐ[volume] compactOrdinaryJet (f N) a :=
    (jet_memLp hL (f N) a).coeFn_toLp
  have hpairBound (a : JetIndex 4 m) (j k : ℕ) :
      ‖U j a - U k a‖ ≤ c * weightedStageJetDist S p L (f j) (f k) a := by
    let v := fun x => compactOrdinaryJet (f j) a x - compactOrdinaryJet (f k) a x
    have hmvol : MemLp v 2 (volume : Measure X) := (jet_memLp hL (f j) a).sub (jet_memLp hL (f k) a)
    have hmμ : MemLp v 2 μ := MemLp.of_measure_le_smul hhit hμ hmvol
    have hz : ∀ x ∉ L, v x = 0 := by
      intro x hx
      change compactOrdinaryJet (f j) a x - compactOrdinaryJet (f k) a x = 0
      simp only [compactOrdinaryJet,(jet_smooth_zero hL (f j) a.1.val a.2).2 x hx,
        (jet_smooth_zero hL (f k) a.1.val a.2).2 x hx,sub_zero]
    have hr : v =ᵐ[volume] fun x => (U j a - U k a) x := by
      filter_upwards [hU j a,hU k a,Lp.coeFn_sub (U j a) (U k a)] with x h₁ h₂ hs
      change compactOrdinaryJet (f j) a x - compactOrdinaryJet (f k) a x = _
      rw [hs]
      change compactOrdinaryJet (f j) a x - compactOrdinaryJet (f k) a x = U j a x - U k a x
      rw [h₁,h₂]
    have h₁ := bound_norm_toReal (ENNReal.inv_ne_top.mpr hlo0) hv v hmμ
    change (eLpNorm v 2 ν).toReal ≤ c * weightedStageJetDist S p L (f j) (f k) a at h₁
    rw [restriction_same hL.isClosed.measurableSet v hz,eLpNorm_congr_ae hr,← Lp.norm_def] at h₁
    exact h₁
  have hCauchy (a : JetIndex 4 m) : CauchySeq (fun N => U N a) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hpos : 0 < 1 + c := by linarith
    obtain ⟨N,hN⟩ := hC a (ε/(1+c)) (div_pos hε hpos)
    refine ⟨N,?_⟩
    intro j hj k hk
    rw [dist_eq_norm]
    apply (hpairBound a j k).trans_lt
    have hh := (lt_div_iff₀ hpos).mp (hN j k hj hk)
    have hw : 0 ≤ weightedStageJetDist S p L (f j) (f k) a := ENNReal.toReal_nonneg
    nlinarith
  choose u hu using fun a : JetIndex 4 m => cauchySeq_tendsto_of_complete (hCauchy a)
  have haeq (N : ℕ) (a : JetIndex 4 m) :
      (fun x => compactOrdinaryJet (f N) a x - u a x) =ᵐ[volume] fun x => (U N a - u a) x :=
    diff_Lp_rep (U N a) (u a) _ (hU N a)
  have hn (a : JetIndex 4 m) :
      Tendsto (fun N => ‖U N a - u a‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hu a)
  have hwstep (n : Fin m) (a : Fin n.val → Fin 4) (j : Fin 4) (φ : compactTests 4 r) :
      weakTestPair 4 r (u ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩) φ =
        -weakTestPair 4 r (u ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩)
          (directionalCompactTest 4 r (EuclideanSpace.basisFun (Fin 4) ℝ j) φ) := by
    let a₁ : JetIndex 4 m := ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩
    let a₀ : JetIndex 4 m := ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩
    let v := EuclideanSpace.basisFun (Fin 4) ℝ j
    let ψ := directionalCompactTest 4 r v φ
    have hweak (N : ℕ) : weakTestPair 4 r (U N a₁) φ = -weakTestPair 4 r (U N a₀) ψ := by
      rw [pair_congr (U N a₁) _ (hU N a₁),pair_congr (U N a₀) _ (hU N a₀)]
      have heq : ∀ x, fderiv ℝ (compactOrdinaryJet (f N) a₀) x v =
          compactOrdinaryJet (f N) a₁ x :=
        fderiv_reverseJetCoefficient 4 r n.val (f N).val (f N).property.1 a j
      have h := smooth_compact_directional_ibp 4 r _ (jet_smooth_zero hL (f N) n.val a).1 v φ
      change (∫ x, inner ℝ (fderiv ℝ (compactOrdinaryJet (f N) a₀) x v) (φ.val x)) =
        -(∫ x, inner ℝ (compactOrdinaryJet (f N) a₀ x) (ψ.val x)) at h
      simpa only [heq] using h
    have htest (a : JetIndex 4 m) (χ : compactTests 4 r) :
        Tendsto (fun N => weakTestPair 4 r (U N a) χ) atTop
          (𝓝 (weakTestPair 4 r (u a) χ)) := by
      simpa only [weakTestPair_eq_inner] using
        (hu a).inner (tendsto_const_nhds (x := testToL2 4 r χ))
    change weakTestPair 4 r (u a₁) φ = -weakTestPair 4 r (u a₀) ψ
    apply tendsto_nhds_unique (htest a₁ φ)
    simpa only [hweak] using (htest a₀ ψ).neg
  let J : WeakJetData 4 r m := ⟨u,hwstep⟩
  refine ⟨J,?_,?_,?_⟩
  · let a := zeroJetIndex 4 m
    let W := (volume : Measure X).restrict Lᶜ
    have hw : W ≪ (volume : Measure X) := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    have hzero (N : ℕ) : (fun x => U N a x) =ᵐ[W] (0 : X → NativeE r) := by
      filter_upwards [(hU N a).filter_mono hw.ae_le,ae_restrict_mem (μ := (volume : Measure X))
        hL.isClosed.measurableSet.compl] with x hx hx'
      change U N a x = 0
      rw [hx,compactOrdinaryJet_zero]
      exact (f N).property.2 x hx'
    have hle (N : ℕ) : eLpNorm (fun x => u a x) 2 W ≤
        eLpNorm (fun x => (U N a - u a) x) 2 volume := by
      have he : (fun x => (U N a - u a) x) =ᵐ[W] fun x => - u a x := by
        filter_upwards [(Lp.coeFn_sub (U N a) (u a)).filter_mono hw.ae_le,hzero N] with x hx hz
        change U N a x = 0 at hz
        change (U N a - u a) x = -u a x
        rw [hx]
        change U N a x - u a x = -u a x
        rw [hz,zero_sub]
      have hr := eLpNorm_restrict_le (fun x => (U N a - u a) x) 2 (volume : Measure X) Lᶜ
      rw [eLpNorm_congr_ae he] at hr
      change eLpNorm (-(fun x => u a x)) 2 W ≤ _ at hr
      rw [eLpNorm_neg] at hr
      exact hr
    have hfin : eLpNorm (fun x => u a x) 2 W ≠ ⊤ :=
      ((Lp.memLp (u a)).mono_measure Measure.restrict_le_self).eLpNorm_ne_top
    have hr (N : ℕ) : (eLpNorm (fun x => u a x) 2 W).toReal ≤ ‖U N a - u a‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp (U N a - u a)).eLpNorm_ne_top (hle N)
    have hz' : (eLpNorm (fun x => u a x) 2 W).toReal ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds (hn a) (Eventually.of_forall hr)
    have hz : eLpNorm (fun x => u a x) 2 W = 0 :=
      by
        by_contra hnz
        exact (not_lt_of_ge hz') (ENNReal.toReal_pos hnz hfin)
    have hzero' := (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hz
    have hwhole := (ae_restrict_iff' hL.isClosed.measurableSet.compl).mp hzero'
    change L.indicator (fun x => u a x) =ᵐ[volume] fun x => u a x
    filter_upwards [hwhole] with x hx
    by_cases h : x ∈ L
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      exact (hx h).symm
  · intro a
    change Tendsto (fun N => (eLpNorm (fun x => compactOrdinaryJet (f N) a x - u a x) 2
      (volume : Measure X)).toReal) atTop (𝓝 0)
    simpa only [norm_from_Lp_rep (U _ a) (u a) _ (hU _ a)] using hn a
  · intro a
    change Tendsto (fun N => (eLpNorm (fun x => compactOrdinaryJet (f N) a x - u a x) 2 μ).toReal)
      atTop (𝓝 0)
    let b : ℝ := (hi ^ ((1 / (2 : ℝ≥0∞)).toReal)).toReal
    have hUpper (N : ℕ) :
        (eLpNorm (fun x => compactOrdinaryJet (f N) a x - u a x) 2 μ).toReal ≤ b * ‖U N a - u a‖ := by
      rw [eLpNorm_congr_ae ((haeq N a).filter_mono hac.ae_le), Lp.norm_def]
      exact bound_norm_toReal hhit hμ _ (Lp.memLp (U N a - u a))
    have ht : Tendsto (fun N => b * ‖U N a - u a‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (hn a)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => ENNReal.toReal_nonneg) hUpper

#print axioms originalNormalCompactMeasure_bounds
#print axioms compactOrdinaryJet
#print axioms compactOrdinaryJet_zero
#print axioms weightedStageJetDist
#print axioms originalNormalCompactWeakJets_exists
end KnotHolonomy.ContractRevision20261125.P003.P033OriginalNormalCompactWeakJets
