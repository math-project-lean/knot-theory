import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreAndEscapeHaveTheirActualRoundMass
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRadialCutsHaveTheirActualMovingWeakAnnuli

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal BoundedContinuousFunction

namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.WeakSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 6000000

/-- A finite restriction of the same measure, not a new density. -/
def actualPhysicalRestrict (m : FiniteMeasure E4) (S : Set E4) : FiniteMeasure E4 :=
  ⟨(m : Measure E4).restrict S, inferInstance⟩

/-- The unrescaled point atom with the recovered (possibly zero) mass. -/
def actualPhysicalPointAtom (x₀ : E4) (c : ℝ) : FiniteMeasure E4 :=
  ⟨ENNReal.ofReal c • Measure.dirac x₀, ⟨by
    simpa [Measure.smul_apply,smul_eq_mul] using
      (ENNReal.ofReal_lt_top : ENNReal.ofReal c < ⊤)⟩⟩

theorem actualPhysicalPointAtom_measure (x₀ : E4) (c : ℝ) :
    (actualPhysicalPointAtom x₀ c : Measure E4) = ENNReal.ofReal c • Measure.dirac x₀ := by
  rfl

def ExpectedCompactNativePhysicalWeakSelection : Prop :=
  ∀ (K : Set E4) (x₀ : E4) (m : ℕ → FiniteMeasure E4) (a : ℝ≥0),
    IsCompact K → x₀ ∈ K →
    (∀ n, (m n : Measure E4) Kᶜ = 0) →
    Tendsto (fun n => (m n).mass) atTop (𝓝 a) →
    ∃ (sel : ℕ → ℕ) (η : FiniteMeasure E4),
      StrictMono sel ∧ Tendsto (m ∘ sel) atTop (𝓝 η) ∧
      (η : Measure E4) Kᶜ = 0 ∧ η.mass = a

/-- The actual compact physical carrier supplies weak sequential compactness without
requiring a positive lower bound for the mass. The push back is the same native measure. -/
theorem actual_compact_native_physical_measures_select_their_weak_limit :
    ExpectedCompactNativePhysicalWeakSelection := by
  intro K x₀ m a hK hx₀ hSupp hMass
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := ⟨⟨x₀,hx₀⟩⟩
  let j : K → E4 := Subtype.val
  let mK n := (m n).comap j
  have hj : Continuous j := continuous_subtype_val
  have hjM : Measurable j := measurable_subtype_coe
  have hMap (n : ℕ) : (mK n).map j = m n := by
    apply Subtype.ext
    change Measure.map Subtype.val ((m n : Measure E4).comap Subtype.val) = (m n : Measure E4)
    rw [map_comap_subtype_coe hK.isClosed.measurableSet]
    have hKae : ∀ᵐ x ∂(m n : Measure E4), x ∈ K := by
      rw [ae_iff]
      exact hSupp n
    exact Measure.restrict_eq_self_of_ae_mem hKae
  have hM (n : ℕ) : (mK n).mass = (m n).mass := by
    apply ENNReal.coe_inj.mp
    rw [FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass,← hMap n,
      (mK n).map_apply' hjM.aemeasurable MeasurableSet.univ, preimage_univ]
  have hmK : Tendsto (fun n => (mK n).mass) atTop (𝓝 a) :=
    hMass.congr (fun n => (hM n).symm)
  obtain ⟨p,_,sel,hSel,hP⟩ := (isCompact_univ : IsCompact (univ : Set (ProbabilityMeasure K))).isSeqCompact
    (x := fun n => (mK n).normalize) (fun _ => mem_univ _)
  have hPF : Tendsto (fun n => (mK (sel n)).normalize.toFiniteMeasure) atTop
      (𝓝 p.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hP
  let ηK : FiniteMeasure K := a • p.toFiniteMeasure
  have hηK : Tendsto (mK ∘ sel) atTop (𝓝 ηK) :=
    ((hmK.comp hSel.tendsto_atTop).smul hPF).congr
      (fun n => (mK (sel n)).self_eq_mass_smul_normalize.symm)
  have hw : Tendsto (m ∘ sel) atTop (𝓝 (ηK.map j)) := by
    have hh := FiniteMeasure.tendsto_map_of_tendsto_of_continuous (mK ∘ sel) ηK hηK hj
    exact hh.congr (fun n => hMap (sel n))
  refine ⟨sel,ηK.map j,hSel,hw,?_,tendsto_nhds_unique hw.mass (hMass.comp hSel.tendsto_atTop)⟩
  rw [ηK.map_apply' hjM.aemeasurable hK.isClosed.measurableSet.compl]
  have he : j ⁻¹' Kᶜ = (∅ : Set K) := by
    ext x
    simp [j,x.property]
  rw [he,measure_empty]

def ExpectedActualShrinkingPhysicalCoreWeakPointAtom : Prop :=
  ∀ (m : ℕ → FiniteMeasure E4) (C : ℕ → Set E4) (x₀ : E4) (c : ℝ),
    (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, C n ⊆ Metric.ball x₀ r) →
    Tendsto (fun n => ((m n : Measure E4) (C n)).toReal) atTop (𝓝 c) →
    0 ≤ c ∧
    Tendsto (fun n => actualPhysicalRestrict (m n) (C n)) atTop
      (𝓝 (actualPhysicalPointAtom x₀ c)) ∧
    (∀ φ : BoundedContinuousFunction E4 ℝ,
      Tendsto (fun n => ∫ x in C n, φ x ∂(m n : Measure E4)) atTop (𝓝 (c * φ x₀)))

/-- Mass on shrinking original physical cores has the expected point-mass limit for
every bounded continuous physical test, not only the constant mass test. -/
theorem the_shrinking_actual_physical_cores_concentrate_every_bounded_continuous_test :
    ExpectedActualShrinkingPhysicalCoreWeakPointAtom := by
  intro m C x₀ c hShrink hMass
  have hc : 0 ≤ c := ge_of_tendsto hMass (Eventually.of_forall fun n => ENNReal.toReal_nonneg)
  have hTest (φ : BoundedContinuousFunction E4 ℝ) :
      Tendsto (fun n => ∫ x in C n, φ x ∂(m n : Measure E4)) atTop (𝓝 (c * φ x₀)) := by
    have hErr : Tendsto (fun n => ∫ x in C n, (φ x - φ x₀) ∂(m n : Measure E4)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hB : 0 < c + 1 := by linarith
      let d := ε / (c + 1)
      have hd : 0 < d := div_pos hε hB
      have hφ : ContinuousAt (fun x => φ x) x₀ := φ.continuous.continuousAt
      obtain ⟨r,hr,hOsc⟩ := Metric.continuousAt_iff.mp hφ d hd
      filter_upwards [hShrink r hr,hMass.eventually_lt_const (show c < c + 1 by linarith)]
        with n hn hnM
      rw [dist_zero_right]
      have hBound : ‖∫ x in C n, (φ x - φ x₀) ∂(m n : Measure E4)‖ ≤
          d * ((m n : Measure E4) (C n)).toReal :=
        norm_setIntegral_le_of_norm_le_const (μ := (m n : Measure E4)) (s := C n)
          (measure_lt_top (m n : Measure E4) _) (fun x hx => by
            have hh := hOsc (Metric.mem_ball.mp (hn hx))
            simpa only [Real.dist_eq,Real.norm_eq_abs] using hh.le)
      exact hBound.trans_lt (calc
        d * ((m n : Measure E4) (C n)).toReal < d * (c + 1) := mul_lt_mul_of_pos_left hnM hd
        _ = ε := div_mul_cancel₀ _ hB.ne')
    have hCt : Tendsto (fun n => φ x₀ * ((m n : Measure E4) (C n)).toReal) atTop
        (𝓝 (φ x₀ * c)) := tendsto_const_nhds.mul hMass
    have hh : Tendsto (fun n => ∫ x in C n, φ x ∂(m n : Measure E4)) atTop
        (𝓝 (0 + φ x₀ * c)) := by
      refine (hErr.add hCt).congr (fun n => ?_)
      have hi : Integrable (fun x => φ x) (m n : Measure E4) := φ.integrable _
      have hcst : Integrable (fun _ : E4 => φ x₀) (m n : Measure E4) := integrable_const _
      rw [integral_sub hi.integrableOn hcst.integrableOn, integral_const,
        MeasureTheory.measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] <;> ring
    simpa only [zero_add,mul_comm] using hh
  refine ⟨hc,FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 (fun φ => ?_),hTest⟩
  have ht := hTest φ
  change Tendsto (fun n => ∫ x, φ x ∂((m n : Measure E4).restrict (C n))) atTop
    (𝓝 (∫ x, φ x ∂(actualPhysicalPointAtom x₀ c : Measure E4)))
  rw [actualPhysicalPointAtom_measure,integral_smul_measure,integral_dirac]
  simpa only [ENNReal.toReal_ofReal hc,smul_eq_mul] using ht

def ExpectedActualNativePhysicalCoreAndResidualWeakSplit : Prop :=
  ∀ (K : Set E4) (x₀ : E4) (m : ℕ → FiniteMeasure E4) (C : ℕ → Set E4) (c escape : ℝ),
    IsCompact K → x₀ ∈ K →
    (∀ n, (m n : Measure E4) Kᶜ = 0) →
    (∀ n, MeasurableSet (C n)) →
    (∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, C n ⊆ Metric.ball x₀ r) →
    Tendsto (fun n => ((m n : Measure E4) (C n)).toReal) atTop (𝓝 c) →
    Tendsto (fun n => ((m n : Measure E4) (C n)ᶜ).toReal) atTop (𝓝 escape) →
    ∃ (sel : ℕ → ℕ) (μ η : FiniteMeasure E4),
      let atom := actualPhysicalPointAtom x₀ c
      StrictMono sel ∧ 0 ≤ c ∧ 0 ≤ escape ∧
      (μ : Measure E4) = (η : Measure E4) + (atom : Measure E4) ∧
      (atom : Measure E4) ≤ (μ : Measure E4) ∧
      (η : Measure E4) = (μ : Measure E4) - (atom : Measure E4) ∧
      (μ : Measure E4) Kᶜ = 0 ∧ (η : Measure E4) Kᶜ = 0 ∧
      ((η : Measure E4) univ).toReal = escape ∧
      Tendsto (m ∘ sel) atTop (𝓝 μ) ∧
      Tendsto (fun n => actualPhysicalRestrict (m (sel n)) (C (sel n))) atTop (𝓝 atom) ∧
      Tendsto (fun n => actualPhysicalRestrict (m (sel n)) (C (sel n))ᶜ) atTop (𝓝 η) ∧
      (∀ φ : BoundedContinuousFunction E4 ℝ,
        Tendsto (fun n => ∫ x in C (sel n), φ x ∂(m (sel n) : Measure E4))
          atTop (𝓝 (c * φ x₀)))

/-- Extract the original exterior component itself. Adding the point observation to this
positive limit identifies the whole physical limit and proves domination. -/
theorem the_same_native_shrinking_core_and_exterior_have_their_positive_weak_split :
    ExpectedActualNativePhysicalCoreAndResidualWeakSplit := by
  intro K x₀ m C c escape hK hx₀ hSupport hC hShrink hCore hEscape
  obtain ⟨hc,hCoreW,hCoreT⟩ :=
    the_shrinking_actual_physical_cores_concentrate_every_bounded_continuous_test m C x₀ c hShrink hCore
  have he : 0 ≤ escape :=
    ge_of_tendsto hEscape (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  let out := fun n => actualPhysicalRestrict (m n) (C n)ᶜ
  have hOutRead (n) : ((out n).mass : ℝ) = ((m n : Measure E4) (C n)ᶜ).toReal := by
    have hval : (out n : Measure E4) univ = (m n : Measure E4) (C n)ᶜ := by
      change ((m n : Measure E4).restrict (C n)ᶜ) univ = _
      rw [Measure.restrict_apply_univ]
    rw [← hval, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hOutMass : Tendsto (fun n => (out n).mass) atTop (𝓝 (Real.toNNReal escape)) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => ((out n).mass : ℝ)) atTop (𝓝 ((Real.toNNReal escape : ℝ≥0) : ℝ))
    simpa only [hOutRead,Real.coe_toNNReal _ he] using hEscape
  have hOutSupp (n) : (out n : Measure E4) Kᶜ = 0 := by
    have hLe : (out n : Measure E4) ≤ (m n : Measure E4) := Measure.restrict_le_self
    exact le_antisymm ((hLe (Kᶜ)).trans_eq (hSupport n)) bot_le
  obtain ⟨sel,η,hSel,hOutW,hηSupp,hηMass⟩ :=
    actual_compact_native_physical_measures_select_their_weak_limit K x₀ out
      (Real.toNNReal escape) hK hx₀ hOutSupp hOutMass
  let atom := actualPhysicalPointAtom x₀ c
  let μ : FiniteMeasure E4 := ⟨(η : Measure E4) + (atom : Measure E4),inferInstance⟩
  have hμ : (μ : Measure E4) = (η : Measure E4) + (atom : Measure E4) := rfl
  have hDom : (atom : Measure E4) ≤ (μ : Measure E4) := by
    refine Measure.le_iff.2 fun S _ => ?_
    rw [hμ,Measure.add_apply]
    exact le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ (η : Measure E4) S from bot_le)
  have hDiff : (η : Measure E4) = (μ : Measure E4) - (atom : Measure E4) := by
    ext S hS
    rw [Measure.sub_apply hS hDom,hμ,Measure.add_apply,
      ENNReal.add_sub_cancel_right (measure_ne_top (atom : Measure E4) S)]
  have hAtomSupp : (atom : Measure E4) Kᶜ = 0 := by
    change (actualPhysicalPointAtom x₀ c : Measure E4) Kᶜ = 0
    rw [actualPhysicalPointAtom_measure,Measure.smul_apply,Measure.dirac_apply' _ hK.isClosed.measurableSet.compl]
    simp [hx₀]
  have hμSupp : (μ : Measure E4) Kᶜ = 0 := by rw [hμ,Measure.add_apply,hηSupp,hAtomSupp,add_zero]
  have hηReal : ((η : Measure E4) univ).toReal = escape := by
    rw [← FiniteMeasure.ennreal_mass, hηMass,ENNReal.coe_toReal,Real.coe_toNNReal _ he]
  have hCoreSel : Tendsto (fun n => actualPhysicalRestrict (m (sel n)) (C (sel n))) atTop (𝓝 atom) :=
    hCoreW.comp hSel.tendsto_atTop
  have hWhole : Tendsto (m ∘ sel) atTop (𝓝 μ) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.2
    intro φ
    have hE := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hOutW φ
    have hZ := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hCoreSel φ
    rw [hμ,integral_add_measure (φ.integrable _) (φ.integrable _)]
    refine (hE.add hZ).congr (fun n => ?_)
    have hν : (m (sel n) : Measure E4) =
        (out (sel n) : Measure E4) + (actualPhysicalRestrict (m (sel n)) (C (sel n)) : Measure E4) := by
      change (m (sel n) : Measure E4) =
        (m (sel n) : Measure E4).restrict (C (sel n))ᶜ + (m (sel n) : Measure E4).restrict (C (sel n))
      rw [add_comm, Measure.restrict_add_restrict_compl (hC (sel n))]
    change (∫ x, φ x ∂(out (sel n) : Measure E4)) +
      (∫ x, φ x ∂(actualPhysicalRestrict (m (sel n)) (C (sel n)) : Measure E4)) =
      ∫ x, φ x ∂(m (sel n) : Measure E4)
    rw [hν,integral_add_measure (φ.integrable _) (φ.integrable _)]
  exact ⟨sel,μ,η,hSel,hc,he,hμ,hDom,hDiff,hμSupp,hηSupp,hηReal,hWhole,hCoreSel,hOutW,
    fun φ => (hCoreT φ).comp hSel.tendsto_atTop⟩

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.WeakSupport


open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal

namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.PlateauSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
open private e239_set_limit from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRadialCutsHaveTheirActualMovingWeakAnnuli

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 6500000

local instance nativeObservedFiniteMeasureTopology :
    TopologicalSpace {μ : Measure E4 // IsFiniteMeasure μ} :=
  MeasureTheory.FiniteMeasure.instTopologicalSpace (Ω := E4)

def nativeCutoffObservation (q : ℕ → E4 → ℝ)
    (hI : ∀ n, Integrable (q n) (volume : Measure E4))
    (hP : ∀ n, 0 ≤ᵐ[(volume : Measure E4)] q n) : ℕ → FiniteMeasure E4 :=
  fun n => nativeFiniteDensity (q n) (hI n) (hP n)

private theorem native_cutoff_observation_setIntegral
    (q : ℕ → E4 → ℝ) (hI : ∀ n, Integrable (q n) (volume : Measure E4))
    (hP : ∀ n, 0 ≤ᵐ[(volume : Measure E4)] q n)
    (n : ℕ) (S : Set E4) (hS : MeasurableSet S) :
    ((nativeCutoffObservation q hI hP n : Measure E4) S).toReal = ∫ x in S, q n x := by
  rw [nativeCutoffObservation,nativeFiniteDensity_measure _ _ _ _ hS]
  exact ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (hP n)))

def ActualBoundaryNullNativePlateauReading (x₀ : E4) (U : Set E4)
    (raw q : ℕ → E4 → ℝ) (C : ℕ → Set E4)
    (μ η : FiniteMeasure E4) (c : ℝ) : Prop :=
  ∀ V : Set E4, IsOpen V → x₀ ∈ V → V ⊆ U → (μ : Measure E4) (frontier V) = 0 →
    (∀ᶠ n in atTop, C n ⊆ V ∧
      (∫ x in (C n)ᶜ, q n x) =
        (∫ x in V \ C n, raw n x) + (∫ x in Vᶜ, q n x)) ∧
    Tendsto (fun n => ∫ x in V \ C n, raw n x) atTop (𝓝 (((η : Measure E4) V).toReal)) ∧
    Tendsto (fun n => ∫ x in Vᶜ, q n x) atTop (𝓝 (((μ : Measure E4) Vᶜ).toReal)) ∧
    ((μ : Measure E4) V).toReal = c + ((η : Measure E4) V).toReal ∧
    (η : Measure E4) Vᶜ = (μ : Measure E4) Vᶜ

/-- Actual fixed boundary-null, unrescaled plateau splits the raw annulus from the
true, potentially global cutoff exterior. -/
theorem the_same_boundary_null_native_plateau_separates_its_actual_raw_annulus_and_cutoff_exterior
    (x₀ : E4) (U : Set E4) (raw q : ℕ → E4 → ℝ) (C : ℕ → Set E4)
    (μ η : FiniteMeasure E4) (c : ℝ)
    (hI : ∀ n, Integrable (q n) (volume : Measure E4))
    (hP : ∀ n, 0 ≤ᵐ[(volume : Measure E4)] q n)
    (hRaw : ∀ n ⦃x⦄, x ∈ U → q n x = raw n x)
    (hC : ∀ n, MeasurableSet (C n))
    (hShrink : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, C n ⊆ Metric.ball x₀ r)
    (hμ : (μ : Measure E4) = (η : Measure E4) + ENNReal.ofReal c • Measure.dirac x₀)
    (hc : 0 ≤ c)
    (hWhole : Tendsto (nativeCutoffObservation q hI hP) atTop (𝓝 μ))
    (hOut : Tendsto (fun n => (⟨(nativeCutoffObservation q hI hP n : Measure E4).restrict (C n)ᶜ,
        inferInstance⟩ : FiniteMeasure E4)) atTop (𝓝 η)) :
    ActualBoundaryNullNativePlateauReading x₀ U raw q C μ η c := by
  intro V hV hx₀ hVU hBdy
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  have hCore : ∀ᶠ n in atTop, C n ⊆ V :=
    (hShrink ε hε).mono fun _ hn => hn.trans hball
  have hηle : (η : Measure E4) ≤ (μ : Measure E4) := by
    refine Measure.le_iff.2 fun S _ => ?_
    rw [hμ,Measure.add_apply]
    exact le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ (ENNReal.ofReal c • Measure.dirac x₀ : Measure E4) S from bot_le)
  have hηbd : (η : Measure E4) (frontier V) = 0 :=
    le_antisymm ((hηle _).trans_eq hBdy) bot_le
  have hEq n : (∫ x in V \ C n, q n x) = ∫ x in V \ C n, raw n x :=
    setIntegral_congr_fun (hV.measurableSet.diff (hC n)) (fun x hx => hRaw n (hVU hx.1))
  have hLocal : ∀ n, (((nativeCutoffObservation q hI hP n : Measure E4).restrict (C n)ᶜ) V).toReal =
       ∫ x in V \ C n, raw n x := by
    intro n
    rw [Measure.restrict_apply hV.measurableSet,← hEq n]
    exact native_cutoff_observation_setIntegral q hI hP n _ (hV.measurableSet.diff (hC n))
  have hA := ((ENNReal.continuousAt_toReal (measure_ne_top (η : Measure E4) V)).tendsto.comp
    (e239_set_limit hOut V hηbd)).congr hLocal
  have hVComp : (μ : Measure E4) (frontier Vᶜ) = 0 := by simpa only [frontier_compl] using hBdy
  have hB := ((ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure E4) Vᶜ)).tendsto.comp
    (e239_set_limit hWhole Vᶜ hVComp)).congr
    (fun n => native_cutoff_observation_setIntegral q hI hP n Vᶜ hV.measurableSet.compl)
  have hSplit : ∀ᶠ n in atTop, C n ⊆ V ∧
      (∫ x in (C n)ᶜ, q n x) =
        (∫ x in V \ C n, raw n x) + (∫ x in Vᶜ, q n x) := by
    filter_upwards [hCore] with n hn
    refine ⟨hn,?_⟩
    have hSet : (C n)ᶜ = (V \ C n) ∪ Vᶜ := by
      ext x
      by_cases hx : x ∈ V
      · simp [hx]
      · have hxc : x ∉ C n := fun hxC => hx (hn hxC)
        simp [hx,hxc]
    have hd : Disjoint (V \ C n) Vᶜ := Set.disjoint_left.2 (fun _ hy hz => hz hy.1)
    rw [hSet,setIntegral_union hd hV.measurableSet.compl
      (hI n).integrableOn (hI n).integrableOn,hEq n]
  have hMassV : (μ : Measure E4) V = (η : Measure E4) V + ENNReal.ofReal c := by
    rw [hμ,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ hV.measurableSet]
    simp [hx₀]
  have hMassVReal : ((μ : Measure E4) V).toReal = c + ((η : Measure E4) V).toReal := by
    rw [hMassV,ENNReal.toReal_add (measure_ne_top (η : Measure E4) V) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc,add_comm]
  have hComp : (η : Measure E4) Vᶜ = (μ : Measure E4) Vᶜ := by
    rw [hμ,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ hV.measurableSet.compl]
    simp [hx₀]
  exact ⟨hSplit,hA,hB,hMassVReal,hComp⟩

private theorem physical_bad_radii_are_countable (x₀ : E4) (μ : FiniteMeasure E4) :
    {r : ℝ | 0 < (μ : Measure E4) (Metric.sphere x₀ r)}.Countable := by
  let B := fun r : ℝ => Metric.sphere x₀ r
  have hm (r : ℝ) : MeasurableSet (B r) := Metric.isClosed_sphere.measurableSet
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro r s hrs
    refine Set.disjoint_left.2 ?_
    intro x hx₁ hx₂
    exact hrs ((Metric.mem_sphere.mp hx₁).symm.trans (Metric.mem_sphere.mp hx₂))
  exact (μ : Measure E4).countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top
    hm hd (measure_ne_top (μ : Measure E4) _)

private theorem physical_positive_boundary_null_radii (μ : FiniteMeasure E4)
    (x₀ : E4) (d : ℝ) (hd : 0 < d) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ j, 0 < r j ∧ r j < d) ∧ (∀ j, (μ : Measure E4) (frontier (Metric.ball x₀ (r j))) = 0) := by
  let b : ℕ → ℝ := fun j => d * (1/2 : ℝ)^j
  have hPos (j : ℕ) : 0 < b j := mul_pos hd (by positivity)
  have hStep (j : ℕ) : b (j+1) < b j := by
    rw [show b (j+1) = b j * (1/2 : ℝ) by simp only [b,pow_succ,mul_assoc]]
    linarith [hPos j]
  have hAnti : StrictAnti b := strictAnti_nat_of_succ_lt hStep
  have hBig (j : ℕ) : b j ≤ d := by simpa [b] using hAnti.antitone (Nat.zero_le j)
  let bad := {r : ℝ | 0 < (μ : Measure E4) (Metric.sphere x₀ r)}
  have hBad : bad.Countable := physical_bad_radii_are_countable x₀ μ
  have hPick (j : ℕ) : ∃ r ∈ Ioo (b (j+1)) (b j), r ∉ bad := by
    by_contra! h
    have hz : (volume : Measure ℝ) (Ioo (b (j+1)) (b j)) = 0 :=
      (hBad.mono (fun r hr => h r hr)).measure_zero _
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
    linarith [hStep j]
  choose r hr hGood using hPick
  have hRP (j : ℕ) : 0 < r j := (hPos (j+1)).trans (hr j).1
  have hB0 : Tendsto b atTop (𝓝 0) := by
    have ht : Tendsto (fun j : ℕ => (1/2 : ℝ)^j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [b] using ht.const_mul d
  refine ⟨r,strictAnti_nat_of_succ_lt (fun j => (hr (j+1)).2.trans (hr j).1),?_,
    fun j => ⟨hRP j,(hr j).2.trans_le (hBig j)⟩,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hB0.eventually_lt_const hε] with j hj
    rw [Real.dist_eq,sub_zero,abs_of_pos (hRP j)]
    exact (hr j).2.trans hj
  · intro j
    have hz : (μ : Measure E4) (Metric.sphere x₀ (r j)) = 0 :=
      le_antisymm (le_of_not_gt (hGood j)) bot_le
    exact measure_mono_null Metric.frontier_ball_subset_sphere hz

def ActualNestedNativeRawAnnulusAndExterior
    (x₀ : E4) (U : Set E4) (raw q : ℕ → E4 → ℝ) (C : ℕ → Set E4)
    (μ η : FiniteMeasure E4) : Prop :=
  ∃ (r : ℕ → ℝ) (sel : ℕ → ℕ),
    let V := fun j => Metric.ball x₀ (r j)
    StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧ StrictMono sel ∧
    (∀ j, 0 < r j ∧ V j ⊆ U ∧ (μ : Measure E4) (frontier (V j)) = 0 ∧ C (sel j) ⊆ V j) ∧
    Tendsto (fun j => ∫ x in V j \ C (sel j), raw (sel j) x)
      atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) ∧
    Tendsto (fun j => ∫ x in (V j)ᶜ, q (sel j) x)
      atTop (𝓝 (((η : Measure E4) ({x₀} : Set E4)ᶜ).toReal))

/-- The second selector is common to the original raw annulus and actual global
cutoff complement. The residual atom at the physical point remains nonnegative
and is not asserted to vanish. -/
theorem one_nested_native_physical_plateau_diagonal_recovers_residual_atom_and_far_mass
    (x₀ : E4) (U : Set E4) (raw q : ℕ → E4 → ℝ) (C : ℕ → Set E4)
    (μ η : FiniteMeasure E4) (c : ℝ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hRead : ActualBoundaryNullNativePlateauReading x₀ U raw q C μ η c) :
    ActualNestedNativeRawAnnulusAndExterior x₀ U raw q C μ η := by
  obtain ⟨d,hd,hBall⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r,hAnti,hR0,hRP,hRNull⟩ := physical_positive_boundary_null_radii μ x₀ d hd
  let V := fun j => Metric.ball x₀ (r j)
  have hVU (j) : V j ⊆ U := (Metric.ball_subset_ball (hRP j).2.le).trans hBall
  have hFixed (j) := hRead (V j) Metric.isOpen_ball (Metric.mem_ball_self (hRP j).1) (hVU j) (hRNull j)
  have hVAnti : Antitone V := fun _ _ h => Metric.ball_subset_ball (hAnti.antitone h)
  have hVInt : (⋂ j, V j) = ({x₀} : Set E4) := by
    ext x
    constructor
    · intro hx
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      obtain ⟨j,hj⟩ := (hR0.eventually_lt_const (dist_pos.mpr hne)).exists
      exact (lt_asymm (Metric.mem_ball.mp (Set.mem_iInter.mp hx j))) hj
    · rintro rfl
      exact Set.mem_iInter.mpr (fun j => Metric.mem_ball_self (hRP j).1)
  have hEta : Tendsto (fun j => (η : Measure E4) (V j)) atTop
      (𝓝 ((η : Measure E4) {x₀})) := by
    rw [← hVInt]
    exact tendsto_measure_iInter_atTop (fun _ => Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      hVAnti ⟨0,measure_ne_top (η : Measure E4) _⟩
  have hEtaReal : Tendsto (fun j => ((η : Measure E4) (V j)).toReal) atTop
      (𝓝 (((η : Measure E4) {x₀}).toReal)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top (η : Measure E4) _)).tendsto.comp hEta
  have hRealCompl (S : Set E4) (hS : MeasurableSet S) :
      ((η : Measure E4) Sᶜ).toReal = ((η : Measure E4) univ).toReal - ((η : Measure E4) S).toReal := by
    have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := (η : Measure E4)) hS)
    rw [ENNReal.toReal_add (measure_ne_top (η : Measure E4) _) (measure_ne_top (η : Measure E4) _)] at h
    linarith
  have hEtaComp : Tendsto (fun j => ((η : Measure E4) (V j)ᶜ).toReal) atTop
      (𝓝 (((η : Measure E4) ({x₀} : Set E4)ᶜ).toReal)) := by
    rw [hRealCompl _ (measurableSet_singleton x₀)]
    exact (tendsto_const_nhds.sub hEtaReal).congr
      (fun j => (hRealCompl _ Metric.isOpen_ball.measurableSet).symm)
  let tol : ℕ → ℝ := fun j => (1/2 : ℝ)^j
  have hTol : Tendsto tol atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hTolPos (j : ℕ) : 0 < tol j := by dsimp [tol]; positivity
  let A := fun j n => ∫ x in V j \ C n, raw n x
  let B := fun j n => ∫ x in (V j)ᶜ, q n x
  obtain ⟨N,hN⟩ : ∃ N : ℕ → ℕ, ∀ j n, N j ≤ n →
      C n ⊆ V j ∧ dist (A j n) ((η : Measure E4) (V j)).toReal < tol j ∧
        dist (B j n) ((η : Measure E4) (V j)ᶜ).toReal < tol j := by
    have hs (j : ℕ) : ∀ᶠ n in atTop, C n ⊆ V j ∧
        dist (A j n) ((η : Measure E4) (V j)).toReal < tol j ∧
        dist (B j n) ((η : Measure E4) (V j)ᶜ).toReal < tol j := by
      obtain ⟨hC,hA,hB,_,hExt⟩ := hFixed j
      rw [← hExt] at hB
      filter_upwards [hC,Metric.tendsto_nhds.mp hA (tol j) (hTolPos j),
        Metric.tendsto_nhds.mp hB (tol j) (hTolPos j)] with n hh ha hb
      exact ⟨hh.1,ha,hb⟩
    choose N hN using fun j => eventually_atTop.1 (hs j)
    exact ⟨N,hN⟩
  let sel : ℕ → ℕ := Nat.rec (N 0) (fun j k => max (k+1) (N (j+1)))
  have hSel (j) : N j ≤ sel j := by cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hSelM : StrictMono sel :=
    strictMono_nat_of_lt_succ (fun j => (Nat.lt_succ_self _).trans_le (le_max_left _ _))
  refine ⟨r,sel,hAnti,hR0,hSelM,
    fun j => ⟨(hRP j).1,hVU j,hRNull j,(hN j _ (hSel j)).1⟩,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hTol.eventually_lt_const (half_pos hε),
      Metric.tendsto_nhds.mp hEtaReal (ε/2) (half_pos hε)] with j hj ha
    exact (dist_triangle _ (((η : Measure E4) (V j)).toReal) _).trans_lt
      (by linarith [(hN j _ (hSel j)).2.1])
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hTol.eventually_lt_const (half_pos hε),
      Metric.tendsto_nhds.mp hEtaComp (ε/2) (half_pos hε)] with j hj ha
    exact (dist_triangle _ (((η : Measure E4) (V j)ᶜ).toReal) _).trans_lt
      (by linarith [(hN j _ (hSel j)).2.2])


def ExpectedFixedOriginalBoundaryNullPhysicalPlateau : Prop :=
  ∀ (x₀ : E4) (U : Set E4) (raw q : ℕ → E4 → ℝ) (C : ℕ → Set E4)
    (μ η : FiniteMeasure E4) (c : ℝ)
    (hI : ∀ n, Integrable (q n) (volume : Measure E4))
    (hP : ∀ n, 0 ≤ᵐ[(volume : Measure E4)] q n)
    (hRaw : ∀ n ⦃x⦄, x ∈ U → q n x = raw n x)
    (hC : ∀ n, MeasurableSet (C n))
    (hShrink : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, C n ⊆ Metric.ball x₀ r)
    (hμ : (μ : Measure E4) = (η : Measure E4) + ENNReal.ofReal c • Measure.dirac x₀)
    (hc : 0 ≤ c)
    (hWhole : Tendsto (nativeCutoffObservation q hI hP) atTop (𝓝 μ))
    (hOut : Tendsto (fun n => (⟨(nativeCutoffObservation q hI hP n : Measure E4).restrict (C n)ᶜ,
        inferInstance⟩ : FiniteMeasure E4)) atTop (𝓝 η)),
    ActualBoundaryNullNativePlateauReading x₀ U raw q C μ η c

def ExpectedOneSharedNestedOriginalPhysicalPlateau : Prop :=
  ∀ (x₀ : E4) (U : Set E4) (raw q : ℕ → E4 → ℝ) (C : ℕ → Set E4)
    (μ η : FiniteMeasure E4) (c : ℝ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hRead : ActualBoundaryNullNativePlateauReading x₀ U raw q C μ η c),
    ActualNestedNativeRawAnnulusAndExterior x₀ U raw q C μ η

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.PlateauSupport


open Set Filter Topology MeasureTheory Manifold Bundle KnotHolonomy.FullContracts20261013
open scoped Classical BigOperators ENNReal NNReal Manifold ContDiff BoundedContinuousFunction
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreAndEscapeHaveTheirActualRoundMass
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.WeakSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.PlateauSupport
universe v
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity the_actual_native_curvature_cutoff_keeps_its_own_energy)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass
  (the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction originalDeckRows originalStrictSector)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open private spatialRotationIso finiteDeckCircle from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry (S4 chartZero)
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport


def ActualOriginalUnrescaledCutoffWeakDefect (K U : Set E4) (x₀ : E4)
    (raw cutoff : ℕ → E4 → ℝ) (C : ℕ → Set E4) (c escape : ℝ) : Prop :=
  ∃ (m : ℕ → FiniteMeasure E4) (sel : ℕ → ℕ) (μ η : FiniteMeasure E4),
    let atom := ENNReal.ofReal c • Measure.dirac x₀
    (∀ n, (m n : Measure E4) =
      (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (cutoff n x))) ∧
    StrictMono sel ∧ 0 ≤ c ∧ 0 ≤ escape ∧
    (μ : Measure E4) = (η : Measure E4) + atom ∧
    atom ≤ (μ : Measure E4) ∧ (η : Measure E4) = (μ : Measure E4) - atom ∧
    (μ : Measure E4) Kᶜ = 0 ∧ (η : Measure E4) Kᶜ = 0 ∧
    ((η : Measure E4) univ).toReal = escape ∧ ((μ : Measure E4) univ).toReal = c + escape ∧
    Tendsto (m ∘ sel) atTop (𝓝 μ) ∧
    Tendsto (fun n => actualPhysicalRestrict (m (sel n)) (C (sel n))) atTop
      (𝓝 (actualPhysicalPointAtom x₀ c)) ∧
    Tendsto (fun n => actualPhysicalRestrict (m (sel n)) (C (sel n))ᶜ) atTop (𝓝 η) ∧
    (∀ φ : BoundedContinuousFunction E4 ℝ,
      Tendsto (fun n =>
        ∫ x, φ x ∂(((volume : Measure E4).withDensity
          (fun x => ENNReal.ofReal (raw (sel n) x))).restrict (C (sel n))))
          atTop (𝓝 (c * φ x₀))) ∧
    ActualBoundaryNullNativePlateauReading x₀ U (raw ∘ sel) (cutoff ∘ sel) (C ∘ sel) μ η c ∧
    ActualNestedNativeRawAnnulusAndExterior x₀ U (raw ∘ sel) (cutoff ∘ sel) (C ∘ sel) μ η

private theorem the_actual_original_cutoff_on_the_returned_core_has_its_unrescaled_weak_defect
    (K U : Set E4) (x₀ : E4) (raw cutoff : ℕ → E4 → ℝ)
    (center : ℕ → E4) (radius : ℕ → ℝ) (c escape : ℝ)
    (hK : IsCompact K) (hU : IsOpen U) (hxU : x₀ ∈ U) (hUK : U ⊆ K)
    (hI : ∀ n, Integrable (cutoff n) (volume : Measure E4))
    (hPos : ∀ n, 0 ≤ᵐ[(volume : Measure E4)] cutoff n)
    (hZero : ∀ n ⦃x⦄, x ∉ K → cutoff n x = 0)
    (hRaw : ∀ n ⦃x⦄, x ∈ U → cutoff n x = raw n x)
    (hCenter : Tendsto center atTop (𝓝 x₀)) (hSmall : Tendsto radius atTop (𝓝 0))
    (hInside : ∀ n, Metric.closedBall (center n) (radius n) ⊆ U)
    (hCore : Tendsto (fun n => ∫ x in Metric.closedBall (center n) (radius n), raw n x)
      atTop (𝓝 c))
    (hEscape : Tendsto (fun n => ∫ x in (Metric.closedBall (center n) (radius n))ᶜ, cutoff n x)
      atTop (𝓝 escape)) :
    ActualOriginalUnrescaledCutoffWeakDefect K U x₀ raw cutoff
      (fun n => Metric.closedBall (center n) (radius n)) c escape := by
  let C := fun n => Metric.closedBall (center n) (radius n)
  let m := nativeCutoffObservation cutoff hI hPos
  have hC (n : ℕ) : MeasurableSet (C n) := Metric.isClosed_closedBall.measurableSet
  have hDen (n : ℕ) : (m n : Measure E4) =
      (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (cutoff n x)) := rfl
  have hSupp (n : ℕ) : (m n : Measure E4) Kᶜ = 0 := by
    rw [hDen n,withDensity_apply _ hK.isClosed.measurableSet.compl]
    calc
      _ = ∫⁻ x in Kᶜ, 0 ∂(volume : Measure E4) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hK.isClosed.measurableSet.compl] with x hx
        rw [hZero n hx,ENNReal.ofReal_zero]
      _ = 0 := by simp
  have hShr (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop, C n ⊆ Metric.ball x₀ d := by
    filter_upwards [Metric.tendsto_nhds.mp hCenter (d/2) (half_pos hd),
      hSmall.eventually_lt_const (half_pos hd)] with n hn hrad
    intro y hy
    apply Metric.mem_ball.mpr
    have hcn : dist y (center n) ≤ radius n := Metric.mem_closedBall.mp hy
    exact (dist_triangle y (center n) x₀).trans_lt (by linarith)
  have hMass (n : ℕ) (W : Set E4) (hW : MeasurableSet W) :
      ((m n : Measure E4) W).toReal = ∫ x in W, cutoff n x := by
    change ((nativeFiniteDensity (cutoff n) (hI n) (hPos n) : Measure E4) W).toReal = _
    rw [nativeFiniteDensity_measure _ _ _ _ hW]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae (hPos n)))
  have hCReal : Tendsto (fun n => ((m n : Measure E4) (C n)).toReal) atTop (𝓝 c) := by
    refine hCore.congr (fun n => ?_)
    rw [hMass n (C n) (hC n)]
    exact setIntegral_congr_fun (hC n) (fun x hx => (hRaw n (hInside n hx)).symm)
  have hEReal : Tendsto (fun n => ((m n : Measure E4) (C n)ᶜ).toReal) atTop (𝓝 escape) :=
    hEscape.congr (fun n => (hMass n _ (hC n).compl).symm)
  obtain ⟨s,μ,η,hs,hc,he,hSum,hDom,hDiff,hμK,hηK,hηMass,hWhole,hPoint,hOut,hTests⟩ :=
    the_same_native_shrinking_core_and_exterior_have_their_positive_weak_split K x₀ m C c escape
      hK (hUK hxU) hSupp hC hShr hCReal hEReal
  rw [actualPhysicalPointAtom_measure] at hSum hDom hDiff
  have hμMass : ((μ : Measure E4) univ).toReal = c + escape := by
    have ha : (ENNReal.ofReal c • Measure.dirac x₀ : Measure E4) univ = ENNReal.ofReal c := by
      simp [Measure.smul_apply, smul_eq_mul]
    rw [hSum,Measure.add_apply,ha,ENNReal.toReal_add (measure_ne_top (η : Measure E4) _) ENNReal.ofReal_ne_top,
      hηMass,ENNReal.toReal_ofReal hc,add_comm]
  have hcRaw (n : ℕ) : (m n : Measure E4).restrict (C n) =
      ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (raw n x))).restrict (C n) := by
    ext W hW
    rw [Measure.restrict_apply hW,Measure.restrict_apply hW,hDen n,
      withDensity_apply _ (hW.inter (hC n)),withDensity_apply _ (hW.inter (hC n))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) (hW.inter (hC n))] with x hx
    rw [hRaw n (hInside n hx.2)]
  have hBdy :=
    the_same_boundary_null_native_plateau_separates_its_actual_raw_annulus_and_cutoff_exterior
      x₀ U (raw ∘ s) (cutoff ∘ s) (C ∘ s) μ η c
      (fun n => hI (s n)) (fun n => hPos (s n)) (fun n => hRaw (s n)) (fun n => hC (s n))
      (fun d hd => hs.tendsto_atTop.eventually (hShr d hd)) hSum hc hWhole hOut
  have hNested := one_nested_native_physical_plateau_diagonal_recovers_residual_atom_and_far_mass
    x₀ U (raw ∘ s) (cutoff ∘ s) (C ∘ s) μ η c hU hxU hBdy
  refine ⟨m,s,μ,η,hDen,hs,hc,he,hSum,hDom,hDiff,hμK,hηK,hηMass,hμMass,hWhole,hPoint,hOut,?_,hBdy,hNested⟩
  intro φ
  exact (hTests φ).congr (fun n => congrArg (fun ζ : Measure E4 => ∫ x, φ x ∂ζ) (hcRaw (s n)))

/-- Core and exterior energy of one original captured representative. All fields
are read from the same diagonal of the given jointly compactified weak pair
and the already chosen physical positive-atom windows. -/
def NativeMatchedCoreAndExteriorRecoveryWithUnrescaledDefect
    (roundEnergy : ℝ) (x₀ : E4) (K U : Set E4)
    (raw cutoff : ℕ → E4 → ℝ)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4) (P : Finset E4) (ι : ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  let T := fun n (x : E4) => z n + r n • x
  let T₀ := fun x : E4 => z₀ + r₀ • x
  let ψ₀ := fun n (x : E4) => c₀ n + s₀ n • x
  let ψ₁ := fun n (x : E4) => c₁ n + s₁ n • x
  let atomNew := ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal
  let atomOld := ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal
  let escape := ((S₁ : Measure S4) {omittedRoundPoint}).toReal
  let full := ((S₁ : Measure S4) univ).toReal
  ∃ Tbar : S4 ≃ₜ S4,
    (∀ x, Tbar (chartZero x) = chartZero (T₀ x)) ∧
    Tbar omittedRoundPoint = omittedRoundPoint ∧
    Measure.map Tbar (S₁ : Measure S4) = (S₀ : Measure S4) ∧
    ((S₀ : Measure S4) {omittedRoundPoint} = (S₁ : Measure S4) {omittedRoundPoint}) ∧
    (∀ p, p ∈ P.image T₀ ↔ 0 < (L₀ : Measure E4) {p}) ∧
    atomOld = atomNew ∧
    ((L₀ : Measure E4) univ).toReal = roundEnergy + atomOld ∧
    ((L₁ : Measure E4) univ).toReal = roundEnergy + atomNew ∧
    ((S₀ : Measure S4) univ).toReal = roundEnergy + atomOld + escape ∧
    full = roundEnergy + atomNew + escape ∧
    ∃ (R : ℕ → ℝ) (sel : ℕ → ℕ),
      let a := fun k => κ (ι (sel k))
      let newMask := fun k => Metric.closedBall (0 : E4) (R k)
      let oldMask := fun k => T (a k) '' newMask k
      let radius := fun k => s₁ (a k) * R k
      let phys := fun k => Metric.closedBall (c₁ (a k)) (radius k)
      let atomBase := fun k => ⋃ p ∈ P,
        Metric.closedBall (c₁ (a k) + s₁ (a k) • p) (s₁ (a k) * d (sel k))
      StrictMono R ∧ Tendsto R atTop atTop ∧ StrictMono sel ∧
      (∀ k, 0 < R k ∧ (L₁ : Measure E4) (Metric.sphere (0 : E4) (R k)) = 0 ∧
        (L₀ : Measure E4) (T₀ '' Metric.sphere (0 : E4) (R k)) = 0) ∧
      (∀ k, 0 < radius k ∧ phys k ⊆ U ∧ atomBase k ⊆ phys k) ∧
      Tendsto radius atTop (𝓝 0) ∧ Tendsto (fun k => c₁ (a k)) atTop (𝓝 x₀) ∧
      (∀ k,
        ψ₁ (a k) '' newMask k = phys k ∧ ψ₀ (a k) '' oldMask k = phys k ∧
        ψ₁ (a k) '' (newMask k)ᶜ = (phys k)ᶜ ∧
        ψ₀ (a k) '' (oldMask k)ᶜ = (phys k)ᶜ ∧
        (m₀ (a k) : Measure E4) (oldMask k) = (m₁ (a k) : Measure E4) (newMask k) ∧
        (m₀ (a k) : Measure E4) (oldMask k)ᶜ = (m₁ (a k) : Measure E4) (newMask k)ᶜ ∧
        ((m₁ (a k) : Measure E4) (newMask k)).toReal = ∫ x in phys k, raw (a k) x ∧
        ((m₁ (a k) : Measure E4) (newMask k)ᶜ).toReal = ∫ x in (phys k)ᶜ, cutoff (a k) x) ∧
      Tendsto (fun k => ∫ x in phys k, raw (a k) x) atTop (𝓝 (roundEnergy + atomNew)) ∧
      Tendsto (fun k => ∫ x in (phys k)ᶜ, cutoff (a k) x) atTop (𝓝 escape) ∧
      Tendsto (fun k => ∫ x, cutoff (a k) x) atTop (𝓝 full) ∧
      ActualOriginalUnrescaledCutoffWeakDefect K U x₀ (raw ∘ a) (cutoff ∘ a) phys
        (roundEnergy + atomNew) escape

def NativeSaturatedAtomOrbitBudgetWithUnrescaledDefect
    (ν V' : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (K U : Set E4) (raw : ℕ → E4 → ℝ)
    (c : Fin V' → ℕ → E4) (s : ℕ → ℝ) (j₀ : Fin V')
    (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (roundEnergy : ℝ) (cutoff : ℕ → E4 → ℝ) (c₀ : ℕ → E4) (s₀ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4) : Prop :=
  let T₀ := fun p : E4 => z₀ + r₀ • p
  ∃ P : Finset E4,
    (∀ p : E4, p ∈ P ↔ 0 < (L₁ : Measure E4) {p}) ∧
    (∀ γ : DeckGroup ν, deck γ j₀ = j₀ → G γ '' (P : Set E4) = P) ∧
    (∀ p, p ∈ P → (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p}) ∧
    ∃ (ι : ℕ → ℕ) (d : ℕ → ℝ),
      let a := κ ∘ ι
      let packet := fun n (j : Fin V') =>
        ⋃ p ∈ P, Metric.closedBall (c j (a n) + s (a n) • G (move j) p) (s (a n) * d n)
      let basePacket := fun n =>
        ⋃ p ∈ P, Metric.closedBall (c j₀ (a n) + s (a n) • p) (s (a n) * d n)
      let Q := fun n => ⋃ γ : DeckGroup ν, G γ '' basePacket n
      let S := originalStrictSector ν G
      let total := ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal
      let totalOld := ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal
      StrictMono ι ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n => s (a n) * d n) atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ d n ≤ 1) ∧
      (∀ n j, packet n j = G (move j) '' basePacket n) ∧
      (∀ n, Q n = ⋃ j, packet n j) ∧
      (∀ n γ x, G γ x ∈ Q n ↔ x ∈ Q n) ∧
      (∀ᶠ n in atTop, Q n ⊆ U ∧ Pairwise (fun i j : Fin V' => Disjoint (packet n i) (packet n j))) ∧
      (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Q n ⊆ Metric.ball x₀ R) ∧
      (∀ n j, MeasurableSet (packet n j)) ∧
      (∀ᶠ n in atTop, ∀ j, (∫ y in packet n j, raw (a n) y) = ∫ y in basePacket n, raw (a n) y) ∧
      Tendsto (fun n => ∫ y in basePacket n, raw (a n) y) atTop (𝓝 total) ∧
      Tendsto (fun n => ∫ y in Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ) * total)) ∧
      Tendsto (fun n => ∫ y in S ∩ Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ) / (ν : ℝ) * total)) ∧
      totalOld = total ∧ (V' : ℝ) * total ≤ E ∧
      (V' : ℝ) / (ν : ℝ) * total ≤ E / (ν : ℝ) ∧
      NativeMatchedCoreAndExteriorRecoveryWithUnrescaledDefect roundEnergy x₀ K U raw cutoff c₀ (c j₀) s₀ s
        z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d

def SameOriginalB2820PacketWithItsUnrescaledDefect
    (ν V' : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (K U : Set E4) (roundEnergy : ℝ) (raw cutoff : ℕ → E4 → ℝ)
    (c₀ : ℕ → E4) (c : Fin V' → ℕ → E4) (s₀ s : ℕ → ℝ)
    (j₀ : Fin V') (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (u w : ℕ → E4 → ℝ) (fOld fNew : E4 → ℝ)
    (oldHoles newHoles : Finset E4) : Prop :=
  let T := fun n (p : E4) => z n + r n • p
  let T₀ := fun (p : E4) => z₀ + r₀ • p
  let diagDensity := fun (f : E4 → ℝ) => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (f x))
  ∃ (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
     (L₀ L₁ : FiniteMeasure E4),
    StrictMono κ ∧
    (∀ n, (m₀ n : Measure E4) = diagDensity (u n) ∧ (m₁ n : Measure E4) = diagDensity (w n)) ∧
    (∀ n, (m₀ n).mass = (m₁ n).mass ∧ (m₁ n).mass ≤ Real.toNNReal E) ∧
    Tendsto (fun n => (m₀ (κ n)).map chartZero) atTop (𝓝 S₀) ∧
    Tendsto (fun n => (m₁ (κ n)).map chartZero) atTop (𝓝 S₁) ∧
    S₀.mass = S₁.mass ∧ S₀.mass ≤ Real.toNNReal E ∧
    L₀ = nativeFiniteRead S₀ ∧ L₁ = nativeFiniteRead S₁ ∧
    ((S₀ : Measure S4) univ = (L₀ : Measure E4) univ + (S₀ : Measure S4) {omittedRoundPoint}) ∧
    ((S₁ : Measure S4) univ = (L₁ : Measure E4) univ + (S₁ : Measure S4) {omittedRoundPoint}) ∧
    NativeLocalMassBounds (m₀ ∘ κ) L₀ ∧ NativeLocalMassBounds (m₁ ∘ κ) L₁ ∧
    (L₀ : Measure E4) = diagDensity fOld + Measure.sum
      (fun p : (oldHoles : Set E4) => ((L₀ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (L₁ : Measure E4) = diagDensity fNew + Measure.sum
      (fun p : (newHoles : Set E4) => ((L₁ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (∀ p : E4, (0 < (L₁ : Measure E4) {p} ↔ 0 < (L₀ : Measure E4) {T₀ p}) ∧
      (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p} ∧
      (0 < (L₁ : Measure E4) {p} → p ∈ newHoles ∧ T₀ p ∈ oldHoles)) ∧
    (L₁ : Measure E4) = (L₀ : Measure E4).map (fun p => r₀⁻¹ • (p-z₀)) ∧
    NativePhysicalAtomWindows raw U c₀ (c j₀) s₀ s T T₀ m₀ m₁ L₀ L₁ κ ∧
    NativeSaturatedAtomOrbitBudgetWithUnrescaledDefect ν V' E x₀ G K U raw c s j₀ move deck
      roundEnergy cutoff c₀ s₀ z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁


def ExpectedOriginalB2823UnrescaledPhysicalWeakDefect : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4) (K₀ O U : Set E4)
    (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (sourceIndex : ℕ → ℕ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let density := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let D := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x-x₀)
    let Rot := fun k => (integerRotationEntry ν k : Matrix (Fin 4) (Fin 4) ℝ)
    0 < ν → 0 ≤ E → IsCompact K₀ → IsOpen O → IsOpen U → x₀ ∈ U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ k x, x ∈ U ∩ D k ⁻¹' U → ∀ i j : Fin 4,
      g (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4, Rot k i p * g x p q * Rot k j q) →
    (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
      ∑ j : Fin 4, Rot k j i • actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
    (∀ n, (∫ x in K₀, raw n x) ≤ E) →
    ∃ (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4)
      (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
      (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
      (deckIndex : DeckGroup ν → Fin L ≃ Fin L)
      (fOld : Fin N → E4 → ℝ) (qOld : Fin N → ℕ → E4 → ℝ)
      (moveOld : Fin L → DeckGroup ν),
      let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
      NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius bad ∧
      FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius physical rep upCenter upRadius deckIndex ∧
      OriginalSharpRowsOnThisFixedNativeLift.{v} ν E U raw density sourceIndex σ N L
        roundEnergy axis center radius bad physical rep upCenter upRadius deckIndex ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (otherEnergy : Fin M → ℝ) (otherAxis : Fin M → Bool)
        (otherCenter : Fin M → ℕ → E4) (otherRadius : Fin M → ℕ → ℝ) (otherBad : Fin M → Finset E4),
        NativePuncturedAtlasFamily.{v} density sourceIndex M τ otherEnergy otherAxis otherCenter otherRadius otherBad →
        ActualPuncturedAtlasOrbits ν x₀ M otherAxis otherCenter otherRadius → M ≤ N) ∧
      EveryFurtherOriginalCandidateHasCommonCapture.{v} ν L x₀ U raw density sourceIndex σ upCenter upRadius ∧
      (∀ i, NativeRoundPuncturedRead.{v} density sourceIndex σ (center i) (radius i)
         (roundEnergy i) (bad i) (fOld i) (qOld i)) ∧
      (∀ i : Fin L, deckIndex (moveOld i) (rep (physical i)) = i) ∧
      ∀ (ρ : ℕ → ℕ), StrictMono ρ →
        ∀ (eNew : ℝ) (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ) (newBad : Finset E4)
          (V' : ℕ) (newPhysical : Fin V' → Fin 1) (newRep : Fin 1 → Fin V')
          (newUpCenter : Fin V' → ℕ → E4) (newUpRadius : Fin V' → ℕ → ℝ)
          (newDeckIndex : DeckGroup ν → Fin V' ≃ Fin V'),
        NativePuncturedAtlasFamily.{v} density sourceIndex 1 (σ ∘ ρ)
          (fun _ => eNew) (fun _ => aNew) (fun _ => cNew) (fun _ => rNew) (fun _ => newBad) →
        FixedActualPuncturedOrbitLiftRows ν x₀ 1 V' (fun _ => aNew) (fun _ => cNew) (fun _ => rNew)
          newPhysical newRep newUpCenter newUpRadius newDeckIndex →
        ∃ (fNew : E4 → ℝ) (qNew : ℕ → E4 → ℝ) (moveNew : Fin V' → DeckGroup ν),
          NativeRoundPuncturedRead.{v} density sourceIndex (σ ∘ ρ) cNew rNew eNew newBad fNew qNew ∧
          (∀ j, newDeckIndex (moveNew j) (newRep (newPhysical j)) = j) ∧
          (∀ j : Fin V', ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ),
            let z := fun n => (upRadius i (ρ (τ n)))⁻¹ •
              (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
            let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
            let T := fun n (x : E4) => z n + r n • x
            let T₀ := fun (x : E4) => z₀ + r₀ • x
            let ψ₀ := fun n (x : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • x
            let ψ₁ := fun n (x : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • x
            let u := fun n x => (upRadius i (ρ (τ n)))^4 *
              density (sourceIndex (σ (ρ (τ n)))) (ψ₀ n x)
            let w := fun n x => (newUpRadius j (τ n))^4 *
              density (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x)
            let f := fun x => fOld (physical i) ((G (moveOld i)).symm x)
            let gNew := fun x => fNew ((G (moveNew j)).symm x)
            let oldHoles := (bad (physical i)).image (G (moveOld i))
            let newHoles := newBad.image (G (moveNew j))
            StrictMono τ ∧ 0 < r₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
            (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
                dist (T n x) (T₀ x) < ε) ∧
            (∀ n x, ψ₁ n x = ψ₀ n (T n x) ∧ w n x = (r n)^4 * u n (T n x)) ∧
            (∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
              ψ₁ n x ∈ U ∧ ψ₀ n (T n x) ∈ U ∧
              (newUpRadius j (τ n))^4 * raw (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x) =
                (r n)^4 * ((upRadius i (ρ (τ n)))^4 *
                  raw (sourceIndex (σ (ρ (τ n)))) (ψ₀ n (T n x)))) ∧
            OffFiniteNativeMassConvergence oldHoles u f ∧
            OffFiniteNativeMassConvergence newHoles w gNew ∧
            (∀ K : Set E4, IsCompact K → Disjoint K ((newHoles : Set E4) ∪ T₀ ⁻¹' (oldHoles : Set E4)) →
              (∫ x in K, gNew x) = ∫ y in T₀ '' K, f y) ∧
            gNew =ᵐ[(volume : Measure E4)] (fun x => r₀^4 * f (T₀ x)) ∧
            (∫ x, gNew x ∂(volume : Measure E4)) = (∫ y, f y ∂(volume : Measure E4)) ∧
            eNew = roundEnergy (physical i) ∧
            ActualOriginalCapturedAtomicDefect E (fun n => raw (sourceIndex (σ (ρ (τ n))))) U
              (fun n => upCenter i (ρ (τ n))) (fun n => newUpCenter j (τ n))
              (fun n => upRadius i (ρ (τ n))) (fun n => newUpRadius j (τ n))
              z r z₀ r₀ u w f gNew oldHoles newHoles) ∧
          let j := newRep 0
          ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ)
            (F : Fin V' ≃ {k : Fin L // physical k = physical i}),
            let z := fun n => (upRadius i (ρ (τ n)))⁻¹ •
              (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
            let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
            let ψ₀ := fun n (p : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • p
            let ψ₁ := fun n (p : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • p
            let stage := fun n => sourceIndex (σ (ρ (τ n)))
            let u := fun n p => (upRadius i (ρ (τ n)))^4 * density (stage n) (ψ₀ n p)
            let w := fun n p => (newUpRadius j (τ n))^4 * density (stage n) (ψ₁ n p)
            let f := fun p => fOld (physical i) ((G (moveOld i)).symm p)
            let gNew := fun p => fNew ((G (moveNew j)).symm p)
            let oldHoles := (bad (physical i)).image (G (moveOld i))
            let newHoles := newBad.image (G (moveNew j))
            StrictMono τ ∧ 0 < r₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
            (F j).1 = i ∧
            (∀ k γ, (F (newDeckIndex γ k)).1 = deckIndex γ (F k).1) ∧
            (∀ k, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C
              (upCenter (F k).1 (ρ (τ n))) (newUpCenter k (τ n))
              (upRadius (F k).1 (ρ (τ n))) (newUpRadius k (τ n))) ∧
            (∀ k h, (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C
              (upCenter h (ρ (τ n))) (newUpCenter k (τ n))
              (upRadius h (ρ (τ n))) (newUpRadius k (τ n))) → h = (F k).1) ∧
            V' = (if aNew then 1 else ν) ∧
            V' = (if axis (physical i) then 1 else ν) ∧
            (∀ k, Tendsto (fun n => newUpRadius k (τ n) / upRadius (F k).1 (ρ (τ n))) atTop (𝓝 r₀) ∧
              Tendsto (fun n => (upRadius (F k).1 (ρ (τ n)))⁻¹ •
                (newUpCenter k (τ n)-upCenter (F k).1 (ρ (τ n)))) atTop (𝓝 (G (moveNew k) z₀))) ∧
            eNew = roundEnergy (physical i) ∧
            SameOriginalB2820PacketWithItsUnrescaledDefect ν V' E x₀ G K₀ U eNew
              (raw ∘ stage) (density ∘ stage) (upCenter i ∘ ρ ∘ τ) (fun k => newUpCenter k ∘ τ)
              (upRadius i ∘ ρ ∘ τ) (newUpRadius j ∘ τ) j moveNew newDeckIndex
              z r z₀ r₀ u w f gNew oldHoles newHoles

private theorem the_same_original_returned_radius_has_its_actual_unrescaled_defect
    (M : ℝ) (x₀ : E4) (K U : Set E4) (raw cutoff : ℕ → E4 → ℝ)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4) (P : Finset E4) (ι : ℕ → ℕ) (d : ℕ → ℝ)
    (hK : IsCompact K) (hU : IsOpen U) (hxU : x₀ ∈ U) (hUK : U ⊆ K)
    (hI : ∀ n, Integrable (cutoff n) (volume : Measure E4))
    (hPos : ∀ n, 0 ≤ᵐ[(volume : Measure E4)] cutoff n)
    (hZero : ∀ n ⦃x⦄, x ∉ K → cutoff n x = 0)
    (hRaw : ∀ n ⦃x⦄, x ∈ U → cutoff n x = raw n x)
    (h : NativeMatchedCoreAndExteriorRecovery M x₀ U raw cutoff c₀ c₁ s₀ s₁ z r z₀ r₀
      m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d) :
    NativeMatchedCoreAndExteriorRecoveryWithUnrescaledDefect M x₀ K U raw cutoff c₀ c₁ s₀ s₁
      z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d := by
  obtain ⟨Tbar,hT,hTpo,hMap,hP,hPosOld,hSum,hCore₀,hCore₁,hFull₀,hFull₁,
    R,sel,hR,hRAtTop,hSel,hNull,hIn,hSmall,hCenter,hMasks,hRawCore,hEscape,hFull⟩ := h
  refine ⟨Tbar,hT,hTpo,hMap,hP,hPosOld,hSum,hCore₀,hCore₁,hFull₀,hFull₁,
    R,sel,hR,hRAtTop,hSel,hNull,hIn,hSmall,hCenter,hMasks,hRawCore,hEscape,hFull,?_⟩
  let a := fun k => κ (ι (sel k))
  exact the_actual_original_cutoff_on_the_returned_core_has_its_unrescaled_weak_defect
    K U x₀ (raw ∘ a) (cutoff ∘ a) (fun k => c₁ (a k)) (fun k => s₁ (a k) * R k)
    (M + ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal) ((S₁ : Measure S4) {omittedRoundPoint}).toReal
    hK hU hxU hUK (fun k => hI (a k)) (fun k => hPos (a k)) (fun k => hZero (a k))
    (fun k => hRaw (a k)) hCenter hSmall (fun k => (hIn k).2.1) hRawCore hEscape

set_option maxHeartbeats 22000000 in
theorem the_same_captured_unrescaled_physical_cutoff_has_its_actual_point_and_residual_weak_measures :
    ExpectedOriginalB2823UnrescaledPhysicalWeakDefect.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot
    hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  have main :=
    @the_same_captured_native_weak_pair_recovers_its_actual_round_core_and_escape.{v}
      ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex
      hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  obtain ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,hFurther⟩ := main
  have hCut n := the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
    hK (hUO.trans hOK) hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1
  refine ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,?_⟩
  intro ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep
    newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  obtain ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch,hAnchored⟩ :=
    hFurther ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep
      newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  refine ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch,?_⟩
  let j := newRep 0
  obtain ⟨i,τ,z₀,r₀,F,hτ,hR₀,hz,hr,hAnchor,hEquiv,hCmp,hUnique,hNV,hOV,hAll,hEnergy,hPair⟩ :=
    hAnchored
  refine ⟨i,τ,z₀,r₀,F,hτ,hR₀,hz,hr,hAnchor,hEquiv,hCmp,hUnique,hNV,hOV,hAll,hEnergy,?_⟩
  let stage := fun n => sourceIndex (σ (ρ (τ n)))
  let c₀ := upCenter i ∘ ρ ∘ τ
  let s₀ := upRadius i ∘ ρ ∘ τ
  let c₁ := newUpCenter j ∘ τ
  let s₁ := newUpRadius j ∘ τ
  obtain ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,hStage,hM,hWeak₀,hWeak₁,hS,hSBound,hRead₀,hRead₁,
    hPole₀,hPole₁,hLoc₀,hLoc₁,hDF₀,hDF₁,hAtoms,hMap,hWindows,hSector⟩ := hPair
  obtain ⟨P,hP,hPStable,hAtomSame,ι,d,hι,hd,hPhys,hSize,hImg,hUnion,hSat,hIn,
    hSmall,hWinMeas,hWinEd,hBaseLim,hUpLim,hSectorLim,hOldSum,hUB,hLB,hRec⟩ := hSector
  have extProof :=
    the_same_original_returned_radius_has_its_actual_unrescaled_defect
      eNew x₀ K₀ U (raw ∘ stage) (density ∘ stage)
      c₀ c₁ s₀ s₁ (fun n => (s₀ n)⁻¹ • (c₁ n-c₀ n)) (fun n => s₁ n / s₀ n) z₀ r₀
      m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d
      hK hU hx₀ (hUO.trans hOK)
      (fun n => (hCut (stage n)).2.1)
      (fun n => Eventually.of_forall (hCut (stage n)).2.2.1)
      (fun n => (hCut (stage n)).2.2.2.1) (fun n => (hCut (stage n)).2.2.2.2.1) hRec
  refine ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,hStage,hM,hWeak₀,hWeak₁,hS,hSBound,hRead₀,hRead₁,hPole₀,hPole₁,
    hLoc₀,hLoc₁,hDF₀,hDF₁,hAtoms,hMap,hWindows,?_⟩
  exact ⟨P,hP,hPStable,hAtomSame,ι,d,hι,hd,hPhys,hSize,hImg,hUnion,hSat,hIn,hSmall,hWinMeas,hWinEd,
    hBaseLim,hUpLim,hSectorLim,hOldSum,hUB,hLB,extProof⟩

end KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure
