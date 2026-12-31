import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseReadsItsActualAngularSquareAndMixedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalGraphCommutesWithItsActualTimeTranslation

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1325:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e5d6ffe2b4a7_B1325_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (δ : ℝ) (T0 Tt Ttt Tww B : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
       ∃ shift : ℝ → L ≃ₗᵢ[ℂ] L,
         (∀ (a : ℝ) (f : L), (fun t : ℝ => shift a f t) =ᵐ[dt] fun t => f (t + a)) ∧
         (∀ (a : ℝ) (f : L), (fun t : ℝ => (shift a).symm f t) =ᵐ[dt] fun t => f (t - a)) ∧
         (∀ f : L, shift 0 f = f) ∧
         (∀ (a c : ℝ) (f : L), shift a (shift c f) = shift (a + c) f) ∧
         (∀ (a : ℝ) (f : L),
           T0 (shift a f) = shift a (T0 f) ∧ Tt (shift a f) = shift a (Tt f) ∧
           Ttt (shift a f) = shift a (Ttt f) ∧ Tww (shift a f) = shift a (Tww f) ∧
           B (shift a f) = shift a (B f) ∧ Bo (shift a f) = shift a (Bo f)) ∧
         ∀ (a : ℝ) (A : Set ℝ), MeasurableSet A → ∀ f : L,
           eLpNorm (fun t : ℝ => shift a f t) 2 (dt.restrict A) =
             eLpNorm (fun t : ℝ => f t) 2 (dt.restrict ((fun t : ℝ => t + a) '' A))

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

open scoped FourierTransform SchwartzMap

private abbrev TimeLp (V : Type*) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 (volume : Measure ℝ)

private theorem time_add_measure (a : ℝ) :
    MeasurePreserving (fun t : ℝ => t + a) (volume : Measure ℝ) volume :=
  measurePreserving_add_right volume a

section TimeTranslation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private def timeTranslateₗᵢ (a : ℝ) : TimeLp V →ₗᵢ[ℂ] TimeLp V :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ => t + a) (time_add_measure a)

private theorem timeTranslateₗᵢ_ae (a : ℝ) (f : TimeLp V) :
    (fun t : ℝ => timeTranslateₗᵢ a f t) =ᵐ[(volume : Measure ℝ)] fun t => f (t+a) :=
  Lp.coeFn_compMeasurePreserving f (time_add_measure a)

private theorem timeTranslateₗᵢ_zero (f : TimeLp V) : timeTranslateₗᵢ 0 f = f := by
  apply Lp.ext
  filter_upwards [timeTranslateₗᵢ_ae 0 f] with t ht
  simpa only [add_zero] using ht

private theorem timeTranslateₗᵢ_add (a c : ℝ) (f : TimeLp V) :
    timeTranslateₗᵢ a (timeTranslateₗᵢ c f) = timeTranslateₗᵢ (a+c) f := by
  have hp := (time_add_measure a).quasiMeasurePreserving.ae (timeTranslateₗᵢ_ae c f)
  apply Lp.ext
  filter_upwards [timeTranslateₗᵢ_ae a (timeTranslateₗᵢ c f),hp,timeTranslateₗᵢ_ae (a+c) f]
    with t ht hp hsum
  exact ht.trans (hp.trans (by rw [hsum,add_assoc]))

private def timeTranslate (a : ℝ) : TimeLp V ≃ₗᵢ[ℂ] TimeLp V where
  toLinearEquiv := {
    (timeTranslateₗᵢ (V := V) a).toLinearMap with
    invFun := timeTranslateₗᵢ (-a)
    left_inv := fun f => by
      change timeTranslateₗᵢ (-a) (timeTranslateₗᵢ a f) = f
      rw [timeTranslateₗᵢ_add,neg_add_cancel,timeTranslateₗᵢ_zero]
    right_inv := fun f => by
      change timeTranslateₗᵢ a (timeTranslateₗᵢ (-a) f) = f
      rw [timeTranslateₗᵢ_add,add_neg_cancel,timeTranslateₗᵢ_zero] }
  norm_map' := (timeTranslateₗᵢ a).norm_map

private theorem timeTranslate_ae (a : ℝ) (f : TimeLp V) :
    (fun t : ℝ => timeTranslate a f t) =ᵐ[(volume : Measure ℝ)] fun t => f (t+a) :=
  timeTranslateₗᵢ_ae a f

private theorem timeTranslate_symm_ae (a : ℝ) (f : TimeLp V) :
    (fun t : ℝ => (timeTranslate a).symm f t) =ᵐ[(volume : Measure ℝ)] fun t => f (t-a) := by
  have h : timeTranslateₗᵢ (-a) f = (timeTranslate a).symm f := by
    apply (timeTranslate a).eq_symm_apply.mpr
    change timeTranslateₗᵢ a (timeTranslateₗᵢ (-a) f) = f
    rw [timeTranslateₗᵢ_add,add_neg_cancel,timeTranslateₗᵢ_zero]
  rw [← h]
  simpa only [sub_eq_add_neg] using timeTranslateₗᵢ_ae (-a) f

private theorem timeTranslate_restrict_norm (a : ℝ) (A : Set ℝ)
    (hA : MeasurableSet A) (f : TimeLp V) :
    eLpNorm (fun t : ℝ => timeTranslate a f t) 2 ((volume : Measure ℝ).restrict A) =
      eLpNorm (fun t : ℝ => f t) 2 ((volume : Measure ℝ).restrict ((fun t : ℝ => t+a) '' A)) := by
  let T := fun t : ℝ => t+a
  let dt := (volume : Measure ℝ)
  have hb : MeasurableEmbedding T := (Homeomorph.addRight a).toMeasurableEquiv.measurableEmbedding
  have ha : MeasurableSet (T '' A) := hb.measurableSet_image.mpr hA
  have hpre : T ⁻¹' (T '' A) = A := preimage_image_eq _ hb.injective
  have hmp : MeasurePreserving T (dt.restrict A) (dt.restrict (T '' A)) := by
    have hp := (time_add_measure a).restrict_preimage ha
    rw [hpre] at hp
    exact hp
  have hRep : (fun t : ℝ => timeTranslate a f t) =ᵐ[dt.restrict A] (fun t => f (T t)) :=
    (timeTranslate_ae a f).filter_mono
      (Measure.restrict_le_self : dt.restrict A ≤ dt).absolutelyContinuous.ae_le
  rw [eLpNorm_congr_ae hRep]
  exact eLpNorm_comp_measurePreserving
    ((Lp.aestronglyMeasurable f).mono_measure Measure.restrict_le_self) hmp

end TimeTranslation

run_cmd recordBoundary "LEBESGUE_PLUS_A_ISOMETRY_INVERSE_GROUP_AND_RESTRICTED_NORM"

private def translationPhase (a t : ℝ) : ℂ :=
  (Real.fourierChar (inner ℝ a t) : ℂ)

private theorem translationPhase_continuous (a : ℝ) : Continuous (translationPhase a) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))

private theorem translationPhase_norm (a t : ℝ) : ‖translationPhase a t‖ = 1 :=
  Circle.norm_coe _

private theorem phase_multiplier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : ℝ) :
    ∃ M : TimeLp V →L[ℂ] TimeLp V,
      ∀ f : TimeLp V, (fun t : ℝ => M f t) =ᵐ[(volume : Measure ℝ)]
        fun t => translationPhase a t • f t := by
  let dt := (volume : Measure ℝ)
  have hm := (translationPhase_continuous a).measurable.aestronglyMeasurable (μ := dt)
  have hp (f : TimeLp V) : MemLp (fun t : ℝ => translationPhase a t • f t) 2 dt :=
    (Lp.memLp f).of_le_mul (hm.smul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun t => by rw [norm_smul,translationPhase_norm])
  let M (f : TimeLp V) : TimeLp V := (hp f).toLp _
  have hM (f : TimeLp V) : (fun t : ℝ => M f t) =ᵐ[dt] fun t => translationPhase a t • f t :=
    (hp f).coeFn_toLp
  let L : TimeLp V →ₗ[ℂ] TimeLp V :=
    { toFun := M
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hM (f+g),hM f,hM g,Lp.coeFn_add f g,Lp.coeFn_add (M f) (M g)]
          with t hfg hf hg hleft hright
        change M (f+g) t = (M f + M g) t
        simp only [Pi.add_apply] at hleft hright
        rw [hfg,hright,hleft,smul_add,hf,hg]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hM (c • f),hM f,Lp.coeFn_smul c f,Lp.coeFn_smul c (M f)]
          with t hcf hf hleft hright
        change M (c • f) t = (c • M f) t
        simp only [Pi.smul_apply] at hleft hright
        rw [hcf,hright,hleft,hf,smul_comm] }
  have hNorm (f : TimeLp V) : ‖L f‖ ≤ 1 * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hM f] with t ht
    change ‖M f t‖ ≤ 1 * ‖f t‖
    rw [ht,norm_smul,translationPhase_norm]
  exact ⟨L.mkContinuous 1 hNorm,hM⟩

private theorem timeTranslate_fourier {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (a : ℝ) (f : TimeLp V) :
    (fun t : ℝ => Lp.fourierTransformₗᵢ ℝ V (timeTranslate a f) t) =ᵐ[(volume : Measure ℝ)]
      fun t => translationPhase a t • Lp.fourierTransformₗᵢ ℝ V f t := by
  let dt := (volume : Measure ℝ)
  let FT := Lp.fourierTransformₗᵢ ℝ V
  obtain ⟨M,hM⟩ := phase_multiplier (V := V) a
  have hEqual (g : TimeLp V) : FT (timeTranslate a g) = M (FT g) := by
    apply DenseRange.induction_on (p := fun g => FT (timeTranslate a g) = M (FT g))
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := V) (p := 2) (μ := dt)
        ENNReal.ofNat_ne_top) g
    · exact isClosed_eq (FT.continuous.comp (timeTranslate a).continuous)
        (M.continuous.comp FT.continuous)
    intro s
    change FT (timeTranslate a (s.toLp 2 dt)) = M (FT (s.toLp 2 dt))
    let sa := (SchwartzMap.compSubConstCLM ℂ (-a)) s
    have hsfun : (sa : ℝ → V) = (s : ℝ → V) ∘ (fun t : ℝ => t+a) := by
      funext t
      change s (t - -a) = s (t+a)
      rw [sub_neg_eq_add]
    have hs : timeTranslate a (s.toLp 2 dt) = sa.toLp 2 dt := by
      apply Lp.ext
      have hpres := (time_add_measure a).quasiMeasurePreserving.ae (s.coeFn_toLp 2 dt)
      filter_upwards [timeTranslate_ae a (s.toLp 2 dt),hpres,sa.coeFn_toLp 2 dt] with t ht hp hsa
      exact ht.trans (hp.trans (by rw [hsa,hsfun]; rfl))
    have hft (r : 𝓢(ℝ,V)) : FT (r.toLp 2 dt) = (𝓕 r).toLp 2 dt :=
      SchwartzMap.toLp_fourier_eq r
    have hPoint (t : ℝ) : (𝓕 sa) t = translationPhase a t • (𝓕 s) t := by
      change VectorFourier.fourierIntegral Real.fourierChar dt (innerₗ ℝ) (sa : ℝ → V) t =
        translationPhase a t • VectorFourier.fourierIntegral Real.fourierChar dt (innerₗ ℝ) (s : ℝ → V) t
      rw [hsfun]
      simpa only [translationPhase,innerₗ_apply_apply,Circle.smul_def] using
        congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar dt
          (innerₗ ℝ) (s : ℝ → V) a) t
    rw [hs,hft,hft]
    apply Lp.ext
    filter_upwards [(𝓕 sa).coeFn_toLp 2 dt,(𝓕 s).coeFn_toLp 2 dt,hM ((𝓕 s).toLp 2 dt)]
      with t hl hr hm
    rw [hl,hm,hr,hPoint]
  rw [hEqual f]
  exact hM (FT f)

run_cmd recordBoundary "SAME_PLANCHEREL_TRANSLATION_POSITIVE_PHASE_ON_ACTUAL_L2"

section JointModes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem joint_modes_translate (b : HilbertBasis ℕ ℂ V) (a : ℝ) (f : TimeLp V) :
    (fun z => scalarFourierModes b (timeTranslate a f) z) =ᵐ[ScalarModeMeasure]
      fun z => translationPhase a z.1 * scalarFourierModes b f z := by
  let FT := Lp.fourierTransformₗᵢ ℝ V
  have hj (g : TimeLp V) :
      (fun z => scalarFourierModes b g z) =ᵐ[ScalarModeMeasure] fun z => b.repr (FT g z.1) z.2 :=
    jointModeLift_ae b (FT g)
  have hLift : ∀ᵐ z : ℝ × ℕ ∂ScalarModeMeasure,
      FT (timeTranslate a f) z.1 = translationPhase a z.1 • FT f z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (timeTranslate_fourier a f)
  filter_upwards [hj (timeTranslate a f),hj f,hLift] with z hshift hf hp
  rw [hshift,hf,hp,map_smul]
  rfl

private theorem commutes_with_timeTranslate (b : HilbertBasis ℕ ℂ V)
    (T : TimeLp V →L[ℂ] TimeLp V) (m : ℝ × ℕ → ℂ)
    (hT : ∀ f : TimeLp V, (fun z => scalarFourierModes b (T f) z) =ᵐ[ScalarModeMeasure]
      fun z => m z * scalarFourierModes b f z)
    (a : ℝ) (f : TimeLp V) :
    T (timeTranslate a f) = timeTranslate a (T f) := by
  apply (scalarFourierModes b).injective
  apply Lp.ext
  filter_upwards [hT (timeTranslate a f),hT f,joint_modes_translate b a f,
    joint_modes_translate b a (T f)] with z hleft ht hg hright
  rw [hleft,hright,hg,ht]
  exact mul_left_comm _ _ _

end JointModes

run_cmd recordBoundary "ACTUAL_JOINT_MODES_AND_SAME_MULTIPLIER_COMMUTATION"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_normal_graph_and_all_its_used_jets_commute_with_actual_time_translation : literalOriginalJudgment.{u} := by
  intro V hNorm hInner hComplete b freq e TB hGraph hFreq hFinite dt L F q τ ang
    δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB κ Bo
  refine ⟨timeTranslate, timeTranslate_ae, timeTranslate_symm_ae, timeTranslateₗᵢ_zero,
    timeTranslateₗᵢ_add, ?_, timeTranslate_restrict_norm⟩
  intro a f
  have h0 := commutes_with_timeTranslate b T0 _ hT0 a f
  have ht := commutes_with_timeTranslate b Tt _ hTt a f
  have htt := commutes_with_timeTranslate b Ttt _ hTtt a f
  have hww := commutes_with_timeTranslate b Tww _ hTww a f
  have hb := commutes_with_timeTranslate b B _ hB a f
  refine ⟨h0,ht,htt,hww,hb,?_⟩
  change (Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0)
      (timeTranslate a f) =
    timeTranslate a ((Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0) f)
  simp only [sub_apply,add_apply,smul_apply,
    h0,ht,htt,hww,map_sub,map_add,map_smul]


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_normal_graph_and_all_its_used_jets_commute_with_actual_time_translation

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalGraphCommutesWithItsActualTimeTranslation
