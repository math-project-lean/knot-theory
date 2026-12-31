import KnotHolonomy.ProofExecution20261113.OriginalASDLocalEndWeakJetsGlueAcrossTheDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDEndChartTransitionPreservesAllFourWeakFirstJets
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDLocallyTransportedEndJetsHaveOneGlobalL2Representative

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1304:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1ddc15b4d4b1_B1304_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
let V := Model 4;
let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
let v0 : Measure V := volume;
∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  (U : Set V), IsOpen U →
    let Test := fun (O : Set V) (f : V → F) =>
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O;
    let Weak := fun (O : Set V) (u : V → F) (du : Fin 4 → V → F) =>
      ∀ (i : Fin 4) (f : V → F), Test O f →
        (∫ x : V, inner ℝ (du i x) (f x) ∂v0.restrict O) =
          -(∫ x : V, inner ℝ (u x) (fderiv ℝ f x (d i)) ∂v0.restrict O);
    let μ := v0.restrict U;
    ∀ (u : V → F), MemLp u 2 μ →
    ∀ (O : ℕ → Set V) (v : ℕ → Fin 4 → V → F),
      (∀ k, IsOpen (O k) ∧ O k ⊆ U \ AX) →
      (⋃ k, O k) = U \ AX →
      (∀ k i, MemLp (v k i) 2 (v0.restrict (O k))) →
      (∀ k, Weak (O k) u (v k)) →
    ∀ (P : ℕ → Set V) (e : ℕ → V → V) (J : ℕ → V → ℝ≥0∞),
      (∀ k, MeasurableSet (P k) ∧ P k ⊆ O k) →
      (∀ k l, k ≠ l → Disjoint (P k) (P l)) →
      (⋃ k, P k) = U \ AX →
      (∀ k, AEMeasurable (J k) (v0.restrict (P k))) →
      (∀ k, MeasurePreserving ((P k).indicator (e k))
        ((v0.restrict (P k)).withDensity (J k)) (v0.restrict (e k '' P k))) →
      ∀ (l N C : ℝ≥0∞), 0 < l → l ≠ ⊤ → N ≠ ⊤ → C ≠ ⊤ →
        (∀ k, ∀ᵐ x ∂v0.restrict (P k), l ≤ J k x) →
        Measure.sum (fun k => v0.restrict (e k '' P k)) ≤ N • v0 →
        ∀ (energy : V → ℝ≥0∞), Measurable energy →
          (∫⁻ y, energy y ∂v0) < ⊤ →
          (∀ k i, ∀ᵐ x ∂v0.restrict (P k),
            ENNReal.ofReal (‖v k i x‖ ^ 2) ≤ C * energy (e k x)) →
          ∃ du : Fin 4 → V → F,
            (∀ k i, du i =ᵐ[v0.restrict (O k)] v k i) ∧
            (∀ i, MemLp (du i) 2 μ) ∧ Weak U u du ∧
            ∀ i, (∫⁻ x, ENNReal.ofReal (‖du i x‖ ^ 2) ∂μ) ≤
              l⁻¹ * C * N * (∫⁻ y, energy y ∂v0)

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev X := Model 4

private abbrev ValidTest {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (O : Set X) (f : X → F) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O

private abbrev WeakDirection {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (O : Set X) (u du : X → F) (d : X) : Prop :=
  ∀ f : X → F, ValidTest O f →
    (∫ x : X, inner ℝ (du x) (f x) ∂(volume : Measure X).restrict O) =
      -(∫ x : X, inner ℝ (u x) (fderiv ℝ f x d) ∂(volume : Measure X).restrict O)

private theorem integral_pairing_of_support {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {W O : Set X} (hWO : W ⊆ O)
    (u f : X → F) (hF : tsupport f ⊆ W) :
    (∫ x : X, inner ℝ (u x) (f x) ∂(volume : Measure X).restrict W) =
      ∫ x : X, inner ℝ (u x) (f x) ∂(volume : Measure X).restrict O := by
  have hZero (x : X) (hx : x ∉ W) : inner ℝ (u x) (f x) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hF h)), inner_zero_right]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hZero x (fun h => hx (hWO h)))).symm

private theorem same_weak_direction_on_overlap {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {O P : Set X}
    (hO : IsOpen O) (hP : IsOpen P) (u a b : X → F) (d : X)
    (ha : MemLp a 2 ((volume : Measure X).restrict O))
    (hb : MemLp b 2 ((volume : Measure X).restrict P))
    (hWeakA : WeakDirection O u a d) (hWeakB : WeakDirection P u b d) :
    a =ᵐ[(volume : Measure X).restrict (O ∩ P)] b := by
  let W := O ∩ P
  let μ := (volume : Measure X).restrict W
  let δ (x : X) := a x - b x
  have hW : IsOpen W := hO.inter hP
  have haW := ha.mono_measure (Measure.restrict_mono inter_subset_left le_rfl : μ ≤ _)
  have hbW := hb.mono_measure (Measure.restrict_mono inter_subset_right le_rfl : μ ≤ _)
  have hδ : MemLp δ 2 μ := haW.sub hbW
  have hLocal : LocallyIntegrableOn δ W (volume : Measure X) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hδ.locallyIntegrable (by norm_num))
  have hTests (f : X → F) (hF : ValidTest W f) :
      (∫ x : X, inner ℝ (a x) (f x) ∂μ) = ∫ x : X, inner ℝ (b x) (f x) ∂μ := by
    have hFD : tsupport (fun x => fderiv ℝ f x d) ⊆ W :=
      (tsupport_fderiv_apply_subset ℝ d).trans hF.2.2
    have hEqA := hWeakA f ⟨hF.1,hF.2.1,hF.2.2.trans inter_subset_left⟩
    have hEqB := hWeakB f ⟨hF.1,hF.2.1,hF.2.2.trans inter_subset_right⟩
    rw [← integral_pairing_of_support inter_subset_left a f hF.2.2,
        ← integral_pairing_of_support inter_subset_left u _ hFD] at hEqA
    rw [← integral_pairing_of_support inter_subset_right b f hF.2.2,
        ← integral_pairing_of_support inter_subset_right u _ hFD] at hEqB
    exact hEqA.trans hEqB.symm
  have hSeparate (g : X → ℝ) (hg : ContDiff ℝ ∞ g) (hgK : HasCompactSupport g)
      (hgW : tsupport g ⊆ W) :
      (∫ x : X, g x • δ x ∂volume) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := W)
      (f := fun x => g x • δ x) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgW h)), zero_smul])]
    have hgL : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgK
    have hInt : Integrable (fun x => g x • δ x) μ :=
      memLp_one_iff_integrable.mp (hgL.smul hδ)
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hInt
    intro w
    let f (x : X) := g x • w
    have hF : ValidTest W f := by
      have hs : tsupport f ⊆ tsupport g := tsupport_smul_subset_left g (fun _ => w)
      exact ⟨hg.smul contDiff_const, hgK.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hgW⟩
    have hIntegrable (q : X → F) (hq : MemLp q 2 μ) :
        Integrable (fun x => inner ℝ (q x) (f x)) μ := by
      have hfL : MemLp f 2 μ := hF.1.continuous.memLp_of_hasCompactSupport hF.2.1
      refine (L2.integrable_inner (𝕜 := ℝ) (hq.toLp q) (hfL.toLp f)).congr ?_
      filter_upwards [hq.coeFn_toLp, hfL.coeFn_toLp] with x hqx hfx
      rw [hqx, hfx]
    calc
      _ = ∫ x : X, (inner ℝ (a x) (f x) - inner ℝ (b x) (f x)) ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        change inner ℝ w (g x • δ x) = inner ℝ (a x) (f x) - inner ℝ (b x) (f x)
        rw [real_inner_comm (g x • δ x) w]
        simp only [f, δ, real_inner_smul_left, real_inner_smul_right, inner_sub_left, mul_sub]
      _ = _ := by rw [integral_sub (hIntegrable a haW) (hIntegrable b hbW), hTests f hF, sub_self]
  have hAe := (ae_restrict_iff' hW.measurableSet).mpr
    (hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal hSeparate)
  exact hAe.mono fun x hx => sub_eq_zero.mp (show a x - b x = 0 from hx)

run_cmd recordBoundary "ACTUAL_BOCHNER_WEAK_JET_UNIQUENESS_ON_EVERY_OVERLAP"

private theorem weighted_piece_mass {P : Set X} (hP : MeasurableSet P)
    (e : X → X) (J f energy : X → ℝ≥0∞) (l C : ℝ≥0∞)
    (hl : 0 < l) (hlT : l ≠ ⊤)
    (hJ : AEMeasurable J ((volume : Measure X).restrict P))
    (hf : AEMeasurable f ((volume : Measure X).restrict P))
    (he : MeasurePreserving (P.indicator e) (((volume : Measure X).restrict P).withDensity J)
      ((volume : Measure X).restrict (e '' P)))
    (hLow : ∀ᵐ x ∂(volume : Measure X).restrict P, l ≤ J x)
    (hEnergy : Measurable energy)
    (hBound : ∀ᵐ x ∂(volume : Measure X).restrict P, f x ≤ C * energy (e x)) :
    (∫⁻ x : X, f x ∂(volume : Measure X).restrict P) ≤
      (l⁻¹ * C) * ∫⁻ y, energy y ∂(volume : Measure X).restrict (e '' P) := by
  let μ := (volume : Measure X).restrict P
  let ρ := μ.withDensity J
  have hSource :
      (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, l⁻¹ * (J x * f x) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [hLow] with x hx
    calc
      f x = l⁻¹ * (l * f x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hl.ne' hlT, one_mul]
      _ ≤ _ := by gcongr
  have hMap :
      (∫⁻ x, C * energy (P.indicator e x) ∂ρ) =
        C * ∫⁻ y, energy y ∂(volume : Measure X).restrict (e '' P) := by
    calc
      _ = C * ∫⁻ x, energy (P.indicator e x) ∂ρ :=
        lintegral_const_mul C (hEnergy.comp he.measurable)
      _ = C * ∫⁻ y, energy y ∂Measure.map (P.indicator e) ρ :=
        congrArg (C * ·) (lintegral_map hEnergy he.measurable).symm
      _ = _ := congrArg (fun m => C * ∫⁻ y, energy y ∂m) he.map_eq
  have hOn :=
    (hBound.and (ae_restrict_mem hP : ∀ᵐ x ∂μ, x ∈ P)).filter_mono
      (withDensity_absolutelyContinuous μ J).ae_le
  have hTarget : (∫⁻ x, f x ∂ρ) ≤ ∫⁻ x, C * energy (P.indicator e x) ∂ρ := by
    apply lintegral_mono_ae
    filter_upwards [hOn] with x hx
    rw [indicator_of_mem hx.2]
    exact hx.1
  calc
    _ ≤ ∫⁻ x, l⁻¹ * (J x * f x) ∂μ := hSource
    _ = l⁻¹ * ∫⁻ x, (J * f) x ∂μ := lintegral_const_mul'' _ (hJ.mul hf)
    _ = l⁻¹ * ∫⁻ x, f x ∂ρ :=
      congrArg (l⁻¹ * ·) (lintegral_withDensity_eq_lintegral_mul₀ hJ hf).symm
    _ ≤ l⁻¹ * ∫⁻ x, C * energy (P.indicator e x) ∂ρ := by gcongr
    _ = _ := by rw [hMap, ← mul_assoc]

run_cmd recordBoundary "ACTUAL_WEIGHTED_INDICATOR_CHANGE_OF_VARIABLES"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_local_end_jets_have_a_global_full_axis_weak_jet_and_bounded_mass : literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
  intro V AX d v0 F _ _ _ U hU Test Weak μ u hu O v hO hOCover hV hWeak
  intro P e J hP hDisjoint hCover hJ he l N C hL hLT hNT hCT hLow hSum
  intro energy hEnergy hEnergyFinite hBound
  classical
  have hOverlap (k j : ℕ) (i : Fin 4) : v k i =ᵐ[v0.restrict (O k ∩ O j)] v j i :=
    same_weak_direction_on_overlap (hO k).1 (hO j).1 u (v k i) (v j i) (d i)
      (hV k i) (hV j i) (hWeak k i) (hWeak j i)
  let du (i : Fin 4) (x : V) : F :=
    if hx : ∃ k, x ∈ P k then v hx.choose i x else 0
  have hPiece (k : ℕ) (i : Fin 4) : EqOn (du i) (v k i) (P k) := by
    intro x hx
    let h : ∃ j, x ∈ P j := ⟨k,hx⟩
    change (if hy : ∃ j, x ∈ P j then v hy.choose i x else 0) = _
    rw [dite_eq_left h]
    have heq : h.choose = k := by
      by_contra hne
      exact (Set.disjoint_left.mp (hDisjoint _ _ hne) h.choose_spec hx)
    rw [heq]
  have hPieceAE (k : ℕ) (i : Fin 4) : du i =ᵐ[v0.restrict (P k)] v k i :=
    (ae_restrict_mem (hP k).1).mono (fun x hx => hPiece k i hx)
  have hCoverO (k : ℕ) : (⋃ j, O k ∩ P j) = O k := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hx⟩ := mem_iUnion.mp hx
      exact hx.1
    · intro hx
      have hAny : x ∈ ⋃ j, P j := hCover.symm ▸ (hO k).2 hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hAny
      exact mem_iUnion.mpr ⟨j,hx,hj⟩
  have hRead (k : ℕ) (i : Fin 4) : du i =ᵐ[v0.restrict (O k)] v k i := by
    rw [← hCoverO k, ae_eq_restrict_iUnion_iff]
    intro j
    have hPJ : v0.restrict (O k ∩ P j) ≤ v0.restrict (P j) :=
      Measure.restrict_mono inter_subset_right le_rfl
    have hInclusion : O k ∩ P j ⊆ O j ∩ O k := fun _ h => ⟨(hP j).2 h.2,h.1⟩
    have hOJ : v0.restrict (O k ∩ P j) ≤ v0.restrict (O j ∩ O k) :=
      Measure.restrict_mono hInclusion le_rfl
    exact ((hPieceAE j i).filter_mono (ae_mono hPJ)).trans
      ((hOverlap j k i).filter_mono (ae_mono hOJ))
  have hAxis : v0 AX = 0 :=
    (OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis.the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets.{0}).1
  have hMeasure : μ = v0.restrict (⋃ j, P j) := by
    change v0.restrict U = v0.restrict (⋃ j, P j)
    rw [hCover]
    apply Measure.restrict_congr_set
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hAxis] with x hx
    simp [hx]
  have hMeasureSum : μ = Measure.sum (fun j => v0.restrict (P j)) :=
    hMeasure.trans (Measure.restrict_iUnion hDisjoint (fun k => (hP k).1))
  have hMeas (i : Fin 4) : AEStronglyMeasurable (du i) μ := by
    rw [hMeasure, aestronglyMeasurable_iUnion_iff]
    intro k
    exact ((hV k i).mono_measure (Measure.restrict_mono (hP k).2 le_rfl)).aestronglyMeasurable.congr
      (hPieceAE k i).symm
  run_tac liftM (recordBoundary "SAME_DISJOINT_PASTE_WITH_AE_READBACK_AND_NULL_AXIS")
  let square (i : Fin 4) (x : V) := ENNReal.ofReal (‖du i x‖ ^ 2)
  have hPieceBound (k : ℕ) (i : Fin 4) :
      (∫⁻ x, square i x ∂v0.restrict (P k)) ≤
        (l⁻¹ * C) * ∫⁻ y, energy y ∂v0.restrict (e k '' P k) := by
    have hEq : square i =ᵐ[v0.restrict (P k)] fun x => ENNReal.ofReal (‖v k i x‖ ^ 2) :=
      (hPieceAE k i).mono (fun x hx => by simp only [square, hx])
    have hVm := ((hV k i).mono_measure (Measure.restrict_mono (hP k).2 le_rfl)).aestronglyMeasurable
    rw [lintegral_congr_ae hEq]
    exact weighted_piece_mass (hP k).1 (e k) (J k) _ energy l C hL hLT (hJ k)
      (hVm.norm.aemeasurable.pow_const 2).ennreal_ofReal (he k) (hLow k) hEnergy (hBound k i)
  have hGlobalBound (i : Fin 4) :
      (∫⁻ x, square i x ∂μ) ≤ l⁻¹ * C * N * (∫⁻ y, energy y ∂v0) := by
    calc
      _ ≤ ∑' k, (l⁻¹ * C) * (∫⁻ y, energy y ∂v0.restrict (e k '' P k)) := by
        rw [hMeasureSum, lintegral_sum_measure]
        exact ENNReal.tsum_le_tsum (fun k => hPieceBound k i)
      _ = (l⁻¹ * C) * ∫⁻ y, energy y ∂Measure.sum (fun k => v0.restrict (e k '' P k)) := by
        rw [ENNReal.tsum_mul_left, ← lintegral_sum_measure]
      _ ≤ (l⁻¹ * C) * ∫⁻ y, energy y ∂(N • v0) := by
        gcongr
      _ = _ := by simp only [lintegral_smul_measure, smul_eq_mul, mul_assoc]
  have hInvT : l⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hL.ne'
  have hFinite : l⁻¹ * C * N * (∫⁻ y, energy y ∂v0) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hInvT.lt_top hCT.lt_top) hNT.lt_top) hEnergyFinite
  have hLp (i : Fin 4) : MemLp (du i) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hMeas i)).mpr
    refine ⟨(hMeas i).norm.pow 2, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun x => sq_nonneg ‖du i x‖)).mpr
      ((hGlobalBound i).trans_lt hFinite)
  run_tac liftM (recordBoundary "ACTUAL_GLOBAL_L2_ENERGY_FROM_SUM_OF_IMAGE_MEASURES")
  refine ⟨du,hRead,hLp,?_,hGlobalBound⟩
  have hLocal (x : V) (hx : x ∈ U \ AX) :
      ∃ O' : Set V, IsOpen O' ∧ x ∈ O' ∧ O' ⊆ U \ AX ∧ Weak O' u du := by
    have hSome : x ∈ ⋃ k, O k := hOCover.symm ▸ hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hSome
    refine ⟨O k,(hO k).1,hk,(hO k).2,?_⟩
    intro i f hf
    have hEq : ∫ y, inner ℝ (du i y) (f y) ∂v0.restrict (O k) =
        ∫ y, inner ℝ (v k i y) (f y) ∂v0.restrict (O k) :=
      integral_congr_ae ((hRead k i).mono fun y hy => congrArg (fun a : F => inner ℝ a (f y)) hy)
    exact hEq.trans (hWeak k i f hf)
  intro i f hf
  exact (OriginalASDLocalEndWeakJetsGlueAcrossTheDeletedAxis.the_same_locally_read_end_weak_jets_glue_to_all_full_axis_tests
    F U hU u du hu hLp hLocal i f hf).2.2

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_local_end_jets_have_a_global_full_axis_weak_jet_and_bounded_mass

end KnotHolonomy.ProofExecution20261113.OriginalASDLocallyTransportedEndJetsHaveOneGlobalL2Representative
