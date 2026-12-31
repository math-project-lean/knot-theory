import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal ContDiff BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph

universe u v w

open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (E4 μ L3 Jet weak weakJet)
open OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows (smoothCore)

def ExpectedActualMixedBilinearJetInL3 : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (W : Type w) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W],
    ∃ C : ℝ, 0 < C ∧
    ∀ (m : U →L[ℝ] V →L[ℝ] W) (f : L3 U) (df : Fin 4 → L3 U)
      (F : ℕ → E4 → U) (g : Jet V),
      smoothCore f df F → MemLp (fun x => f x) 12 μ → weakJet g →
      ∃ (z : L3 W) (dz : Fin 4 → L3 W),
        ((fun x : E4 => z x) =ᵐ[μ] fun x => m (f x) (g.1 x)) ∧
        (∀ i, ((fun x : E4 => dz i x) =ᵐ[μ]
          fun x => m (df i x) (g.1 x) + m (f x) (g.2.1 i x)) ∧ weak z (dz i) i) ∧
        ‖z‖ + ∑ i : Fin 4, ‖dz i‖ ≤
          C * ‖m‖ * (‖f‖ + (∑ i : Fin 4, ‖df i‖) + (eLpNorm (fun x => f x) 12 μ).toReal) * ‖g‖

def ExpectedActualBilinearMapOfSecondGraphs : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (V : Type v) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (W : Type w) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (X : Submodule ℝ (Jet U)) (Y : Submodule ℝ (Jet V)) (Z : Submodule ℝ (Jet W)),
    (X : Set (Jet U)) = {a | weakJet a} → (Y : Set (Jet V)) = {a | weakJet a} →
    (Z : Set (Jet W)) = {a | weakJet a} →
    ∃ C : ℝ, 0 < C ∧ ∀ m : U →L[ℝ] V →L[ℝ] W,
      ∃ T : X →L[ℝ] Y →L[ℝ] Z,
        (∀ x : X, ∀ y : Y, ‖T x y‖ ≤ C * ‖m‖ * ‖x‖ * ‖y‖) ∧
        ∀ x : X, ∀ y : Y,
          let p := x.val
          let q := y.val
          let k := (T x y).val
          ((fun a : E4 => k.1 a) =ᵐ[μ] fun a => m (p.1 a) (q.1 a)) ∧
          (∀ i, (fun a : E4 => k.2.1 i a) =ᵐ[μ]
            fun a => m (p.2.1 i a) (q.1 a) + m (p.1 a) (q.2.1 i a)) ∧
          ∀ i j, (fun a : E4 => k.2.2 i j a) =ᵐ[μ] fun a =>
            m (p.2.2 i j a) (q.1 a) + m (p.2.1 i a) (q.2.1 j a) +
            (m (p.2.1 j a) (q.2.1 i a) + m (p.1 a) (q.2.2 i j a))

set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

open OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows (D)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (ExpectedActualSecondWeakCriticalCore)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
  (Closed readClosed ExpectedActualSecondWeakContinuousRepresentative)
open scoped NNReal

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (12 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩

local instance : ENNReal.HolderTriple (12 : ℝ≥0∞) 12 6 where
  inv_add_inv_eq_inv := by
    change (((12 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((12 : ℝ≥0) : ℝ≥0∞)⁻¹ =
      ((6 : ℝ≥0) : ℝ≥0∞)⁻¹)
    rw [← ENNReal.coe_inv (by norm_num : (12 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num

private instance : IsFiniteMeasure μ := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measure_ball_lt_top

private abbrev l12 {A : Type*} [NormedAddCommGroup A] (f : L3 A) : ℝ :=
  (eLpNorm (fun x : E4 => f x) 12 μ).toReal

private def mixedSize {A : Type*} [NormedAddCommGroup A] (f : L3 A) (df : Fin 4 → L3 A) : ℝ :=
  ‖f‖ + (∑ i : Fin 4, ‖df i‖) + l12 f

private theorem mixedSize_nonneg {A : Type*} [NormedAddCommGroup A]
    (f : L3 A) (df : Fin 4 → L3 A) : 0 ≤ mixedSize f df :=
  add_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    ENNReal.toReal_nonneg

private theorem jet_first_norm_le {A : Type*} [NormedAddCommGroup A]
    (a : Jet A) (i : Fin 4) : ‖a.2.1 i‖ ≤ ‖a‖ :=
  (norm_le_pi_norm a.2.1 i).trans ((norm_fst_le a.2).trans (norm_snd_le a))

private theorem jet_second_norm_le {A : Type*} [NormedAddCommGroup A]
    (a : Jet A) (i j : Fin 4) : ‖a.2.2 i j‖ ≤ ‖a‖ :=
  (norm_le_pi_norm (a.2.2 i) j).trans ((norm_le_pi_norm a.2.2 i).trans
    ((norm_snd_le a.2).trans (norm_snd_le a)))

private theorem four_rows_bound (a R : ℝ) (f : Fin 4 → ℝ) (ha : a ≤ R)
    (hf : ∀ i, f i ≤ R) : a + (∑ i, f i) ≤ 5 * R := by
  calc
    _ ≤ R + ∑ _ : Fin 4, R := add_le_add ha (Finset.sum_le_sum fun i _ => hf i)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

private theorem sum_slot_le {ι : Type*} [Fintype ι] {A : Type*} [NormedAddCommGroup A]
    (a : A) (f : ι → A) (i : ι) : ‖f i‖ ≤ ‖a‖ + ∑ j, ‖f j‖ := by
  classical
  exact (Finset.single_le_sum (f := fun j => ‖f j‖) (fun j _ => norm_nonneg (f j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg a))

private def sixToThree {A : Type*} [NormedAddCommGroup A] (f : Lp A 6 μ) : L3 A :=
  ((Lp.memLp f).mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 6)).toLp f

private theorem sixToThree_read {A : Type*} [NormedAddCommGroup A] (f : Lp A 6 μ) :
    (fun x : E4 => sixToThree f x) =ᵐ[μ] fun x => f x :=
  MemLp.coeFn_toLp _

private abbrev sixFactor : ℝ := (μ univ ^ (1 / 6 : ℝ)).toReal

private theorem sixToThree_bound {A : Type*} [NormedAddCommGroup A] (f : Lp A 6 μ) :
    ‖sixToThree f‖ ≤ sixFactor * ‖f‖ := by
  have hVol : μ univ ^ (1 / 6 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (measure_ne_top μ univ)
  have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (3 : ℝ≥0∞) ≤ 6) (Lp.aestronglyMeasurable f)
  rw [show 1 / (3 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal = (1 / 6 : ℝ) by norm_num] at hLp
  rw [sixToThree, Lp.norm_toLp, Lp.norm_def f, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hVol) hLp

private theorem holder_read {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    (m : U →L[ℝ] V →L[ℝ] W) (a : Lp U p μ) (b : Lp V q μ)
    {f : E4 → U} {g : E4 → V} (ha : (fun x : E4 => a x) =ᵐ[μ] f)
    (hb : (fun x : E4 => b x) =ᵐ[μ] g) :
    (fun x : E4 => m.holder r a b x) =ᵐ[μ] fun x => m (f x) (g x) := by
  refine (m.coeFn_holder (r := r) a b).trans ?_
  filter_upwards [ha, hb] with x hx hy
  rw [hx, hy]

private theorem read_add {A : Type*} [NormedAddCommGroup A] (a b : L3 A)
    {f g : E4 → A} (ha : (fun x : E4 => a x) =ᵐ[μ] f) (hb : (fun x : E4 => b x) =ᵐ[μ] g) :
    (fun x : E4 => (a + b) x) =ᵐ[μ] fun x => f x + g x := by
  exact (Lp.coeFn_add a b).trans (ha.add hb)

private theorem weak_add_rows {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {f g df dg : L3 A} {i : Fin 4} (hf : weak f df i) (hg : weak g dg i) :
    weak (f + g) (df + dg) i := by
  intro ψ hψ hK hB
  have test_add {χ : E4 → ℝ} (hχ : Continuous χ) (a b : L3 A) :
      (∫ x : E4, χ x • (a + b) x ∂μ) =
        (∫ x : E4, χ x • a x ∂μ) + ∫ x : E4, χ x • b x ∂μ := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hχ.continuousOn
    have hBound : ∀ᵐ x ∂μ, ‖χ x‖ ≤ M := by
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hM x (Metric.ball_subset_closedBall hx)
    have hInt (a : L3 A) : Integrable (fun x : E4 => χ x • a x) μ :=
      ((Lp.memLp a).integrable (by norm_num)).bdd_smul M hχ.aestronglyMeasurable hBound
    rw [← integral_add (hInt a) (hInt b)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add a b] with x hx
    change (a + b) x = a x + b x at hx
    rw [hx, smul_add]
  have hD : Continuous (D ψ i) := (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  change (∫ x : E4, ψ x • (df + dg) x ∂μ) = -(∫ x : E4, D ψ i x • (f + g) x ∂μ)
  rw [test_add hψ.continuous, test_add hD, hf ψ hψ hK hB, hg ψ hψ hK hB, neg_add]

private theorem top_bound_from_continuous {V : Type v} [NormedAddCommGroup V] [CompactSpace Closed]
    (g : L3 V) (G : C(Closed, V)) (hRead : readClosed G =ᵐ[μ] fun x => g x) :
    ∃ gTop : Lp V (⊤ : ℝ≥0∞) μ,
      ((fun x : E4 => gTop x) =ᵐ[μ] fun x => g x) ∧ ‖gTop‖ ≤ ‖G‖ := by
  have hBound : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖G‖ := by
    filter_upwards [hRead, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hb
    have hball : x ∈ OriginalUnitBallSmoothFieldsHaveTheirActualMorreyControl.ClosedBall :=
      Metric.ball_subset_closedBall hb
    rw [← hx, readClosed, dite_eq_left hball]
    exact G.norm_coe_le_norm ⟨x, hball⟩
  have hMem := memLp_top_of_bound (Lp.aestronglyMeasurable g) ‖G‖ hBound
  refine ⟨hMem.toLp (fun x => g x), hMem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_exponent_top hMem.aestronglyMeasurable, ← ENNReal.toReal_ofReal (norm_nonneg G)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hBound)

private theorem mixed_using_continuous_rep
    (cont : ExpectedActualSecondWeakContinuousRepresentative.{v}) :
    ExpectedActualMixedBilinearJetInL3.{u,v,w} := by
  let : CompactSpace Closed := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E4) 1)
  intro U _ _ V _ _ _ W _ _ _
  obtain ⟨B, hB, hCont⟩ := cont V
  obtain ⟨D₀, hD₀, hCore⟩ :=
    OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore.the_same_unit_ball_second_weak_jets_have_their_actual_critical_core V
  let C := B + 20 * sixFactor * D₀ + 1
  have hSix : 0 ≤ sixFactor := ENNReal.toReal_nonneg
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro m f df F g hF hf hg
  obtain ⟨G, _, hGRead, hGNorm, _⟩ := hCont g hg
  obtain ⟨gTop, hgTopRead, hgTopNorm⟩ := top_bound_from_continuous g.1 G hGRead
  obtain ⟨_, _, hGrad, H, hH, hH₃, _, hHGrad, _⟩ := hCore g.1 g.2.1 g.2.2 hg.1 hg.2
  have hHg : smoothCore g.1 g.2.1 H :=
    ⟨fun n => (hH n).1, hH₃, fun i => (hHGrad i).1⟩
  obtain ⟨raw, rawD, hRaw, hRawD, hRows⟩ :=
    OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows.the_same_strong_weak_jets_have_their_actual_bilinear_rows
      U V W m f df g.1 g.2.1 F H hF hHg
  let f₁₂ := hf.toLp (fun x => f x)
  let g₁₂ (i : Fin 4) := (hGrad i).1.toLp (fun x => g.2.1 i x)
  let z := m.holder 3 f gTop
  let L (i : Fin 4) := m.holder 3 (df i) gTop
  let R₆ (i : Fin 4) := m.holder 6 f₁₂ (g₁₂ i)
  let dz (i : Fin 4) := L i + sixToThree (R₆ i)
  have hzRead : (fun x : E4 => z x) =ᵐ[μ] fun x => m (f x) (g.1 x) :=
    holder_read m f gTop Filter.EventuallyEq.rfl hgTopRead
  have hdzRead (i : Fin 4) : (fun x : E4 => dz i x) =ᵐ[μ]
      fun x => m (df i x) (g.1 x) + m (f x) (g.2.1 i x) :=
    read_add (L i) (sixToThree (R₆ i))
      (holder_read m (df i) gTop Filter.EventuallyEq.rfl hgTopRead)
      ((sixToThree_read (R₆ i)).trans
        (holder_read m f₁₂ (g₁₂ i) hf.coeFn_toLp (hGrad i).1.coeFn_toLp))
  have hWeak (i : Fin 4) : weak z (dz i) i := by
    intro ψ hψ hK hball
    exact (integral_congr_ae (((hdzRead i).trans (hRawD i).symm).mono
      fun x hx => congrArg (fun z => ψ x • z) hx)).trans ((hRows i ψ hψ hK hball).trans
      (congrArg Neg.neg (integral_congr_ae ((hRaw.trans hzRead.symm).mono
        fun x hx => congrArg (fun z => D ψ i x • z) hx))))
  have hTop : ‖gTop‖ ≤ B * ‖g‖ := hgTopNorm.trans hGNorm
  have hF₁₂ : ‖f₁₂‖ = l12 f := Lp.norm_toLp _ _
  have hG₁₂ (i : Fin 4) : ‖g₁₂ i‖ ≤ D₀ * (5 * ‖g‖) := by
    rw [Lp.norm_toLp]
    exact (hGrad i).2.trans (mul_le_mul_of_nonneg_left
      (four_rows_bound _ _ _ (jet_first_norm_le g i) (jet_second_norm_le g i)) hD₀.le)
  let topCoeff := ‖m‖ * (B * ‖g‖)
  let crossBound := sixFactor * (‖m‖ * l12 f * (D₀ * (5 * ‖g‖)))
  have hzBound : ‖z‖ ≤ topCoeff * ‖f‖ := by
    calc
      _ ≤ ‖m‖ * ‖f‖ * ‖gTop‖ := m.norm_holder_apply_apply_le (r := 3) f gTop
      _ ≤ ‖m‖ * ‖f‖ * (B * ‖g‖) := mul_le_mul_of_nonneg_left hTop (by positivity)
      _ = _ := by dsimp only [topCoeff]; ring
  have hLBound (i : Fin 4) : ‖L i‖ ≤ topCoeff * ‖df i‖ := by
    calc
      _ ≤ ‖m‖ * ‖df i‖ * ‖gTop‖ := m.norm_holder_apply_apply_le (r := 3) (df i) gTop
      _ ≤ ‖m‖ * ‖df i‖ * (B * ‖g‖) := mul_le_mul_of_nonneg_left hTop (by positivity)
      _ = _ := by dsimp only [topCoeff]; ring
  have hRBound (i : Fin 4) : ‖sixToThree (R₆ i)‖ ≤ crossBound := by
    refine (sixToThree_bound (R₆ i)).trans (mul_le_mul_of_nonneg_left ?_ hSix)
    refine (m.norm_holder_apply_apply_le (r := 6) f₁₂ (g₁₂ i)).trans ?_
    rw [hF₁₂]
    exact mul_le_mul_of_nonneg_left (hG₁₂ i) (mul_nonneg (norm_nonneg m) ENNReal.toReal_nonneg)
  have hDerivativeBound : (∑ i : Fin 4, ‖dz i‖) ≤ topCoeff * (∑ i, ‖df i‖) + 4 * crossBound := by
    calc
      _ ≤ ∑ i : Fin 4, (topCoeff * ‖df i‖ + crossBound) := Finset.sum_le_sum fun i _ =>
        (norm_add_le (L i) (sixToThree (R₆ i))).trans (add_le_add (hLBound i) (hRBound i))
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  refine ⟨z, dz, hzRead, fun i => ⟨hdzRead i, hWeak i⟩, ?_⟩
  have hS : 0 ≤ ‖f‖ + ∑ i : Fin 4, ‖df i‖ :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h12 : 0 ≤ l12 f := ENNReal.toReal_nonneg
  have hCritical : 0 ≤ 20 * sixFactor * D₀ := by positivity
  have hCombine :
      B * (‖f‖ + ∑ i : Fin 4, ‖df i‖) + (20 * sixFactor * D₀) * l12 f ≤ C * mixedSize f df := by
    calc
      _ ≤ B * mixedSize f df + (20 * sixFactor * D₀) * mixedSize f df :=
        add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h12) hB.le)
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS) hCritical)
      _ = (B + 20 * sixFactor * D₀) * mixedSize f df := by rw [add_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mixedSize_nonneg f df)
  calc
    _ ≤ topCoeff * ‖f‖ + (topCoeff * (∑ i : Fin 4, ‖df i‖) + 4 * crossBound) :=
      add_le_add hzBound hDerivativeBound
    _ = (B * (‖f‖ + ∑ i : Fin 4, ‖df i‖) + (20 * sixFactor * D₀) * l12 f) * ‖m‖ * ‖g‖ := by
      dsimp only [topCoeff, crossBound]
      ring
    _ ≤ C * mixedSize f df * ‖m‖ * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCombine (norm_nonneg m)) (norm_nonneg g)
    _ = _ := by unfold mixedSize; ring


private theorem critical_cores_for_mixed {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] :
    ∃ K : ℝ, 0 < K ∧ ∀ a : Jet A, weakJet a →
      ∃ F : ℕ → E4 → A,
        (smoothCore a.1 a.2.1 F ∧ MemLp (fun x => a.1 x) 12 μ ∧ mixedSize a.1 a.2.1 ≤ K * ‖a‖) ∧
        ∀ i : Fin 4, smoothCore (a.2.1 i) (a.2.2 i) (fun n => D (F n) i) ∧
          MemLp (fun x => a.2.1 i x) 12 μ ∧ mixedSize (a.2.1 i) (a.2.2 i) ≤ K * ‖a‖ := by
  obtain ⟨C, hC, hCore⟩ :=
    OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore.the_same_unit_ball_second_weak_jets_have_their_actual_critical_core A
  refine ⟨5 * (1 + C), by positivity, ?_⟩
  intro a ha
  obtain ⟨hValue, hValueBound, hGrad, F, hF, hF₃, _, hRows, hSecond⟩ :=
    hCore a.1 a.2.1 a.2.2 ha.1 ha.2
  have hBound (f : L3 A) (df : Fin 4 → L3 A) (hf : ‖f‖ ≤ ‖a‖)
      (hd : ∀ i, ‖df i‖ ≤ ‖a‖) (h : l12 f ≤ C * (‖f‖ + ∑ i : Fin 4, ‖df i‖)) :
      mixedSize f df ≤ (5 * (1 + C)) * ‖a‖ := by
    have hThree := four_rows_bound _ _ _ hf hd
    calc
      _ ≤ 5 * ‖a‖ + C * (5 * ‖a‖) :=
        add_le_add hThree (h.trans (mul_le_mul_of_nonneg_left hThree hC.le))
      _ = _ := by ring
  refine ⟨F, ⟨⟨fun n => (hF n).1, hF₃, fun i => (hRows i).1⟩,
    hValue, hBound _ _ (norm_fst_le a) (jet_first_norm_le a) hValueBound⟩, ?_⟩
  intro i
  refine ⟨⟨?_, (hRows i).1, hSecond i⟩, (hGrad i).1,
    hBound _ _ (jet_first_norm_le a i) (jet_second_norm_le a i) (hGrad i).2⟩
  intro n
  exact (((hF n).1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

private theorem weakJet_of_graph_member {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {X : Submodule ℝ (Jet A)} (hX : (X : Set (Jet A)) = {a | weakJet a})
    (a : X) : weakJet a.val := by
  have h : a.val ∈ (X : Set (Jet A)) := a.property
  rw [hX] at h
  exact h

private theorem read_smul {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (c : ℝ) (a : L3 A) {f : E4 → A} (ha : (fun x : E4 => a x) =ᵐ[μ] f) :
    (fun x : E4 => (c • a) x) =ᵐ[μ] fun x => c • f x :=
  (Lp.coeFn_smul c a).trans (ha.mono fun _ hx => congrArg (fun y : A => c • y) hx)

private theorem bilinear_of_value_read
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (X : Submodule ℝ (Jet U)) (Y : Submodule ℝ (Jet V)) (Z : Submodule ℝ (Jet W))
    (m : U →L[ℝ] V →L[ℝ] W) (r : X → Y → Z)
    (hUnique : ∀ a b : Z, a.val.1 = b.val.1 → a = b)
    (hRead : ∀ x : X, ∀ y : Y, (fun t : E4 => (r x y).val.1 t) =ᵐ[μ]
      fun t => m (x.val.1 t) (y.val.1 t))
    (C : ℝ) (hBound : ∀ x : X, ∀ y : Y, ‖r x y‖ ≤ C * ‖x‖ * ‖y‖) :
    ∃ T : X →L[ℝ] Y →L[ℝ] Z, ∀ x y, T x y = r x y := by
  let L : X →ₗ[ℝ] Y →ₗ[ℝ] Z := LinearMap.mk₂' ℝ ℝ r
    (by
      intro x₁ x₂ y
      apply hUnique
      apply Lp.ext
      have hx : (fun t : E4 => (x₁ + x₂).val.1 t) =ᵐ[μ] fun t => x₁.val.1 t + x₂.val.1 t :=
        Lp.coeFn_add x₁.val.1 x₂.val.1
      refine (hRead (x₁ + x₂) y).trans ?_
      refine Filter.EventuallyEq.trans ?_ (read_add (r x₁ y).val.1 (r x₂ y).val.1
        (hRead x₁ y) (hRead x₂ y)).symm
      filter_upwards [hx] with t ht
      simp only [ht, map_add, add_apply])
    (by
      intro c x y
      apply hUnique
      apply Lp.ext
      have hx : (fun t : E4 => (c • x).val.1 t) =ᵐ[μ] fun t => c • x.val.1 t :=
        Lp.coeFn_smul c x.val.1
      refine (hRead (c • x) y).trans ?_
      refine Filter.EventuallyEq.trans ?_ (read_smul c (r x y).val.1 (hRead x y)).symm
      filter_upwards [hx] with t ht
      simp only [ht, map_smul, smul_apply])
    (by
      intro x y₁ y₂
      apply hUnique
      apply Lp.ext
      have hy : (fun t : E4 => (y₁ + y₂).val.1 t) =ᵐ[μ] fun t => y₁.val.1 t + y₂.val.1 t :=
        Lp.coeFn_add y₁.val.1 y₂.val.1
      refine (hRead x (y₁ + y₂)).trans ?_
      refine Filter.EventuallyEq.trans ?_ (read_add (r x y₁).val.1 (r x y₂).val.1
        (hRead x y₁) (hRead x y₂)).symm
      filter_upwards [hy] with t ht
      simp only [ht, map_add])
    (by
      intro c x y
      apply hUnique
      apply Lp.ext
      have hy : (fun t : E4 => (c • y).val.1 t) =ᵐ[μ] fun t => c • y.val.1 t :=
        Lp.coeFn_smul c y.val.1
      refine (hRead x (c • y)).trans ?_
      refine Filter.EventuallyEq.trans ?_ (read_smul c (r x y).val.1 (hRead x y)).symm
      filter_upwards [hy] with t ht
      simp only [ht, map_smul])
  exact ⟨L.mkContinuous₂ C hBound, fun _ _ => rfl⟩

private theorem bilinear_using_mixed
    (mixedUV : ExpectedActualMixedBilinearJetInL3.{u,v,w})
    (mixedVU : ExpectedActualMixedBilinearJetInL3.{v,u,w}) :
    ExpectedActualBilinearMapOfSecondGraphs.{u,v,w} := by
  intro U _ _ _ V _ _ _ W _ _ _ X Y Z hX hY hZ
  obtain ⟨A, hA, hMixUV⟩ := mixedUV U V W
  obtain ⟨B, hB, hMixVU⟩ := mixedVU V U W
  obtain ⟨KX, hKX, hCoreX⟩ := critical_cores_for_mixed (A := U)
  obtain ⟨KY, hKY, hCoreY⟩ := critical_cores_for_mixed (A := V)
  obtain ⟨Z₀, hZ₀, _, _, hUnique, _, _⟩ :=
    OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry.the_same_actual_second_weak_graph_is_closed_and_complete W
  have hZeq : Z₀ = Z := SetLike.coe_injective (hZ₀.trans hZ.symm)
  subst Z₀
  let C := A * KX + B * KY
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro m
  have hProduct (x : X) (y : Y) :
      ∃ k : Z, ‖k‖ ≤ C * ‖m‖ * ‖x‖ * ‖y‖ ∧
        ((fun t : E4 => k.val.1 t) =ᵐ[μ] fun t => m (x.val.1 t) (y.val.1 t)) ∧
        (∀ i, (fun t : E4 => k.val.2.1 i t) =ᵐ[μ]
          fun t => m (x.val.2.1 i t) (y.val.1 t) + m (x.val.1 t) (y.val.2.1 i t)) ∧
        ∀ i j, (fun t : E4 => k.val.2.2 i j t) =ᵐ[μ] fun t =>
          m (x.val.2.2 i j t) (y.val.1 t) + m (x.val.2.1 i t) (y.val.2.1 j t) +
          (m (x.val.2.1 j t) (y.val.2.1 i t) + m (x.val.1 t) (y.val.2.2 i j t)) := by
    let p := x.val
    let q := y.val
    have hp : weakJet p := weakJet_of_graph_member hX x
    have hq : weakJet q := weakJet_of_graph_member hY y
    obtain ⟨F, ⟨hF, hFMem, hFBound⟩, hFRows⟩ := hCoreX p hp
    obtain ⟨G, _, hGRows⟩ := hCoreY q hq
    obtain ⟨z, dz, hz, hdz, hMainBound⟩ := hMixUV m p.1 p.2.1 F q hF hFMem hq
    have hLeft (i : Fin 4) := hMixUV m (p.2.1 i) (p.2.2 i) (fun n => D (F n) i)
      q (hFRows i).1 (hFRows i).2.1 hq
    have hRight (i : Fin 4) := hMixVU m.flip (q.2.1 i) (q.2.2 i) (fun n => D (G n) i)
      p (hGRows i).1 (hGRows i).2.1 hp
    choose l dl hl hdl hLeftBound using hLeft
    choose r dr hr hdr hRightBound using hRight
    have hFirstSum (i : Fin 4) : dz i = l i + r i := by
      apply Lp.ext
      refine (hdz i).1.trans ?_
      have hSum := read_add (l i) (r i) (hl i) (hr i)
      simpa only [ContinuousLinearMap.flip_apply] using hSum.symm
    let ddz (i j : Fin 4) := dl i j + dr i j
    let k : Jet W := (z, dz, ddz)
    have hk : weakJet k := by
      refine ⟨fun i => (hdz i).2, ?_⟩
      intro i j
      change weak (dz i) (ddz i j) j
      rw [hFirstSum i]
      exact weak_add_rows (hdl i j).2 (hdr i j).2
    have hkZ : k ∈ Z := by
      change k ∈ (Z : Set (Jet W))
      rw [hZ]
      exact hk
    let L := (A * KX) * ‖m‖ * ‖p‖ * ‖q‖
    let R := (B * KY) * ‖m‖ * ‖p‖ * ‖q‖
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    have hBoundL {s : ℝ} (hs : s ≤ KX * ‖p‖) : A * ‖m‖ * s * ‖q‖ ≤ L := by
      calc
        _ ≤ A * ‖m‖ * (KX * ‖p‖) * ‖q‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (norm_nonneg q)
        _ = _ := by dsimp only [L]; ring
    have hBoundR {s : ℝ} (hs : s ≤ KY * ‖q‖) : B * ‖m.flip‖ * s * ‖p‖ ≤ R := by
      rw [ContinuousLinearMap.opNorm_flip]
      calc
        _ ≤ B * ‖m‖ * (KY * ‖q‖) * ‖p‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (norm_nonneg p)
        _ = _ := by dsimp only [R]; ring
    have hMain : ‖z‖ + ∑ i : Fin 4, ‖dz i‖ ≤ L := hMainBound.trans (hBoundL hFBound)
    have hzBound : ‖z‖ ≤ L := (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hMain
    have hdzBound (i : Fin 4) : ‖dz i‖ ≤ L := (sum_slot_le z dz i).trans hMain
    have hSecond (i j : Fin 4) : ‖ddz i j‖ ≤ L + R := by
      have hlb := (sum_slot_le (l i) (dl i) j).trans ((hLeftBound i).trans (hBoundL (hFRows i).2.2))
      have hrb := (sum_slot_le (r i) (dr i) j).trans ((hRightBound i).trans (hBoundR (hGRows i).2.2))
      exact (norm_add_le (dl i j) (dr i j)).trans (add_le_add hlb hrb)
    have hkBound : ‖k‖ ≤ L + R := by
      apply norm_prod_le_iff.2
      refine ⟨hzBound.trans (le_add_of_nonneg_right hR), norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
      · exact (pi_norm_le_iff_of_nonneg (add_nonneg hL hR)).2 fun i =>
          (hdzBound i).trans (le_add_of_nonneg_right hR)
      · exact (pi_norm_le_iff_of_nonneg (add_nonneg hL hR)).2 fun i =>
          (pi_norm_le_iff_of_nonneg (add_nonneg hL hR)).2 (hSecond i)
    refine ⟨⟨k, hkZ⟩, ?_, hz, fun i => (hdz i).1, ?_⟩
    · change ‖k‖ ≤ C * ‖m‖ * ‖p‖ * ‖q‖
      exact hkBound.trans_eq (by dsimp only [L, R, C]; ring)
    · intro i j
      have hh := read_add (dl i j) (dr i j) (hdl i j).1 (hdr i j).1
      simpa only [ContinuousLinearMap.flip_apply, add_comm] using hh
  choose r hrBound hrValue hrFirst hrSecond using hProduct
  obtain ⟨T, hT⟩ := bilinear_of_value_read X Y Z m r hUnique hrValue (C * ‖m‖) hrBound
  refine ⟨T, fun x y => hT x y ▸ hrBound x y, ?_⟩
  intro x y
  rw [hT x y]
  exact ⟨hrValue x y, hrFirst x y, hrSecond x y⟩


theorem the_same_l12_and_second_graph_have_their_actual_l3_bilinear_product_jet :
    ExpectedActualMixedBilinearJetInL3.{u,v,w} :=
  mixed_using_continuous_rep
    OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative.the_same_second_weak_jet_has_its_actual_continuous_representative

theorem the_same_bilinear_product_acts_on_the_actual_second_weak_graph :
    ExpectedActualBilinearMapOfSecondGraphs.{u,v,w} :=
  bilinear_using_mixed
    the_same_l12_and_second_graph_have_their_actual_l3_bilinear_product_jet.{u,v,w}
    the_same_l12_and_second_graph_have_their_actual_l3_bilinear_product_jet.{v,u,w}

#print axioms the_same_l12_and_second_graph_have_their_actual_l3_bilinear_product_jet
#print axioms the_same_bilinear_product_acts_on_the_actual_second_weak_graph


end KnotHolonomy.ProofExecution20261113.OriginalUnitBallBilinearProductsPreserveTheirActualSecondGraph
