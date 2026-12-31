import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCutoffForceBounds

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped Topology
open scoped MeasureTheory
open scoped ContDiff
open scoped ENNReal
open scoped BigOperators
open scoped Matrix

private abbrev volume4 : Measure E4 := volume
private abbrev cutoffDeriv (χ : E4 → ℝ) (j : Fin 4) (x : E4) := fderiv ℝ χ x (basis j)
private abbrev Principal := Fin 4 → Matrix (Fin 4) (Fin 4) ℝ

private def Control (ν : Measure E4) (p : ℝ≥0∞) (f : E4 → ℝ) (C : ℝ) : Prop :=
  MemLp f p ν ∧ lpNorm f p ν ≤ C

#eval IO.eprintln "NOT_PASS B412 BEGIN"

private theorem control_mono {ν : Measure E4} {p : ℝ≥0∞} {f : E4 → ℝ} {C B : ℝ}
    (h : Control ν p f C) (hCB : C ≤ B) : Control ν p f B :=
  ⟨h.1, h.2.trans hCB⟩

private theorem control_add {ν : Measure E4} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E4 → ℝ} {B C : ℝ}
    (hf : Control ν p f B) (hg : Control ν p g C) :
    Control ν p (fun x => f x + g x) (B + C) :=
  ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 hp).trans (add_le_add hf.2 hg.2)⟩

private theorem control_sub {ν : Measure E4} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E4 → ℝ} {B C : ℝ}
    (hf : Control ν p f B) (hg : Control ν p g C) :
    Control ν p (fun x => f x - g x) (B + C) :=
  ⟨hf.1.sub hg.1, (lpNorm_sub_le hf.1 hp).trans (add_le_add hf.2 hg.2)⟩

private theorem control_sum {ι : Type} [Fintype ι] {ν : Measure E4} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ι → E4 → ℝ} {B : ℝ} (h : ∀ i, Control ν p (f i) B) :
    Control ν p (fun x => ∑ i, f i x) ((Fintype.card ι : ℝ) * B) := by
  classical
  refine ⟨memLp_finsetSum Finset.univ (fun i _ => (h i).1), ?_⟩
  have hsum : (fun x : E4 => ∑ i, f i x) = ∑ i, f i := by
    funext x
    simp only [Finset.sum_apply]
  rw [hsum]
  calc
    _ ≤ ∑ i, lpNorm (f i) p ν :=
      lpNorm_sum_le (s := Finset.univ) (fun i _ => (h i).1) hp
    _ ≤ ∑ _ : ι, B := Finset.sum_le_sum (fun i _ => (h i).2)
    _ = _ := by simp [nsmul_eq_mul]

private theorem control_bdd_mul {ν : Measure E4} {p : ℝ≥0∞}
    {a u : E4 → ℝ} {L U : ℝ} (hL : 0 ≤ L)
    (ha : AEStronglyMeasurable a ν) (hBound : ∀ᵐ x ∂ν, ‖a x‖ ≤ L)
    (hu : Control ν p u U) : Control ν p (fun x => a x * u x) (L * U) := by
  have hs : MemLp (L • u) p ν := hu.1.const_smul L
  have hPoint : ∀ᵐ x ∂ν, ‖a x * u x‖ ≤ ‖(L • u) x‖ := by
    filter_upwards [hBound] with x hx
    simpa [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hL] using
      mul_le_mul_of_nonneg_right hx (norm_nonneg (u x))
  have hMeas := ha.mul hu.1.aestronglyMeasurable
  have hProd := hs.of_le hMeas hPoint
  refine ⟨hProd, ?_⟩
  calc
    _ ≤ lpNorm (L • u) p ν :=
      ENNReal.toReal_mono hs.eLpNorm_ne_top (eLpNorm_mono_ae hMeas hPoint)
    _ = L * lpNorm u p ν := by
      rw [lpNorm_const_smul]
      simp [Real.norm_eq_abs, abs_of_nonneg hL]
    _ ≤ L * U := mul_le_mul_of_nonneg_left hu.2 hL

private theorem control_holder_mul {ν : Measure E4} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] {f g : E4 → ℝ} {B C : ℝ} (hB : 0 ≤ B)
    (hf : Control ν p f B) (hg : Control ν q g C) :
    Control ν r (fun x => f x * g x) (B * C) := by
  have hLp : MemLp (fun x => f x * g x) r ν := hf.1.mul hg.1
  have hHolder : eLpNorm (fun x => f x * g x) r ν ≤ eLpNorm f p ν * eLpNorm g q ν := by
    have hNorm : ∀ᵐ x ∂ν, ‖f x * g x‖ ≤ (1 : ℝ) * ‖f x‖ * ‖g x‖ :=
      Filter.Eventually.of_forall (fun x => by rw [norm_mul, one_mul])
    have hContinuous : Continuous (Function.uncurry (fun a b : ℝ => a * b)) :=
      continuous_fst.mul continuous_snd
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := r)
        (fun a b : ℝ => a * b) 1 hContinuous hf.1.aestronglyMeasurable hg.1.aestronglyMeasurable hNorm
  refine ⟨hLp, ?_⟩
  calc
    _ ≤ lpNorm f p ν * lpNorm g q ν := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.1.eLpNorm_ne_top hg.1.eLpNorm_ne_top) hHolder
    _ ≤ B * C := mul_le_mul hf.2 hg.2 lpNorm_nonneg hB

private theorem coefficient_data {ν : Measure E4} (hν : ν ≤ volume4)
    (a : Lp ℝ ⊤ volume4) {B : ℝ} (hB : ‖a‖ ≤ B) :
    AEStronglyMeasurable (fun x : E4 => a x) ν ∧ ∀ᵐ x ∂ν, ‖a x‖ ≤ B := by
  have h := ae_le_lpNorm_exponent_top (Lp.memLp a)
  have heq : lpNorm (fun x : E4 => a x) ⊤ volume4 = ‖a‖ := (Lp.norm_def a).symm
  exact ⟨(Lp.aestronglyMeasurable a).mono_measure hν,
    (h.filter_mono (ae_mono hν)).mono (fun x hx => hx.trans (heq.trans_le hB))⟩

private def exponentFactor (ν : Measure E4) (p q : ℝ≥0∞) : ℝ :=
  (ν Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal

private theorem exponentFactor_nonneg (ν : Measure E4) (p q : ℝ≥0∞) :
    0 ≤ exponentFactor ν p q := ENNReal.toReal_nonneg

private theorem control_restrict_exponent {ν ν' : Measure E4} [IsFiniteMeasure ν]
    {p q : ℝ≥0∞} (hpq : p ≤ q) (he : 0 ≤ 1 / p.toReal - 1 / q.toReal)
    (hν : ν ≤ ν') {f : E4 → ℝ} (hf : MemLp f q ν') {B : ℝ}
    (hB : ‖hf.toLp f‖ ≤ B) : Control ν p f (exponentFactor ν p q * B) := by
  have hfK := hf.mono_measure hν
  have hTransfer := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hfK.aestronglyMeasurable
  have hFinite : ν Set.univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top ν Set.univ)
  refine ⟨hfK.mono_exponent hpq, ?_⟩
  calc
    _ ≤ lpNorm f q ν * exponentFactor ν p q := by
      unfold exponentFactor
      rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfK.eLpNorm_ne_top hFinite) hTransfer
    _ ≤ B * exponentFactor ν p q := by
      apply mul_le_mul_of_nonneg_right _ (exponentFactor_nonneg ν p q)
      rw [Lp.norm_toLp] at hB
      exact (ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hν)).trans hB
    _ = _ := mul_comm _ _

private theorem control_restrict_same {ν ν' : Measure E4} {p : ℝ≥0∞} (hν : ν ≤ ν')
    {f : E4 → ℝ} (hf : MemLp f p ν') {B : ℝ}
    (hB : ‖hf.toLp f‖ ≤ B) : Control ν p f B := by
  rw [Lp.norm_toLp] at hB
  exact ⟨hf.mono_measure hν,
    (ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hν)).trans hB⟩

private theorem norm_le_of_supported_rep {K : Set E4} {p : ℝ≥0∞} (v : Lp ℝ p volume4)
    {f : E4 → ℝ} (hEq : (fun x : E4 => v x) =ᵐ[volume4] f)
    (hsupp : Function.support f ⊆ K) {C : ℝ}
    (h : Control (volume4.restrict K) p f C) : ‖v‖ ≤ C := by
  have hf := (Lp.aestronglyMeasurable v).congr hEq
  rw [Lp.norm_def, eLpNorm_congr_ae hEq, ← eLpNorm_restrict_eq_of_support_subset hf hsupp]
  exact h.2

#eval IO.eprintln "NOT_PASS B412 RESTRICTED_LP_RULES"

private theorem cutoff_data (K : Set E4) (hK : IsCompact K) (χ : E4 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hSupport : tsupport χ ⊆ K) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ᵐ x ∂volume4.restrict K, ‖χ x‖ ≤ L) ∧
      (∀ j, AEStronglyMeasurable (cutoffDeriv χ j) (volume4.restrict K)) ∧
      (∀ j, ∀ᵐ x ∂volume4.restrict K, ‖cutoffDeriv χ j x‖ ≤ L) ∧
      (∀ x ∉ K, χ x = 0 ∧ ∀ j, cutoffDeriv χ j x = 0) := by
  have hD : ∀ j, Continuous (cutoffDeriv χ j) :=
    fun j => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  let families : Fin 5 → E4 → ℝ := Fin.cases χ (fun j : Fin 4 => cutoffDeriv χ j)
  have hContinuous : ∀ i, Continuous (families i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hχ.continuous
    · exact hD j
  have hBound (i : Fin 5) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ‖families i x‖ ≤ B := by
    obtain ⟨a, _, ha⟩ := (hK.insert (0 : E4)).exists_isMaxOn
      (Set.insert_nonempty _ _) (hContinuous i).norm.continuousOn
    exact ⟨‖families i a‖, norm_nonneg _, fun x hx => ha (Set.mem_insert_of_mem _ hx)⟩
  choose b hb hbBound using hBound
  let L := ∑ i : Fin 5, b i
  have hL : 0 ≤ L := Finset.sum_nonneg (fun i _ => hb i)
  have hFam (i : Fin 5) : ∀ᵐ x ∂volume4.restrict K, ‖families i x‖ ≤ L :=
    (ae_restrict_mem hK.isClosed.measurableSet).mono (fun x hx =>
      (hbBound i x hx).trans (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)))
  refine ⟨L, hL, hFam 0, fun j => (hD j).aestronglyMeasurable, fun j => hFam j.succ, ?_⟩
  have hout (x : E4) (hx : x ∉ K) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hSupport h))
  intro x hx
  have hgerm : χ =ᶠ[𝓝 x] (fun _ : E4 => (0 : ℝ)) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hout y hy
  refine ⟨hout x hx, ?_⟩
  intro j
  unfold cutoffDeriv
  simp only [hgerm.fderiv_eq, fderiv_const_apply, zero_apply]

private def principalBound (A : Principal) : ℝ := ∑ j, ∑ a, ∑ i, ‖A j a i‖

private theorem principalBound_nonneg (A : Principal) : 0 ≤ principalBound A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

private theorem principal_le (A : Principal) (j a i : Fin 4) : ‖A j a i‖ ≤ principalBound A := by
  calc
    _ ≤ ∑ l : Fin 4, ‖A j a l‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ k : Fin 4, ∑ l : Fin 4, ‖A j k l‖ :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ a)
    _ ≤ _ :=
      Finset.single_le_sum
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
        (Finset.mem_univ j)

private def linearForce {m : ℕ} (A : Principal) (χ : E4 → ℝ)
    (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (Z : Fin m → Fin 4 → Fin m → Fin 4 → E4 → ℝ)
    (ζ u : Fin m → Fin 4 → E4 → ℝ) (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  χ x * (ζ c a x + (∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x)) +
    (∑ j : Fin 4, ∑ i : Fin 4, A j a i * cutoffDeriv χ j x * u c i x) -
    (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * cutoffDeriv χ j x * u d i x)

private def linearBudget (m : ℕ) (A L T M_E M_Z M_ζ M_u : ℝ) : ℝ :=
  L * (T * M_ζ + (m : ℝ) * (4 * (M_Z * (T * M_u)))) +
    4 * (4 * ((A * L) * (T * M_u))) + (m : ℝ) * (4 * (4 * ((M_E * L) * (T * M_u))))

private theorem linear_force_control {m : ℕ} {ν : Measure E4} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (A : Principal) (χ : E4 → ℝ)
    (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → E4 → ℝ)
    (Z : Fin m → Fin 4 → Fin m → Fin 4 → E4 → ℝ)
    (ζ u : Fin m → Fin 4 → E4 → ℝ) {L T M_E M_Z M_ζ M_u : ℝ}
    (hL : 0 ≤ L) (hME : 0 ≤ M_E) (hMZ : 0 ≤ M_Z) (hχ : AEStronglyMeasurable χ ν)
    (hχB : ∀ᵐ x ∂ν, ‖χ x‖ ≤ L)
    (hD : ∀ j, AEStronglyMeasurable (cutoffDeriv χ j) ν)
    (hDB : ∀ j, ∀ᵐ x ∂ν, ‖cutoffDeriv χ j x‖ ≤ L)
    (hE : ∀ c a d j i, AEStronglyMeasurable (E c a d j i) ν ∧
      ∀ᵐ x ∂ν, ‖E c a d j i x‖ ≤ M_E)
    (hZ : ∀ c a d i, AEStronglyMeasurable (Z c a d i) ν ∧ ∀ᵐ x ∂ν, ‖Z c a d i x‖ ≤ M_Z)
    (hζ : ∀ c a, Control ν p (ζ c a) (T * M_ζ))
    (hu : ∀ d i, Control ν p (u d i) (T * M_u)) (c : Fin m) (a : Fin 4) :
    Control ν p (linearForce A χ E Z ζ u c a)
      (linearBudget m (principalBound A) L T M_E M_Z M_ζ M_u) := by
  have hZTerm (d : Fin m) (i : Fin 4) :
      Control ν p (fun x => Z c a d i x * u d i x) (M_Z * (T * M_u)) :=
    control_bdd_mul hMZ (hZ c a d i).1 (hZ c a d i).2 (hu d i)
  have hZSum : Control ν p (fun x => ∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x)
      ((m : ℝ) * (4 * (M_Z * (T * M_u)))) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      control_sum hp (fun d : Fin m => control_sum hp (hZTerm d))
  have hATerm (j i : Fin 4) :
      Control ν p (fun x => A j a i * cutoffDeriv χ j x * u c i x)
        ((principalBound A * L) * (T * M_u)) := by
    refine control_bdd_mul (mul_nonneg (principalBound_nonneg A) hL)
      (aestronglyMeasurable_const.mul (hD j)) ?_ (hu c i)
    filter_upwards [hDB j] with x hx
    rw [norm_mul]
    exact mul_le_mul (principal_le A j a i) hx (norm_nonneg _) (principalBound_nonneg A)
  have hASum : Control ν p
      (fun x => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * cutoffDeriv χ j x * u c i x)
      (4 * (4 * ((principalBound A * L) * (T * M_u)))) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      control_sum hp (fun j : Fin 4 => control_sum hp (hATerm j))
  have hETerm (d : Fin m) (j i : Fin 4) :
      Control ν p (fun x => E c a d j i x * cutoffDeriv χ j x * u d i x)
        ((M_E * L) * (T * M_u)) := by
    refine control_bdd_mul (mul_nonneg hME hL)
      ((hE c a d j i).1.mul (hD j)) ?_ (hu d i)
    filter_upwards [(hE c a d j i).2, hDB j] with x hEx hDx
    rw [norm_mul]
    exact mul_le_mul hEx hDx (norm_nonneg _) hME
  have hESum : Control ν p
      (fun x => ∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * cutoffDeriv χ j x * u d i x)
      ((m : ℝ) * (4 * (4 * ((M_E * L) * (T * M_u))))) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      control_sum hp (fun d : Fin m => control_sum hp (fun j : Fin 4 => control_sum hp (hETerm d j)))
  exact control_sub hp
    (control_add hp (control_bdd_mul hL hχ hχB (control_add hp (hζ c a) hZSum)) hASum) hESum

#eval IO.eprintln "NOT_PASS B412 LINEAR_FORCE"

private def quadraticForce {m : ℕ} (χ : E4 → ℝ)
    (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → E4 → ℝ)
    (u : Fin m → Fin 4 → E4 → ℝ) (c : Fin m) (a : Fin 4) (x : E4) : ℝ :=
  χ x * (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
    q c a d j e i x * u d j x * u e i x)

private def quadraticBudget (m : ℕ) (L M_q M_u : ℝ) : ℝ :=
  L * ((m : ℝ) * (4 * ((m : ℝ) * (4 * (M_q * (M_u * M_u))))))

private theorem quadratic_force_control {m : ℕ} {ν : Measure E4}
    [ENNReal.HolderTriple 12 12 6] (χ : E4 → ℝ)
    (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → E4 → ℝ)
    (u : Fin m → Fin 4 → E4 → ℝ) {L M_q M_u : ℝ}
    (hL : 0 ≤ L) (hMq : 0 ≤ M_q) (hMu : 0 ≤ M_u) (hχ : AEStronglyMeasurable χ ν)
    (hχB : ∀ᵐ x ∂ν, ‖χ x‖ ≤ L)
    (hq : ∀ c a d j e i, AEStronglyMeasurable (q c a d j e i) ν ∧
      ∀ᵐ x ∂ν, ‖q c a d j e i x‖ ≤ M_q)
    (hu : ∀ d i, Control ν 12 (u d i) M_u) (c : Fin m) (a : Fin 4) :
    Control ν 6 (quadraticForce χ q u c a) (quadraticBudget m L M_q M_u) := by
  have hTerm (d : Fin m) (j : Fin 4) (e : Fin m) (i : Fin 4) :
      Control ν 6 (fun x => q c a d j e i x * u d j x * u e i x) (M_q * (M_u * M_u)) := by
    simpa only [mul_assoc] using
      control_bdd_mul hMq (hq c a d j e i).1 (hq c a d j e i).2
        (control_holder_mul hMu (hu d j) (hu e i) : Control ν 6 _ _)
  have hp : 1 ≤ (6 : ℝ≥0∞) := by norm_num
  have hSum : Control ν 6 (fun x => ∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
      q c a d j e i x * u d j x * u e i x)
      ((m : ℝ) * (4 * ((m : ℝ) * (4 * (M_q * (M_u * M_u)))))) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      control_sum hp (fun d : Fin m => control_sum hp
        (fun j : Fin 4 => control_sum hp (fun e : Fin m => control_sum hp (hTerm d j e))))
  exact control_bdd_mul hL hχ hχB hSum

private def budgetConstant (m : ℕ) (A L T : ℝ) : ℝ :=
  1 + L * T + L * (m : ℝ) * 4 * T + 16 * A * L * T + 16 * (m : ℝ) * L * T +
    L * (m : ℝ) * 4 * (m : ℝ) * 4

private theorem budget_pos (m : ℕ) {A L T : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    0 < budgetConstant m A L T := by
  unfold budgetConstant
  positivity

private theorem budgets_le (m : ℕ) {A L T M_E M_Z M_q M_ζ M_u : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hME : 0 ≤ M_E) (hMZ : 0 ≤ M_Z) (hMq : 0 ≤ M_q) (hMζ : 0 ≤ M_ζ) (hMu : 0 ≤ M_u) :
    linearBudget m A L T M_E M_Z M_ζ M_u + quadraticBudget m L M_q M_u ≤
      budgetConstant m A L T * (M_ζ + (1 + M_E + M_Z) * M_u + M_q * M_u ^ 2) := by
  let C := budgetConstant m A L T
  have h0 : 0 ≤ L * T := by positivity
  have h1 : 0 ≤ L * (m : ℝ) * 4 * T := by positivity
  have h2 : 0 ≤ 16 * A * L * T := by positivity
  have h3 : 0 ≤ 16 * (m : ℝ) * L * T := by positivity
  have h4 : 0 ≤ L * (m : ℝ) * 4 * (m : ℝ) * 4 := by positivity
  have hC0 : L * T ≤ C := by dsimp [C, budgetConstant]; linarith only [h1, h2, h3, h4]
  have hC1 : L * (m : ℝ) * 4 * T ≤ C := by dsimp [C, budgetConstant]; linarith only [h0, h2, h3, h4]
  have hC2 : 16 * A * L * T ≤ C := by dsimp [C, budgetConstant]; linarith only [h0, h1, h3, h4]
  have hC3 : 16 * (m : ℝ) * L * T ≤ C := by dsimp [C, budgetConstant]; linarith only [h0, h1, h2, h4]
  have hC4 : L * (m : ℝ) * 4 * (m : ℝ) * 4 ≤ C := by
    dsimp [C, budgetConstant]
    linarith only [h0, h1, h2, h3]
  calc
    _ = (L * T) * M_ζ + (L * (m : ℝ) * 4 * T) * (M_Z * M_u) +
        (16 * A * L * T) * M_u + (16 * (m : ℝ) * L * T) * (M_E * M_u) +
        (L * (m : ℝ) * 4 * (m : ℝ) * 4) * (M_q * M_u ^ 2) := by
          unfold linearBudget quadraticBudget
          ring
    _ ≤ C * M_ζ + C * (M_Z * M_u) + C * M_u + C * (M_E * M_u) + C * (M_q * M_u ^ 2) :=
      add_le_add
        (add_le_add (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hC0 hMζ)
            (mul_le_mul_of_nonneg_right hC1 (mul_nonneg hMZ hMu)))
          (mul_le_mul_of_nonneg_right hC2 hMu))
          (mul_le_mul_of_nonneg_right hC3 (mul_nonneg hME hMu)))
        (mul_le_mul_of_nonneg_right hC4 (mul_nonneg hMq (sq_nonneg _)))
    _ = _ := by change _ = C * _; ring

private def transferConstant (ν : Measure E4) : ℝ :=
  1 + exponentFactor ν 3 ⊤ + exponentFactor ν 3 4 +
    exponentFactor ν 6 ⊤ + exponentFactor ν 6 12

private theorem transferConstant_nonneg (ν : Measure E4) : 0 ≤ transferConstant ν := by
  unfold transferConstant
  exact add_nonneg
    (add_nonneg (add_nonneg (add_nonneg zero_le_one (exponentFactor_nonneg _ _ _))
      (exponentFactor_nonneg _ _ _)) (exponentFactor_nonneg _ _ _))
    (exponentFactor_nonneg _ _ _)

private theorem transfer_factors_le (ν : Measure E4) :
    exponentFactor ν 3 ⊤ ≤ transferConstant ν ∧ exponentFactor ν 3 4 ≤ transferConstant ν ∧
    exponentFactor ν 6 ⊤ ≤ transferConstant ν ∧ exponentFactor ν 6 12 ≤ transferConstant ν := by
  have h1 := exponentFactor_nonneg ν 3 ⊤
  have h2 := exponentFactor_nonneg ν 3 4
  have h3 := exponentFactor_nonneg ν 6 ⊤
  have h4 := exponentFactor_nonneg ν 6 12
  unfold transferConstant
  exact ⟨by linarith only [h2, h3, h4], by linarith only [h1, h3, h4],
    by linarith only [h1, h2, h4], by linarith only [h1, h2, h3]⟩

#eval IO.eprintln "NOT_PASS B412 QUADRATIC_FORCE_AND_UNIFORM_CONSTANT"

theorem original_cutoff_force_lp3_uniform_bound :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      ∀ [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))],
        ∀ (m : ℕ) (K O : Set E4), IsCompact K → IsOpen O → K ⊆ O →
        ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
        ∃ C : ℝ, 0 < C ∧
        ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
          (Z : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
          (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
          (ζ u : Fin m → Fin 4 → E4 → ℝ) (M_E M_Z M_q M_ζ M_u : ℝ),
          0 ≤ M_E → 0 ≤ M_Z → 0 ≤ M_q → 0 ≤ M_ζ → 0 ≤ M_u →
          (∀ c a d j i, ‖E c a d j i‖ ≤ M_E) →
          (∀ c a d i, ‖Z c a d i‖ ≤ M_Z) →
          (∀ c a d j e i, ‖q c a d j e i‖ ≤ M_q) →
          ∀ (hζ : ∀ c a, MemLp (ζ c a) ⊤ (μ.restrict O))
            (hu : ∀ c i, MemLp (u c i) 4 (μ.restrict O)),
          (∀ c a, ‖(hζ c a).toLp (ζ c a)‖ ≤ M_ζ) →
          (∀ c i, ‖(hu c i).toLp (u c i)‖ ≤ M_u) →
            let force := fun (c : Fin m) (a : Fin 4) (x : E4) =>
              χ x * (ζ c a x + (∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x)) +
              (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * u c i x) -
              (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * D χ j x * u d i x);
          ∀ (f : Fin m → Fin 4 → Lp ℝ 3 μ),
            (∀ c a, (fun x : E4 => f c a x) =ᵐ[μ] force c a) →
            ‖f‖ ≤ C * (M_ζ + (1 + M_E + M_Z) * M_u) := by
  intro μ S A D _ _ m K O hK _hO hKO χ hχ hχSupport
  obtain ⟨L, hL, hχBound, hDMeas, hDBound, hOff⟩ := cutoff_data K hK χ hχ hχSupport
  let ν := volume4.restrict K
  letI : IsFiniteMeasure ν := ⟨by
    change (volume4.restrict K) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hνO : ν ≤ volume4.restrict O := Measure.restrict_mono_set volume4 hKO
  have hνVol : ν ≤ volume4 := Measure.restrict_le_self
  let T := transferConstant ν
  have hT : 0 ≤ T := transferConstant_nonneg ν
  let C := budgetConstant m (principalBound A) L T
  have hC : 0 < C := budget_pos m (principalBound_nonneg A) hL hT
  refine ⟨C, hC, ?_⟩
  intro E Z q ζ u M_E M_Z M_q M_ζ M_u hME hMZ hMq hMζ hMu hE hZ hq hζ hu hζNorm huNorm force f hRep
  have hFactors := transfer_factors_le ν
  have hζP (c : Fin m) (a : Fin 4) : Control ν 3 (ζ c a) (T * M_ζ) :=
    control_mono
      (control_restrict_exponent (p := 3) (q := ⊤) (by norm_num) (by norm_num)
        hνO (hζ c a) (hζNorm c a))
      (mul_le_mul_of_nonneg_right hFactors.1 hMζ)
  have huP (c : Fin m) (i : Fin 4) : Control ν 3 (u c i) (T * M_u) :=
    control_mono
      (control_restrict_exponent (p := 3) (q := 4) (by norm_num) (by norm_num)
        hνO (hu c i) (huNorm c i))
      (mul_le_mul_of_nonneg_right hFactors.2.1 hMu)

  have hTargetNonneg : 0 ≤ C * (M_ζ + (1 + M_E + M_Z) * M_u) := by positivity
  refine (pi_norm_le_iff_of_nonneg hTargetNonneg).mpr (fun c =>
    (pi_norm_le_iff_of_nonneg hTargetNonneg).mpr (fun a => ?_))
  have hLin := linear_force_control (p := 3) (m := m) (by norm_num) A χ
    (fun c a d j i x => E c a d j i x) (fun c a d i x => Z c a d i x) ζ u
    hL hME hMZ hχ.continuous.aestronglyMeasurable hχBound hDMeas hDBound
    (fun c a d j i => coefficient_data hνVol (E c a d j i) (hE c a d j i))
    (fun c a d i => coefficient_data hνVol (Z c a d i) (hZ c a d i))
    hζP huP c a
  have hSupp : Function.support (force c a) ⊆ K := by
    intro x hx
    by_contra hxK
    obtain ⟨hχ0, hD0⟩ := hOff x hxK
    have hz : force c a x = 0 := by
      change (∀ j : Fin 4, fderiv ℝ χ x (basis j) = 0) at hD0
      simp [force, D, hχ0, hD0]
    exact Function.mem_support.mp hx hz
  have hLocal : Control ν 3 (force c a)
      (linearBudget m (principalBound A) L T M_E M_Z M_ζ M_u) := hLin
  refine (norm_le_of_supported_rep (f c a) (hRep c a) hSupp hLocal).trans ?_
  simpa [quadraticBudget, C] using
    (budgets_le (M_q := 0) m (principalBound_nonneg A) hL hT hME hMZ le_rfl hMζ hMu)

#eval IO.eprintln "NOT_PASS B412 P3_END"

theorem original_cutoff_force_lp6_uniform_bound :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      ∀ [Fact (1 ≤ (6 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))] [ENNReal.HolderTriple 12 12 6],
        ∀ (m : ℕ) (K O : Set E4), IsCompact K → IsOpen O → K ⊆ O →
        ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
        ∃ C : ℝ, 0 < C ∧
        ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
          (Z : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
          (q : Fin m → Fin 4 → Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ ⊤ μ)
          (ζ u : Fin m → Fin 4 → E4 → ℝ) (M_E M_Z M_q M_ζ M_u : ℝ),
          0 ≤ M_E → 0 ≤ M_Z → 0 ≤ M_q → 0 ≤ M_ζ → 0 ≤ M_u →
          (∀ c a d j i, ‖E c a d j i‖ ≤ M_E) →
          (∀ c a d i, ‖Z c a d i‖ ≤ M_Z) →
          (∀ c a d j e i, ‖q c a d j e i‖ ≤ M_q) →
          ∀ (hζ : ∀ c a, MemLp (ζ c a) ⊤ (μ.restrict O))
            (hu : ∀ c i, MemLp (u c i) 12 (μ.restrict O)),
          (∀ c a, ‖(hζ c a).toLp (ζ c a)‖ ≤ M_ζ) →
          (∀ c i, ‖(hu c i).toLp (u c i)‖ ≤ M_u) →
            let force := fun (c : Fin m) (a : Fin 4) (x : E4) =>
              χ x * (ζ c a x +
                (∑ d : Fin m, ∑ i : Fin 4, Z c a d i x * u d i x) -
                (∑ d : Fin m, ∑ j : Fin 4, ∑ e : Fin m, ∑ i : Fin 4,
                  q c a d j e i x * u d j x * u e i x)) +
              (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * u c i x) -
              (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4, E c a d j i x * D χ j x * u d i x);
          ∀ (f : Fin m → Fin 4 → Lp ℝ 6 μ),
            (∀ c a, (fun x : E4 => f c a x) =ᵐ[μ] force c a) →
            ‖f‖ ≤ C * (M_ζ + (1 + M_E + M_Z) * M_u + M_q * M_u ^ 2) := by
  intro μ S A D _ _ _ m K O hK _hO hKO χ hχ hχSupport
  obtain ⟨L, hL, hχBound, hDMeas, hDBound, hOff⟩ := cutoff_data K hK χ hχ hχSupport
  let ν := volume4.restrict K
  letI : IsFiniteMeasure ν := ⟨by
    change (volume4.restrict K) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hνO : ν ≤ volume4.restrict O := Measure.restrict_mono_set volume4 hKO
  have hνVol : ν ≤ volume4 := Measure.restrict_le_self
  let T := transferConstant ν
  have hT : 0 ≤ T := transferConstant_nonneg ν
  let C := budgetConstant m (principalBound A) L T
  have hC : 0 < C := budget_pos m (principalBound_nonneg A) hL hT
  refine ⟨C, hC, ?_⟩
  intro E Z q ζ u M_E M_Z M_q M_ζ M_u hME hMZ hMq hMζ hMu hE hZ hq hζ hu hζNorm huNorm force f hRep
  have hFactors := transfer_factors_le ν
  have hζP (c : Fin m) (a : Fin 4) : Control ν 6 (ζ c a) (T * M_ζ) :=
    control_mono
      (control_restrict_exponent (p := 6) (q := ⊤) (by norm_num) (by norm_num)
        hνO (hζ c a) (hζNorm c a))
      (mul_le_mul_of_nonneg_right hFactors.2.2.1 hMζ)
  have huP (c : Fin m) (i : Fin 4) : Control ν 6 (u c i) (T * M_u) :=
    control_mono
      (control_restrict_exponent (p := 6) (q := 12) (by norm_num) (by norm_num)
        hνO (hu c i) (huNorm c i))
      (mul_le_mul_of_nonneg_right hFactors.2.2.2 hMu)
  have hu12 (d : Fin m) (i : Fin 4) : Control ν 12 (u d i) M_u :=
    control_restrict_same hνO (hu d i) (huNorm d i)
  have hTargetNonneg : 0 ≤ C * (M_ζ + (1 + M_E + M_Z) * M_u + M_q * M_u ^ 2) := by positivity
  refine (pi_norm_le_iff_of_nonneg hTargetNonneg).mpr (fun c =>
    (pi_norm_le_iff_of_nonneg hTargetNonneg).mpr (fun a => ?_))
  have hLin := linear_force_control (p := 6) (m := m) (by norm_num) A χ
    (fun c a d j i x => E c a d j i x) (fun c a d i x => Z c a d i x) ζ u
    hL hME hMZ hχ.continuous.aestronglyMeasurable hχBound hDMeas hDBound
    (fun c a d j i => coefficient_data hνVol (E c a d j i) (hE c a d j i))
    (fun c a d i => coefficient_data hνVol (Z c a d i) (hZ c a d i))
    hζP huP c a
  have hSupp : Function.support (force c a) ⊆ K := by
    intro x hx
    by_contra hxK
    obtain ⟨hχ0, hD0⟩ := hOff x hxK
    have hz : force c a x = 0 := by
      change (∀ j : Fin 4, fderiv ℝ χ x (basis j) = 0) at hD0
      simp [force, D, hχ0, hD0]
    exact Function.mem_support.mp hx hz
  have hQuad := quadratic_force_control (m := m) χ (fun c a d j e i x => q c a d j e i x) u
    hL hMq hMu hχ.continuous.aestronglyMeasurable hχBound
    (fun c a d j e i => coefficient_data hνVol (q c a d j e i) (hq c a d j e i))
    hu12 c a
  have hLocal : Control ν 6 (force c a)
      (linearBudget m (principalBound A) L T M_E M_Z M_ζ M_u + quadraticBudget m L M_q M_u) := by
    have hEq : force c a = fun x =>
        linearForce A χ (fun c a d j i x => E c a d j i x) (fun c a d i x => Z c a d i x) ζ u c a x -
          quadraticForce χ (fun c a d j e i x => q c a d j e i x) u c a x := by
      funext x
      dsimp only [force, linearForce, quadraticForce, cutoffDeriv, D]
      ring
    rw [hEq]
    exact control_sub (by norm_num) hLin hQuad
  exact (norm_le_of_supported_rep (f c a) (hRep c a) hSupp hLocal).trans
    (budgets_le m (principalBound_nonneg A) hL hT hME hMZ hMq hMζ hMu)

#eval IO.eprintln "NOT_PASS B412 SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePhysicalCutoffForceBounds
