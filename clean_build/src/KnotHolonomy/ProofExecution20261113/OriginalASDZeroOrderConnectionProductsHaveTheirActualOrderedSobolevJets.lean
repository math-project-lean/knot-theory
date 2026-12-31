import KnotHolonomy.ProofExecution20261113.OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredOrderedJetsMultiplyByTheActualSmoothScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private def phase (stage : String) : IO Unit := do
  let msg := s!"B1429:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d179e9cbe62f_B1429_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd phase "ACTUAL_IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Word := List (Fin 4)
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)
private abbrev D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) : E4 → F := fun x => fderiv ℝ f x (dir i)
private abbrev WD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Word) (f : E4 → F) : E4 → F := w.foldr D f
private def splitWord (w : Word) : List (Word × Word) :=
  w.foldr (fun i s => (s.map fun p => (i :: p.1,p.2)) ++ (s.map fun p => (p.1,i :: p.2))) [([],[])]

private theorem split_length_eq (w : Word) (p : Word × Word) (hp : p ∈ splitWord w) :
    p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    have he : p = ([],[]) := List.mem_singleton.mp hp
    rw [he]
    rfl
  | cons i w ih =>
    change p ∈ (splitWord w).map (fun q => (i :: q.1,q.2)) ++
      (splitWord w).map (fun q => (q.1,i :: q.2)) at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have h := ih q hq
      simp only [List.length_cons]
      omega
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have h := ih q hq
      simp only [List.length_cons]
      omega

private theorem split_count (w : Word) : (splitWord w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change ((splitWord w).map (fun q => (i :: q.1,q.2)) ++
      (splitWord w).map (fun q => (q.1,i :: q.2))).length = 2^(w.length+1)
    simp only [List.length_append,List.length_map,ih,pow_succ,Nat.mul_two]

private theorem d_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem wd_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (w : Word) : ContDiff ℝ ∞ (WD w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact d_smooth ih i

private theorem wd_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) (w : Word) : tsupport (WD w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih => exact (tsupport_fderiv_apply_subset ℝ (dir i)).trans ih

private theorem wd_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : HasCompactSupport f) (w : Word) : HasCompactSupport (WD w f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (wd_support _ _)

private theorem wd_append {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : Word) (f : E4 → F) : WD (a ++ b) f = WD a (WD b f) := List.foldr_append

private theorem wd_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E4 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : Word) :
    WD w (f - g) = WD w f - WD w g := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change D i (WD w (f-g)) = D i (WD w f) - D i (WD w g)
    rw [ih]
    funext x
    exact congrArg (fun R : E4 →L[ℝ] F => R (dir i))
      (fderiv_fun_sub ((wd_smooth hf w).differentiable (by simp) x)
        ((wd_smooth hg w).differentiable (by simp) x))

private def wordMass (n : ℕ) (f : Word → ℝ) : ℝ :=
  ∑ k : Fin (n+1), ∑ j : Fin k.val → Fin 4, f (List.ofFn j)

private theorem wordMass_nonneg (n : ℕ) {f : Word → ℝ} (hf : ∀ w, 0 ≤ f w) :
    0 ≤ wordMass n f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _

private theorem word_le_mass (n : ℕ) (f : Word → ℝ) (hf : ∀ w, 0 ≤ f w)
    (w : Word) (hw : w.length ≤ n) : f w ≤ wordMass n f := by
  let k : Fin (n+1) := ⟨w.length,Nat.lt_succ_of_le hw⟩
  have h₁ : f (List.ofFn w.get) ≤ ∑ j : Fin k.val → Fin 4, f (List.ofFn j) :=
    Finset.single_le_sum (f := fun j : Fin k.val → Fin 4 => f (List.ofFn j))
      (fun j _ => hf _) (Finset.mem_univ w.get)
  rw [List.ofFn_get] at h₁
  exact h₁.trans (Finset.single_le_sum
    (f := fun k : Fin (n+1) => ∑ j : Fin k.val → Fin 4, f (List.ofFn j))
    (fun k _ => Finset.sum_nonneg fun j _ => hf _) (Finset.mem_univ k))

private theorem wordMass_tendsto {I : Type*} {l : Filter I} {f : Word → I → ℝ} {g : Word → ℝ}
    (n : ℕ) (h : ∀ w, w.length ≤ n → Tendsto (f w) l (𝓝 (g w))) :
    Tendsto (fun i => wordMass n (fun w => f w i)) l (𝓝 (wordMass n g)) := by
  unfold wordMass
  exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun j _ => h _ (by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ k.isLt)

private def smoothLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Lp F p μ :=
  (hf.continuous.memLp_of_hasCompactSupport hc).toLp f

private theorem smoothLp_read {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (fun x => smoothLp μ p f hf hc x) =ᵐ[μ] f :=
  (hf.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp

private theorem smoothLp_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ‖smoothLp μ p f hf hc‖ = (eLpNorm f p μ).toReal := by
  unfold smoothLp
  exact Lp.norm_toLp _ _

private abbrev jetLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : Word) : Lp F p μ :=
  smoothLp μ p (WD w f) (wd_smooth hf w) (wd_compact hc w)

private theorem jetLp_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞)
    {f g : E4 → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) (hd : HasCompactSupport g) (w : Word) :
    jetLp μ p (f-g) (hf.sub hg) (hc.sub hd) w = jetLp μ p f hf hc w - jetLp μ p g hg hd w := by
  apply Lp.ext
  filter_upwards [smoothLp_read μ p (WD w (f-g)) (wd_smooth (hf.sub hg) w) (wd_compact (hc.sub hd) w),
    smoothLp_read μ p (WD w f) (wd_smooth hf w) (wd_compact hc w),
    smoothLp_read μ p (WD w g) (wd_smooth hg w) (wd_compact hd w),
    Lp.coeFn_sub (jetLp μ p f hf hc w) (jetLp μ p g hg hd w)] with x h0 h1 h2 h3
  exact h0.trans ((congrFun (wd_sub hf hg w) x).trans (h3.trans
    (congrArg₂ (· - ·) h1 h2)).symm)

run_cmd phase "ORDERED_JET_READS_AND_SPLIT_MULTIPLICITIES"

private inductive Slot where
  | l2
  | l4
  | linfty

private def Slot.exponent : Slot → ℝ≥0∞
  | .l2 => 2
  | .l4 => 4
  | .linfty => ⊤

private def Slot.cost : Slot → ℕ
  | .l2 => 0
  | .l4 => 1
  | .linfty => 4

local instance (q : Slot) : Fact (1 ≤ q.exponent) := ⟨by
  cases q <;> norm_num [Slot.exponent]⟩

private theorem norm_operator_four {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E4 →L[ℝ] F) : ‖L‖ ≤ ∑ i : Fin 4, ‖L (dir i)‖ := by
  have nonneg : 0 ≤ ∑ i : Fin 4, ‖L (dir i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply L.opNorm_le_bound nonneg
  intro v
  have hv : (∑ i : Fin 4, v.ofLp i • dir i) = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  have hL : L v = ∑ i : Fin 4, v.ofLp i • L (dir i) :=
    (congrArg L hv.symm).trans (by simp only [map_sum,map_smul])
  rw [hL,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _))

run_cmd phase "LITERAL_COORDINATE_OPERATOR_NORM"

set_option linter.unusedTactic false in
set_option maxHeartbeats 900000 in
private theorem compact_l4_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : Set E4} (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hFour : ∀ f : E4 → F, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm f 4 volume ≤ C * eLpNorm (fderiv ℝ f) 2 volume)
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hB : tsupport f ⊆ B) :
    ‖smoothLp (volume.restrict B) 4 f hf hc‖ ≤
      C.toReal * ∑ i : Fin 4, ‖jetLp (volume.restrict B) 2 f hf hc [i]‖ := by
  let μ : Measure E4 := volume.restrict B
  let ν : Measure E4 := volume
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have hPart (i : Fin 4) : AEStronglyMeasurable (D i f) ν :=
    (d_smooth hf i).continuous.aestronglyMeasurable
  have hSum : eLpNorm (fun x => ∑ i : Fin 4, ‖D i f x‖) 2 ν ≤
      ∑ i : Fin 4, eLpNorm (D i f) 2 ν := by
    let h (i : Fin 4) (x : E4) : ℝ := ‖D i f x‖
    have he : (fun x => ∑ i : Fin 4, ‖D i f x‖) = ∑ i : Fin 4, h i := by
      funext x
      simp only [Finset.sum_apply,h]
    rw [he]
    exact (eLpNorm_sum_le (μ := ν) (p := 2) (s := Finset.univ)
      (f := h) (by norm_num)).trans_eq
      (Finset.sum_congr rfl fun i _ => eLpNorm_norm (D i f) (hPart i))
  have hmD : AEStronglyMeasurable (fderiv ℝ f) ν := hd.continuous.aestronglyMeasurable
  have hPt (x : E4) : ‖fderiv ℝ f x‖ ≤ ∑ i : Fin 4, ‖D i f x‖ :=
    norm_operator_four (fderiv ℝ f x)
  have hDeriv : eLpNorm (fderiv ℝ f) 2 ν ≤ ∑ i : Fin 4, eLpNorm (D i f) 2 ν :=
    (eLpNorm_mono_ae_real (p := 2) hmD (Eventually.of_forall hPt)).trans hSum
  run_tac liftM (phase "COMPACT_H1_OPERATOR_L2_FROM_COORDINATES")
  have hRestr (i : Fin 4) : eLpNorm (D i f) 2 ν = eLpNorm (D i f) 2 μ := by
    have hSupp : Function.support (D i f) ⊆ B := fun x hx =>
      hB ((wd_support f [i]) (subset_closure hx))
    exact (eLpNorm_restrict_eq_of_support_subset (p := 2) (hPart i) hSupp).symm
  run_tac liftM (phase "COMPACT_H1_EACH_COORDINATE_RESTRICTS_TO_ITS_SUPPORT")
  have hFirst : eLpNorm f 4 μ ≤ eLpNorm f 4 ν :=
    eLpNorm_mono_measure f Measure.restrict_le_self
  have hSecond : eLpNorm f 4 ν ≤ C * eLpNorm (fderiv ℝ f) 2 ν := hFour f hf hc
  have hThird : eLpNorm (fderiv ℝ f) 2 ν ≤ ∑ i : Fin 4, eLpNorm (D i f) 2 μ :=
    hDeriv.trans_eq (Finset.sum_congr rfl fun i _ => hRestr i)
  have hNorm : eLpNorm f 4 μ ≤ C * ∑ i : Fin 4, eLpNorm (D i f) 2 μ :=
    hFirst.trans (hSecond.trans (mul_le_mul_of_nonneg_left hThird (zero_le : (0 : ℝ≥0∞) ≤ C)))
  run_tac liftM (phase "COMPACT_H1_RESTRICTED_ENNREAL_INEQUALITY")
  have hPartFin (i : Fin 4) : eLpNorm (D i f) 2 μ ≠ ⊤ :=
    by
      have hSlot : MemLp (D i f) 2 μ :=
        (d_smooth hf i).continuous.memLp_of_hasCompactSupport (wd_compact hc [i])
      exact hSlot.eLpNorm_ne_top
  have hFin : C * (∑ i : Fin 4, eLpNorm (D i f) 2 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top hC (ENNReal.sum_ne_top.mpr fun i _ => hPartFin i)
  have hSumReal : (∑ i : Fin 4, eLpNorm (D i f) 2 μ).toReal =
      ∑ i : Fin 4, ‖jetLp μ 2 f hf hc [i]‖ := by
    rw [ENNReal.toReal_sum (fun i _ => hPartFin i)]
    apply Finset.sum_congr rfl
    intro i _
    exact (smoothLp_norm μ 2 (D i f) (d_smooth hf i) (wd_compact hc [i])).symm
  calc
    _ = (eLpNorm f 4 μ).toReal := smoothLp_norm μ 4 f hf hc
    _ ≤ (C * ∑ i : Fin 4, eLpNorm (D i f) 2 μ).toReal := ENNReal.toReal_mono hFin hNorm
    _ = _ := (ENNReal.toReal_mul).trans (congrArg (fun x => C.toReal * x) hSumReal)

run_cmd phase "ACTUAL_COMPACT_H1_ESTIMATE"

private abbrev ftcWord : Word := [3,2,1,0]

private theorem grid_dir_eq (i : Fin 4) :
    originalModelFourCoordinateDirections i.val = dir i := by
  rw [originalModelFourCoordinateDirections,original_four_coordinate_to_model_value,
    originalFourCoordinateDirections]
  have h : (⟨i.val % 4,Nat.mod_lt i.val (by decide)⟩ : Fin 4) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [h]
  rfl

set_option maxHeartbeats 1800000 in
private theorem grid_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E4 → F) :
    originalFixedDirectionalIterate (fun _ => F) E4 originalModelFourCoordinateDirections f 4 =
      WD ftcWord f := by
  have h0 : originalModelFourCoordinateDirections 0 = dir 0 := grid_dir_eq (0 : Fin 4)
  have h1 : originalModelFourCoordinateDirections 1 = dir 1 := grid_dir_eq (1 : Fin 4)
  have h2 : originalModelFourCoordinateDirections 2 = dir 2 := grid_dir_eq (2 : Fin 4)
  have h3 : originalModelFourCoordinateDirections 3 = dir 3 := grid_dir_eq (3 : Fin 4)
  simp only [originalFixedDirectionalIterate,h0,h1,h2,h3]
  rfl

run_cmd phase "LITERAL_FOUR_DIRECTION_WORD"

set_option maxHeartbeats 900000 in
private theorem compact_linf_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {B : Set E4} (hBfin : (volume : Measure E4) B ≠ ⊤)
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hB : tsupport f ⊆ B) :
    ‖smoothLp (volume.restrict B) ⊤ f hf hc‖ ≤
      (((volume : Measure E4) B) ^ (1/2 : ℝ)).toReal *
        ‖jetLp (volume.restrict B) 2 f hf hc ftcWord‖ := by
  let μ : Measure E4 := volume.restrict B
  let c : ℝ≥0∞ := ((volume : Measure E4) B) ^ (1/2 : ℝ)
  let N : ℝ≥0∞ := eLpNorm (WD ftcWord f) 2 μ
  have hN : N ≠ ⊤ := ((wd_smooth hf ftcWord).continuous.memLp_of_hasCompactSupport
    (wd_compact hc ftcWord)).eLpNorm_ne_top
  have hC : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBfin
  have hFin : N * c ≠ ⊤ := ENNReal.mul_ne_top hN hC
  have hPt (x : E4) : ‖f x‖ₑ ≤ N * c := by
    have h := original_model_four_grid_local_L2_point_bound (fun _ => F) f hf hc B hB x
    rw [grid_eq] at h
    exact h
  have hEss : eLpNorm f ⊤ μ ≤ N * c := by
    rw [eLpNorm_exponent_top hf.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound (Eventually.of_forall hPt)
  rw [smoothLp_norm]
  have h := ENNReal.toReal_mono hFin hEss
  rw [ENNReal.toReal_mul,mul_comm] at h
  simpa only [c,N,jetLp,smoothLp_norm] using h

run_cmd phase "ACTUAL_COMPACT_FTC_ESTIMATE"

set_option maxHeartbeats 900000 in
private theorem smooth_slot_estimate {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {B : Set E4} (hBfin : (volume : Measure E4) B ≠ ⊤)
    (H : ℝ≥0∞) (hH : H ≠ ⊤)
    (hH1 : ∀ f : E4 → F, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm f 4 volume ≤ H * eLpNorm (fderiv ℝ f) 2 volume)
    (C : ℝ) (hC2 : 1 ≤ C) (hC4 : H.toReal * 4 ≤ C)
    (hCinf : (((volume : Measure E4) B) ^ (1/2 : ℝ)).toReal ≤ C)
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hB : tsupport f ⊆ B)
    (n : ℕ) (w : Word) (slot : Slot) (hw : w.length + slot.cost ≤ n) :
    ‖jetLp (volume.restrict B) slot.exponent f hf hc w‖ ≤
      C * wordMass n (fun t => ‖jetLp (volume.restrict B) 2 f hf hc t‖) := by
  let mass := wordMass n (fun t => ‖jetLp (volume.restrict B) 2 f hf hc t‖)
  have hmass : 0 ≤ mass := wordMass_nonneg _ (fun _ => norm_nonneg _)
  cases slot with
  | l2 =>
    change ‖jetLp (volume.restrict B) 2 f hf hc w‖ ≤ C * mass
    exact (word_le_mass _ _ (fun _ => norm_nonneg _) w (by simpa [Slot.cost] using hw)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC2 hmass)
  | l4 =>
    change ‖jetLp (volume.restrict B) 4 f hf hc w‖ ≤ C * mass
    have h₁ := compact_l4_bound H hH hH1 (WD w f)
      (wd_smooth hf w) (wd_compact hc w) ((wd_support f w).trans hB)
    have hEach (i : Fin 4) :
        ‖jetLp (volume.restrict B) 2 (WD w f) (wd_smooth hf w) (wd_compact hc w) [i]‖ ≤ mass := by
      change ‖jetLp (volume.restrict B) 2 f hf hc (i :: w)‖ ≤ mass
      apply word_le_mass _ _ (fun _ => norm_nonneg _)
      simpa only [List.length_cons,Slot.cost] using hw
    have hSum : (∑ i : Fin 4, ‖jetLp (volume.restrict B) 2 (WD w f)
      (wd_smooth hf w) (wd_compact hc w) [i]‖) ≤ 4 * mass := by
      refine (Finset.sum_le_sum fun i _ => hEach i).trans_eq ?_
      simp
    exact h₁.trans ((mul_le_mul_of_nonneg_left hSum ENNReal.toReal_nonneg).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC4 hmass))
  | linfty =>
    change ‖jetLp (volume.restrict B) ⊤ f hf hc w‖ ≤ C * mass
    have h₁ := compact_linf_bound hBfin (WD w f)
      (wd_smooth hf w) (wd_compact hc w) ((wd_support f w).trans hB)
    have he : ‖jetLp (volume.restrict B) 2 (WD w f) (wd_smooth hf w) (wd_compact hc w) ftcWord‖ ≤ mass := by
      have h := word_le_mass n (fun t => ‖jetLp (volume.restrict B) 2 f hf hc t‖)
        (fun _ => norm_nonneg _) (ftcWord ++ w) (by
          simp only [List.length_append,Slot.cost] at hw ⊢
          change 4 + w.length ≤ n
          omega)
      simp only [jetLp,wd_append] at h ⊢
      exact h
    exact h₁.trans ((mul_le_mul_of_nonneg_left he ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_right hCinf hmass))

run_cmd phase "ACTUAL_H1_L4_AND_FOUR_DIRECTION_POINT_BOUNDS"

private theorem upgrade_slot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {B : Set E4} {n : ℕ}
    (v : ℕ → E4 → F) (hs : ∀ k, ContDiff ℝ ∞ (v k)) (hc : ∀ k, HasCompactSupport (v k))
    (hB : ∀ k, tsupport (v k) ⊆ B)
    (localJets : Word → Lp F 2 (volume.restrict B))
    (hBase : ∀ w, w.length ≤ n →
      Tendsto (fun k => jetLp (volume.restrict B) 2 (v k) (hs k) (hc k) w) atTop (𝓝 (localJets w)))
    (C : ℝ)
    (hEst : ∀ (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f),
      tsupport f ⊆ B → ∀ (w : Word) (q : Slot), w.length + q.cost ≤ n →
        ‖jetLp (volume.restrict B) q.exponent f hf hfc w‖ ≤
          C * wordMass n (fun z => ‖jetLp (volume.restrict B) 2 f hf hfc z‖))
    (w : Word) (q : Slot) (hw : w.length + q.cost ≤ n) :
    ∃ u : Lp F q.exponent (volume.restrict B),
      (fun x => u x) =ᵐ[volume.restrict B] (fun x => localJets w x) ∧
      Tendsto (fun k => jetLp (volume.restrict B) q.exponent (v k) (hs k) (hc k) w) atTop (𝓝 u) ∧
      ‖u‖ ≤ C * wordMass n (fun z => ‖localJets z‖) := by
  let μ : Measure E4 := volume.restrict B
  let data (j : Word) (k : ℕ) : Lp F 2 μ := jetLp μ 2 (v k) (hs k) (hc k) j
  let val (k : ℕ) : Lp F q.exponent μ := jetLp μ q.exponent (v k) (hs k) (hc k) w
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b,0)).mono (fun _ h => h.1)
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (0,b)).mono (fun _ h => h.2)
  have hDifference (z : Word) (hz : z.length ≤ n) :
      Tendsto (fun k : ℕ × ℕ => ‖data z k.1 - data z k.2‖) atTop (𝓝 0) := by
    have h : Tendsto (data z) atTop (𝓝 (localJets z)) := hBase z hz
    simpa only [sub_self,norm_zero,Function.comp_apply] using ((h.comp hfst).sub (h.comp hsnd)).norm
  have hSum : Tendsto (fun k : ℕ × ℕ => wordMass n (fun z => ‖data z k.1 - data z k.2‖))
      atTop (𝓝 0) := by
    simpa only [wordMass,Finset.sum_const_zero] using wordMass_tendsto n hDifference
  have hDist (k : ℕ × ℕ) : dist (val k.1) (val k.2) ≤
      C * wordMass n (fun z => ‖data z k.1 - data z k.2‖) := by
    have hSupp := (tsupport_sub (v k.1) (v k.2)).trans (union_subset (hB k.1) (hB k.2))
    have h := hEst (v k.1-v k.2) ((hs _).sub (hs _)) ((hc _).sub (hc _)) hSupp w q hw
    have hE : wordMass n (fun z => ‖jetLp μ 2 (v k.1-v k.2)
        ((hs _).sub (hs _)) ((hc _).sub (hc _)) z‖) =
          wordMass n (fun z => ‖data z k.1 - data z k.2‖) := by
      unfold wordMass
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        congrArg norm (jetLp_sub μ 2 (hs k.1) (hs k.2) (hc k.1) (hc k.2) (List.ofFn a))
    change ‖jetLp μ q.exponent (v k.1-v k.2) ((hs _).sub (hs _))
      ((hc _).sub (hc _)) w‖ ≤ _ at h
    rw [hE] at h
    rw [dist_eq_norm, ← jetLp_sub μ q.exponent (hs k.1) (hs k.2) (hc k.1) (hc k.2) w]
    exact h
  have hCauchy : CauchySeq val := cauchySeq_iff_tendsto_dist_atTop_0.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hSum)
      (fun _ => dist_nonneg) hDist)
  obtain ⟨out,hOut⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hRead (k : ℕ) : (fun x => data w k x) =ᵐ[μ] (fun x => val k x) :=
    (smoothLp_read μ 2 _ _ _).trans (smoothLp_read μ q.exponent _ _ _).symm
  have hSeen : (fun x => out x) =ᵐ[μ] (fun x => localJets w x) :=
    tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_Lp hOut)
      (TendstoInMeasure.congr hRead EventuallyEq.rfl
        (tendstoInMeasure_of_tendsto_Lp (hBase w (by omega))))
  refine ⟨out,hSeen,hOut,?_⟩
  have hMass := wordMass_tendsto n (fun z hz => (hBase z hz).norm)
  exact le_of_tendsto_of_tendsto' hOut.norm ((tendsto_const_nhds (x := C)).mul hMass)
    (fun k => hEst (v k) (hs k) (hc k) (hB k) w q hw)

private theorem restrict_read_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ ν : Measure E4} (h : ν ≤ μ) :
    ∃ R : Lp F 2 μ →L[ℝ] Lp F 2 ν,
      (∀ f : Lp F 2 μ, (fun x => R f x) =ᵐ[ν] fun x => f x) ∧
      ∀ f : Lp F 2 μ, ‖R f‖ ≤ ‖f‖ := by
  have h' : ν ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using h
  let R : Lp F 2 μ →L[ℝ] Lp F 2 ν := Lp.LpToLpOfMeasureLeSMul (by simp) h'
  have hR : ‖R‖ ≤ 1 := by
    simpa only [R,ENNReal.toReal_one,Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := F) (p := 2) (by simp) h')
  refine ⟨R,fun f => Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) h' f,fun f => ?_⟩
  exact (R.le_opNorm f).trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hR (norm_nonneg f)))

private theorem wordMass_bound (n : ℕ) {f : Word → ℝ} (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ w, w.length ≤ n → f w ≤ M) :
    wordMass n f ≤ (1 + wordMass n (fun _ => 1)) * M := by
  have hs : wordMass n f ≤ wordMass n (fun _ => M) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ =>
      h _ (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ j.isLt)
  have he : wordMass n (fun _ => M) = wordMass n (fun _ => 1) * M := by
    simp only [wordMass,Finset.sum_mul,one_mul]
  rw [he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM)

run_cmd phase "STRONG_SAME_SLOT_LIMITS_AND_ACTUAL_L2_RESTRICTION"

private inductive Allocation where
  | linftyL2
  | l4L4

private def Allocation.left : Allocation → Slot
  | .linftyL2 => .linfty
  | .l4L4 => .l4

private def Allocation.right : Allocation → Slot
  | .linftyL2 => .l2
  | .l4L4 => .l4

open scoped NNReal

local instance : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹+(4 : ℝ≥0)⁻¹=(2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add,ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two,ENNReal.coe_ofNat] using h⟩

local instance (s : Allocation) : ENNReal.HolderTriple s.left.exponent s.right.exponent 2 := by
  cases s with
  | linftyL2 => exact ENNReal.HolderTriple.symm (hpqr := ENNReal.HolderTriple.instInfty 2)
  | l4L4 => change ENNReal.HolderTriple 4 4 2; infer_instance

private theorem allocation_zero (s m : ℕ) (hs : 4 ≤ s) (hm : m < s)
    (w : Word) (hw : w.length ≤ m) (p : Word × Word) (hp : p ∈ splitWord w) :
    ∃ q : Allocation, p.1.length + q.left.cost ≤ s ∧ p.2.length + q.right.cost ≤ m := by
  have h := split_length_eq w p hp
  by_cases h0 : p.1.length = 0
  · refine ⟨.linftyL2, ?_, ?_⟩
    all_goals simp only [Allocation.left,Allocation.right,Slot.cost]
    all_goals omega
  · refine ⟨.l4L4, ?_, ?_⟩
    all_goals simp only [Allocation.left,Allocation.right,Slot.cost]
    all_goals omega

section Bilinear

variable {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]
  [NormedSpace ℝ A] [NormedSpace ℝ B] [NormedSpace ℝ C]

private theorem prod_support (T : A →L[ℝ] B →L[ℝ] C) (f : E4 → A) (g : E4 → B) :
    tsupport (fun x => T (f x) (g x)) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  change T (f x) (g x) = 0
  rw [image_eq_zero_of_notMem_tsupport h,map_zero,zero_apply]

private theorem bilinear_derivative (T : A →L[ℝ] B →L[ℝ] C)
    {f : E4 → A} {g : E4 → B} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin 4) (x : E4) :
    D i (fun y => T (f y) (g y)) x = T (D i f x) (g x) + T (f x) (D i g x) := by
  have hT := T.hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)
  have h := (hT.clm_apply ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv
  have h' := congrArg (fun d : E4 →L[ℝ] C => d (dir i)) h
  simpa [D,add_comm] using h'

private theorem list_sum_add_map {I F : Type*} [AddCommMonoid F]
    (s : List I) (f g : I → F) :
    (s.map (fun i => f i + g i)).sum = (s.map f).sum + (s.map g).sum := by
  induction s with
  | nil => simp
  | cons x s ih => simp only [List.map_cons,List.sum_cons,ih]; abel

private theorem hasFDerivAt_list_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : List ι) (f : ι → E4 → F) (df : ι → E4 →L[ℝ] F) (x : E4)
    (hf : ∀ p ∈ s, HasFDerivAt (f p) (df p) x) :
    HasFDerivAt (fun y => (s.map fun p => f p y).sum) (s.map df).sum x := by
  induction s with
  | nil => simpa using hasFDerivAt_const (0 : F) x
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf a List.mem_cons_self).add (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private theorem list_sum_clm_apply {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : List ι) (df : ι → E4 →L[ℝ] F) (v : E4) :
    (s.map df).sum v = (s.map fun p => df p v).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, ih]

private theorem d_list_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : List ι) (f : ι → E4 → F) (hf : ∀ p ∈ s, ContDiff ℝ ∞ (f p)) (i : Fin 4) (x : E4) :
    D i (fun y => (s.map fun p => f p y).sum) x =
      (s.map fun p => D i (f p) x).sum := by
  have h := hasFDerivAt_list_sum s f (fun p => fderiv ℝ (f p) x) x
    (fun p hp => ((hf p hp).differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (fun y => (s.map fun p => f p y).sum) x (dir i) = _
  rw [h.fderiv, list_sum_clm_apply]

private theorem smooth_leibniz (T : A →L[ℝ] B →L[ℝ] C)
    {f : E4 → A} {g : E4 → B} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (w : Word) (x : E4) :
    WD w (fun y => T (f y) (g y)) x =
      ((splitWord w).map fun p => T (WD p.1 f x) (WD p.2 g x)).sum := by
  induction w generalizing x with
  | nil => simp [splitWord]
  | cons i w ih =>
    let terms (p : Word × Word) : E4 → C := fun y => T (WD p.1 f y) (WD p.2 g y)
    have hTerms (p : Word × Word) : ContDiff ℝ ∞ (terms p) :=
      (T.contDiff.comp (wd_smooth hf p.1)).clm_apply (wd_smooth hg p.2)
    change D i (WD w (fun y => T (f y) (g y))) x = _
    rw [show WD w (fun y => T (f y) (g y)) = fun y => ((splitWord w).map fun p => terms p y).sum
      from funext ih, d_list_sum _ _ (fun p _ => hTerms p)]
    have hDeriv (p : Word × Word) :
        D i (terms p) x = terms (i :: p.1,p.2) x + terms (p.1,i :: p.2) x :=
      bilinear_derivative T (wd_smooth hf p.1) (wd_smooth hg p.2) i x
    change ((splitWord w).map fun p => D i (terms p) x).sum =
      (((splitWord w).map (fun p => (i :: p.1,p.2)) ++
        (splitWord w).map (fun p => (p.1,i :: p.2))).map fun p => terms p x).sum
    simp only [hDeriv,List.map_append,List.sum_append,List.map_map,list_sum_add_map]
    rfl

end Bilinear

private theorem coe_sumLp {I F : Type*} [NormedAddCommGroup F]
    {μ : Measure E4} (s : List I) (f : I → Lp F 2 μ) (a : I → E4 → F)
    (h : ∀ i ∈ s, (fun x => f i x) =ᵐ[μ] a i) :
    (fun x => (s.map f).sum x) =ᵐ[μ] fun x => (s.map fun i => a i x).sum := by
  induction s with
  | nil => exact Lp.coeFn_zero F 2 μ
  | cons i s ih =>
    simp only [List.map_cons,List.sum_cons]
    filter_upwards [Lp.coeFn_add (f i) (s.map f).sum,h i List.mem_cons_self,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))] with x e fi rest
    exact e.trans (congrArg₂ (· + ·) fi rest)

private theorem tendsto_sumList {I F : Type*} [AddCommMonoid F] [TopologicalSpace F] [ContinuousAdd F]
    (s : List I) (f : I → ℕ → F) (a : I → F)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => (s.map fun i => f i n).sum) atTop (𝓝 ((s.map a).sum)) := by
  induction s with
  | nil => exact tendsto_const_nhds
  | cons i s ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem norm_sumList_bound {I F : Type*} [SeminormedAddCommGroup F]
    (s : List I) (f : I → F) (M : ℝ) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(s.map f).sum‖ ≤ (s.length : ℝ) * M := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact (norm_add_le _ _).trans (by linarith)

run_cmd phase "EXACT_BILINEAR_LEIBNIZ_AND_TWO_SLOT_ALLOCATIONS"

private abbrev SlotLimits {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ ν : Measure E4) (N : ℕ) (v : ℕ → E4 → F) (a : Word → E4 → F) (M : ℝ) :=
  ∀ (q : Slot) (w : Word), w.length + q.cost ≤ N →
    ∃ value : Lp F q.exponent μ, ∃ seq : ℕ → Lp F q.exponent μ,
      ((fun x => value x) =ᵐ[ν] a w) ∧
      (∀ k, (fun x => seq k x) =ᵐ[μ] WD w (v k)) ∧ Tendsto seq atTop (𝓝 value) ∧ ‖value‖ ≤ M

private theorem supported_pair_integrable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f v : E4 → F} (hf : MemLp f 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => inner ℝ (f x) (v x)) volume :=
  (hf.norm.integrable_mul hv.norm).mono' (hf.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (v x))

run_cmd phase "PAIRING_INTEGRABILITY_FOR_SMOOTH_COMPACT_FIELDS"

set_option maxHeartbeats 750000 in
private theorem supported_IBP {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U : Set E4} {f v : E4 → F}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvs : tsupport v ⊆ U) (i : Fin 4) :
    (∫ x, inner ℝ (D i f x) (v x) ∂volume.restrict U) =
      -(∫ x, inner ℝ (f x) (D i v x) ∂volume.restrict U) := by
  have hf2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hv2 : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hvc
  have hDf : MemLp (D i f) 2 volume :=
    (d_smooth hf i).continuous.memLp_of_hasCompactSupport (wd_compact hc [i])
  have hDv : MemLp (D i v) 2 volume :=
    (d_smooth hv i).continuous.memLp_of_hasCompactSupport (wd_compact hvc [i])
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E4)) (f := f) (g := v) (B := innerSL ℝ) (v := dir i)
    (supported_pair_integrable hDf hv2) (supported_pair_integrable hf2 hDv)
    (supported_pair_integrable hf2 hv2)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hv.differentiable (by simp) x)
  have hLeft : (∫ x, inner ℝ (D i f x) (v x) ∂volume.restrict U) =
      ∫ x, inner ℝ (D i f x) (v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hc => hx (hvs hc)),inner_zero_right]
  have hRight : (∫ x, inner ℝ (f x) (D i v x) ∂volume.restrict U) =
      ∫ x, inner ℝ (f x) (D i v x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hZero : D i v x = 0 := image_eq_zero_of_notMem_tsupport (f := D i v)
      (fun hm => hx (hvs (wd_support v [i] hm)))
    rw [hZero,inner_zero_right]
  rw [hLeft,hRight]
  change (∫ x, inner ℝ (f x) (D i v x)) = -(∫ x, inner ℝ (D i f x) (v x)) at h
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

run_cmd phase "ACTUAL_COMPACT_SMOOTH_GREEN_IDENTITY"

set_option maxHeartbeats 750000 in
private theorem pair_limit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ν : Measure E4} {seq : ℕ → Lp F 2 ν} {a : Lp F 2 ν}
    (h : Tendsto seq atTop (𝓝 a)) {v : E4 → F} (hv : MemLp v 2 ν) :
    Tendsto (fun n => ∫ x, inner ℝ (seq n x) (v x) ∂ν) atTop
      (𝓝 (∫ x, inner ℝ (a x) (v x) ∂ν)) := by
  have key (b : Lp F 2 ν) : inner ℝ b (hv.toLp v) = ∫ x, inner ℝ (b x) (v x) ∂ν := by
    rw [L2.inner_def]
    exact integral_congr_ae (hv.coeFn_toLp.mono fun x hx => congrArg (inner ℝ (b x)) hx)
  have hPairCont : Continuous (fun b : Lp F 2 ν => inner ℝ b (hv.toLp v)) :=
    continuous_id.inner continuous_const
  change Tendsto ((fun b : Lp F 2 ν => ∫ x, inner ℝ (b x) (v x) ∂ν) ∘ seq) atTop _
  simpa only [key] using (hPairCont.tendsto a).comp h

run_cmd phase "LP_PAIRING_LIMIT_CONTINUITY"

section Assemble

variable {A B C : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C]
  [NormedSpace ℝ A] [NormedSpace ℝ B] [InnerProductSpace ℝ C]

set_option maxHeartbeats 1300000 in
private theorem restricted_product_limit {μ ν : Measure E4} (hμ : ν ≤ μ)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (T : A →L[ℝ] B →L[ℝ] C)
    (M : Lp A p μ →L[ℝ] Lp B q μ →L[ℝ] Lp C 2 μ)
    (hRead : ∀ (b : Lp A p μ) (c : Lp B q μ), (fun x => M b c x) =ᵐ[μ] fun x => T (b x) (c x))
    (hNorm : ∀ (b : Lp A p μ) (c : Lp B q μ), ‖M b c‖ ≤ ‖T‖ * ‖b‖ * ‖c‖)
    (Res : Lp C 2 μ →L[ℝ] Lp C 2 ν)
    (hRes : ∀ z : Lp C 2 μ, (fun x => Res z x) =ᵐ[ν] fun x => z x)
    (hResNorm : ∀ z, ‖Res z‖ ≤ ‖z‖)
    (a₀ : Lp A p μ) (u₀ : Lp B q μ) (an : ℕ → Lp A p μ) (un : ℕ → Lp B q μ)
    (a : E4 → A) (u : E4 → B) (aN : ℕ → E4 → A) (uN : ℕ → E4 → B)
    (ha₀ : (fun x => a₀ x) =ᵐ[ν] a) (hu₀ : (fun x => u₀ x) =ᵐ[ν] u)
    (han : ∀ n, (fun x => an n x) =ᵐ[μ] aN n) (hun : ∀ n, (fun x => un n x) =ᵐ[μ] uN n)
    (hAt : Tendsto an atTop (𝓝 a₀)) (hUt : Tendsto un atTop (𝓝 u₀))
    (Ma Mu : ℝ) (hMa : 0 ≤ Ma) (haBound : ‖a₀‖ ≤ Ma) (huBound : ‖u₀‖ ≤ Mu) :
    ∃ value : Lp C 2 ν, ∃ seq : ℕ → Lp C 2 ν,
      (fun x => value x) =ᵐ[ν] (fun x => T (a x) (u x)) ∧
      (∀ n, (fun x => seq n x) =ᵐ[ν] fun x => T (aN n x) (uN n x)) ∧
      Tendsto seq atTop (𝓝 value) ∧ ‖value‖ ≤ ‖T‖ * Ma * Mu := by
  have hRCoe (b : Lp A p μ) (c : Lp B q μ) :
      (fun x => Res (M b c) x) =ᵐ[ν] fun x => T (b x) (c x) :=
    (hRes (M b c)).trans ((hRead b c).filter_mono (ae_mono hμ))
  have hFull : Tendsto (fun n => M (an n) (un n)) atTop (𝓝 (M a₀ u₀)) := by
    let g (x : Lp A p μ × Lp B q μ) := M x.1 x.2
    have hg : Continuous g := M.continuous₂
    change Tendsto (g ∘ fun n => (an n,un n)) atTop (𝓝 (g (a₀,u₀)))
    exact (hg.tendsto (a₀,u₀)).comp (hAt.prodMk_nhds hUt)
  refine ⟨Res (M a₀ u₀),fun n => Res (M (an n) (un n)),?_,?_,(Res.continuous.tendsto _).comp hFull,?_⟩
  · filter_upwards [hRCoe a₀ u₀,ha₀,hu₀] with x hx hax hux
    exact hx.trans (congrArg₂ (fun a u => T a u) hax hux)
  · intro n
    filter_upwards [hRCoe (an n) (un n),(han n).filter_mono (ae_mono hμ),
      (hun n).filter_mono (ae_mono hμ)] with x hx hax hux
    exact hx.trans (congrArg₂ (fun a u => T a u) hax hux)
  · refine (hResNorm (M a₀ u₀)).trans ((hNorm a₀ u₀).trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left haBound (norm_nonneg T)) huBound
      (norm_nonneg u₀) (mul_nonneg (norm_nonneg T) hMa)

run_cmd phase "LP_HOLDER_LIMITS_OF_THE_ACTUAL_RESTRICTED_FACTORS"

set_option linter.unusedTactic false in
set_option maxHeartbeats 1800000 in
private theorem construct_pair_tower
    {μ : Measure E4} {U : Set E4} (hμ : volume.restrict U ≤ μ)
    (s t m : ℕ) (T : A →L[ℝ] B →L[ℝ] C)
    (f : ℕ → E4 → A) (g : ℕ → E4 → B)
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hg : ∀ k, ContDiff ℝ ∞ (g k))
    (hfc : ∀ k, HasCompactSupport (f k))
    (a : Word → E4 → A) (u : Word → E4 → B) (Ma Mu : ℝ) (hMa : 0 ≤ Ma) (hMu : 0 ≤ Mu)
    (ha : SlotLimits μ (volume.restrict U) s f a Ma)
    (hu : SlotLimits μ (volume.restrict U) t g u Mu)
    (hAlloc : ∀ w, w.length ≤ m → ∀ p ∈ splitWord w, ∃ q : Allocation,
      p.1.length + q.left.cost ≤ s ∧ p.2.length + q.right.cost ≤ t) :
    ∃ (z : ℕ → E4 → C) (hz : ∀ n, ContDiff ℝ ∞ (z n))
        (hzc : ∀ n, HasCompactSupport (z n)),
      (∀ n x, z n x = T (f n x) (g n x)) ∧
      ∃ out : Word → Lp C 2 (volume.restrict U),
      (∀ w, w.length ≤ m → (fun x => out w x) =ᵐ[volume.restrict U] fun x =>
        ((splitWord w).map fun p => T (a p.1 x) (u p.2 x)).sum) ∧
      (∀ w, w.length ≤ m → ‖out w‖ ≤ (2 : ℝ)^m * (‖T‖ * Ma * Mu)) ∧
      ∀ w, w.length ≤ m →
        Tendsto (fun k => jetLp (volume.restrict U) 2 (z k) (hz k) (hzc k) w)
          atTop (𝓝 (out w)) := by
  classical
  let ν : Measure E4 := volume.restrict U
  obtain ⟨Res,hRes,hResNorm⟩ := restrict_read_clm (F := C) hμ
  let z (k : ℕ) (x : E4) : C := T (f k x) (g k x)
  have hz (k : ℕ) : ContDiff ℝ ∞ (z k) :=
    (T.contDiff.comp (hf k)).clm_apply (hg k)
  have hzc (k : ℕ) : HasCompactSupport (z k) :=
    (hfc k).of_isClosed_subset (isClosed_tsupport _) (prod_support _ _ _)
  have hOne (w : Word) (hw : w.length ≤ m) (p : Word × Word) (hp : p ∈ splitWord w) :
      ∃ value : Lp C 2 ν, ∃ seq : ℕ → Lp C 2 ν,
        ((fun x => value x) =ᵐ[ν] fun x => T (a p.1 x) (u p.2 x)) ∧
        (∀ n, (fun x => seq n x) =ᵐ[ν] fun x =>
          T (WD p.1 (f n) x) (WD p.2 (g n) x)) ∧
        Tendsto seq atTop (𝓝 value) ∧ ‖value‖ ≤ ‖T‖ * Ma * Mu := by
    obtain ⟨kind,hA,hB⟩ := hAlloc w hw p hp
    obtain ⟨a₀,an,ha₀,han,hAt,hAb⟩ := ha kind.left p.1 hA
    obtain ⟨u₀,un,hu₀,hun,hUt,hUb⟩ := hu kind.right p.2 hB
    let M := T.holderL μ kind.left.exponent kind.right.exponent 2
    have hSame (b : Lp A kind.left.exponent μ) (c : Lp B kind.right.exponent μ) :
        M b c = T.holder 2 b c := rfl
    have hRead (b : Lp A kind.left.exponent μ) (c : Lp B kind.right.exponent μ) :
        (fun x => M b c x) =ᵐ[μ] fun x => T (b x) (c x) := by
      rw [hSame b c]
      exact T.coeFn_holder (r := 2) b c
    have hNorm (b : Lp A kind.left.exponent μ) (c : Lp B kind.right.exponent μ) :
        ‖M b c‖ ≤ ‖T‖ * ‖b‖ * ‖c‖ := by
      rw [hSame b c]
      exact T.norm_holder_apply_apply_le (r := 2) b c
    exact restricted_product_limit hμ kind.left.exponent kind.right.exponent T M hRead hNorm
      Res hRes hResNorm a₀ u₀ an un _ _ _ _ ha₀ hu₀ han hun hAt hUt Ma Mu hMa hAb hUb
  run_tac liftM (phase "ONE_ALLOCATED_PRODUCT_LIMIT_AND_ITS_NORM")
  have hPiece (w : Word) (hw : w.length ≤ m) :
      ∃ value : Lp C 2 ν,
        ((fun x => value x) =ᵐ[ν] fun x =>
          ((splitWord w).map fun p => T (a p.1 x) (u p.2 x)).sum) ∧
        Tendsto (fun k => jetLp ν 2 (z k) (hz k) (hzc k) w) atTop (𝓝 value) ∧
        ‖value‖ ≤ (2 : ℝ)^m * (‖T‖ * Ma * Mu) := by
    choose val seq hVal hSeq hConv hBound using hOne w hw
    let slot (p : Word × Word) : Lp C 2 ν := if hp : p ∈ splitWord w then val p hp else 0
    let terms (p : Word × Word) (n : ℕ) : Lp C 2 ν := if hp : p ∈ splitWord w then seq p hp n else 0
    refine ⟨((splitWord w).map slot).sum,
      coe_sumLp _ _ _ (fun p hp => by simpa only [slot,dite_eq_left hp] using hVal p hp),?_,?_⟩
    · have hSum := tendsto_sumList (splitWord w) terms slot (fun p hp => by
        simpa only [terms,slot,dite_eq_left hp] using hConv p hp)
      refine hSum.congr fun n => ?_
      apply Lp.ext
      have hSeqRead := coe_sumLp (splitWord w) (fun p => terms p n)
        (fun p x => T (WD p.1 (f n) x) (WD p.2 (g n) x))
        (fun p hp => by simpa only [terms,dite_eq_left hp] using hSeq p hp n)
      filter_upwards [hSeqRead,smoothLp_read ν 2 (WD w (z n)) (wd_smooth (hz n) w)
        (wd_compact (hzc n) w)] with x hp hx
      have hFormula := smooth_leibniz T (hf n) (hg n) w x
      change WD w (z n) x = _ at hFormula
      exact hp.trans (hFormula.symm.trans hx.symm)
    · have hs := norm_sumList_bound (splitWord w) slot (‖T‖ * Ma * Mu)
        (fun p hp => by simpa only [slot,dite_eq_left hp] using hBound p hp)
      rw [split_count,Nat.cast_pow,Nat.cast_ofNat] at hs
      exact hs.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg (mul_nonneg (norm_nonneg T) hMa) hMu))
  run_tac liftM (phase "LITERAL_FINITE_ORDERED_SUM_AND_ITS_NORM")
  choose val hVal hConv hNorm using hPiece
  let out (w : Word) : Lp C 2 ν := if h : w.length ≤ m then val w h else 0
  refine ⟨z,hz,hzc,fun _ _ => rfl,out,
    fun w hw => by simpa only [out,dite_eq_left hw] using hVal w hw,
    fun w hw => by simpa only [out,dite_eq_left hw] using hNorm w hw,
    fun w hw => by simpa only [out,dite_eq_left hw] using hConv w hw⟩

end Assemble

private theorem weak_from_smooth
    {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    {U : Set E4} (m : ℕ) (z : ℕ → E4 → C)
    (hz : ∀ n, ContDiff ℝ ∞ (z n)) (hzc : ∀ n, HasCompactSupport (z n))
    (out : Word → Lp C 2 (volume.restrict U))
    (hConv : ∀ w, w.length ≤ m → Tendsto
      (fun k => jetLp (volume.restrict U) 2 (z k) (hz k) (hzc k) w) atTop (𝓝 (out w))) :
    ∀ (w : Word) (i : Fin 4), w.length < m → ∀ v : E4 → C,
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U →
      (∫ x, inner ℝ (out (i :: w) x) (v x) ∂volume.restrict U) =
        -(∫ x, inner ℝ (out w x) (D i v x) ∂volume.restrict U) := by
  let ν := (volume : Measure E4).restrict U
  intro w i hw v hv
  have hw0 : w.length ≤ m := hw.le
  have hw1 : (i :: w).length ≤ m := Nat.succ_le_of_lt hw
  have hC0 := hConv w hw0
  have hC1 := hConv (i :: w) hw1
  have hv2 : MemLp v 2 ν := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have hD2 : MemLp (D i v) 2 ν :=
    (d_smooth hv.1 i).continuous.memLp_of_hasCompactSupport (wd_compact hv.2.1 [i])
  have hL := pair_limit hC1 hv2
  have hR := (pair_limit hC0 hD2).neg
  have hE (k : ℕ) :
      (∫ x, inner ℝ (jetLp ν 2 (z k) (hz k) (hzc k) (i :: w) x) (v x) ∂ν) =
        -(∫ x, inner ℝ (jetLp ν 2 (z k) (hz k) (hzc k) w x) (D i v x) ∂ν) := by
    rw [integral_congr_ae ((smoothLp_read ν 2 _ _ _).mono fun x e =>
        congrArg (fun a => inner ℝ a (v x)) e),
      integral_congr_ae ((smoothLp_read ν 2 _ _ _).mono fun x e =>
        congrArg (fun a => inner ℝ a (D i v x)) e)]
    exact supported_IBP (U := U) (wd_smooth (hz k) w) (wd_compact (hzc k) w)
      hv.1 hv.2.1 hv.2.2 i
  exact tendsto_nhds_unique hL (hR.congr fun k => (hE k).symm)

run_cmd phase "EXACT_SPLIT_SUMS_AND_STRONG_LIMIT_OF_THE_SAME_SMOOTH_TESTS"

set_option maxHeartbeats 1700000 in
private theorem make_slot_limits {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {B : Set E4} {ν : Measure E4} (hν : ν ≤ volume.restrict B)
    (n : ℕ) (jets localJets : Word → Lp F 2 (volume.restrict B))
    (v : ℕ → E4 → F) (hs : ∀ k, ContDiff ℝ ∞ (v k)) (hc : ∀ k, HasCompactSupport (v k))
    (hB : ∀ k, tsupport (v k) ⊆ B)
    (ha : Word → ℕ → Lp F 2 (volume.restrict B))
    (hRead : ∀ w, w.length ≤ n → ∀ k, (fun x => ha w k x) =ᵐ[volume.restrict B] WD w (v k))
    (hBase : ∀ w, w.length ≤ n → Tendsto (ha w) atTop (𝓝 (localJets w)))
    (hLocal : ∀ w, w.length ≤ n → (fun x => localJets w x) =ᵐ[ν] fun x => jets w x)
    (C Clocal : ℝ) (hC : 0 ≤ C) (hClocal : 0 ≤ Clocal)
    (hBound : ∀ w, w.length ≤ n →
      ‖localJets w‖ ≤ Clocal * wordMass n (fun z => ‖jets z‖))
    (hEst : ∀ (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f),
      tsupport f ⊆ B → ∀ (w : Word) (q : Slot), w.length + q.cost ≤ n →
        ‖jetLp (volume.restrict B) q.exponent f hf hfc w‖ ≤
          C * wordMass n (fun z => ‖jetLp (volume.restrict B) 2 f hf hfc z‖)) :
    SlotLimits (volume.restrict B) ν n v (fun w x => jets w x)
      ((C * (1 + wordMass n (fun _ => 1)) * Clocal) * wordMass n (fun w => ‖jets w‖)) := by
  let μ : Measure E4 := volume.restrict B
  have hApprox (w : Word) (hw : w.length ≤ n) :
      Tendsto (fun k => jetLp μ 2 (v k) (hs k) (hc k) w) atTop (𝓝 (localJets w)) := by
    refine (hBase w hw).congr fun k => ?_
    apply Lp.ext
    exact (hRead w hw k).trans (smoothLp_read μ 2 _ _ _).symm
  intro q w hw
  obtain ⟨z,hZ,hZlim,hZb⟩ := upgrade_slot v hs hc hB localJets hApprox C hEst w q hw
  have hZν : (fun x : E4 => z x) =ᵐ[ν] fun x => localJets w x :=
    hZ.filter_mono (ae_mono hν)
  refine ⟨z,fun k => jetLp μ q.exponent (v k) (hs k) (hc k) w,
    hZν.trans (hLocal w (by omega)),
    fun k => smoothLp_read μ q.exponent _ _ _,hZlim,?_⟩
  have hM : 0 ≤ Clocal * wordMass n (fun z => ‖jets z‖) :=
    mul_nonneg hClocal (wordMass_nonneg _ fun _ => norm_nonneg _)
  have hSum := wordMass_bound n _ hM hBound
  exact hZb.trans ((mul_le_mul_of_nonneg_left hSum hC).trans_eq (by ring))

run_cmd phase "THE_ACTUAL_COMPACT_CORE_APPROXIMANTS_CONTROL_ALL_ALLOCATED_SLOTS"

private theorem wd_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E4 → F} {x : E4} (h : f =ᶠ[𝓝 x] g) (w : Word) :
    WD w f =ᶠ[𝓝 x] WD w g := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    exact ih.fderiv.mono fun y hy => congrArg (fun l : E4 →L[ℝ] F => l (dir i)) hy

private theorem support_smul_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E4 → ℝ) (f : E4 → F) : tsupport (fun x => χ x • f x) ⊆ tsupport χ := by
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by
    change χ x • f x = 0
    rw [image_eq_zero_of_notMem_tsupport hn,zero_smul])

private theorem smooth_compact_multiplier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {χ : E4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U)
    {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x => χ x • f x) ∧ HasCompactSupport (fun x => χ x • f x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hc.of_isClosed_subset (isClosed_tsupport _) (support_smul_left χ f)⟩
  intro x
  by_cases hx : x ∈ U
  · exact (hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx)))
  · have hz : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hs ht))
    have hpoint : (fun y => χ y • f y) =ᶠ[𝓝 x] fun _ => (0 : F) :=
      hz.mono fun y hy => by
        change χ y • f y = 0
        rw [show χ y = 0 from hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hpoint

private theorem multiplier_plateau {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : E4 → ℝ} (f : E4 → F) {x : E4} (hχ : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ))
    (w : Word) : WD w (fun y => χ y • f y) x = WD w f x :=
  (wd_germ (hχ.mono fun y hy => by rw [show χ y = 1 from hy, one_smul]) w).eq_of_nhds

private theorem eval_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E4 → F →L[ℝ] F) (f : E4 → F) :
    tsupport (fun x => M x (f x)) ⊆ tsupport f := by
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by
    change M x (f x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero])

private theorem ae_sumList_congr {I F : Type*} [AddMonoid F] {μ : Measure E4}
    (is : List I) (f g : I → E4 → F)
    (h : ∀ i ∈ is, f i =ᵐ[μ] g i) :
    (fun x => (is.map fun i => f i x).sum) =ᵐ[μ] fun x => (is.map fun i => g i x).sum := by
  induction is with
  | nil => exact EventuallyEq.rfl
  | cons i is ih =>
    have hhead := h i (List.mem_cons_self ..)
    have htail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    filter_upwards [hhead,htail] with x h1 h2
    change f i x + (is.map fun j => f j x).sum = g i x + (is.map fun j => g j x).sum
    rw [h1,h2]

private abbrev EndF (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := F →L[ℝ] F

private def multiplierBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) [IsFiniteMeasureOnCompacts μ]
    (m : ℕ) (M : E4 → EndF F) (hMs : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) : ℝ :=
  (2 : ℝ)^m * (1 + ‖ContinuousLinearMap.id ℝ (EndF F)‖) *
    (1 + wordMass m (fun w => ‖jetLp μ ∞ M hMs hMc w‖))

private theorem multiplierBound_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) [IsFiniteMeasureOnCompacts μ]
    (m : ℕ) (M : E4 → EndF F) (hMs : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) :
    0 < multiplierBound μ m M hMs hMc := by
  have hMass : 0 ≤ wordMass m (fun w => ‖jetLp μ ∞ M hMs hMc w‖) :=
    wordMass_nonneg _ fun _ => norm_nonneg _
  unfold multiplierBound
  positivity

set_option maxHeartbeats 1200000 in
private theorem evaluate_on_L2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) :
    ∃ P : Lp (EndF F) ∞ μ →L[ℝ] Lp F 2 μ →L[ℝ] Lp F 2 μ,
      (∀ c u, (fun x => P c u x) =ᵐ[μ] fun x => (c x) (u x)) ∧
      ∀ c u, ‖P c u‖ ≤ ‖ContinuousLinearMap.id ℝ (EndF F)‖ * ‖c‖ * ‖u‖ := by
  let T : EndF F →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.id ℝ (EndF F)
  let P := T.holderL μ ∞ 2 2
  have hSame (c : Lp (EndF F) ∞ μ) (u : Lp F 2 μ) : P c u = T.holder 2 c u := rfl
  refine ⟨P,?_,?_⟩
  · intro c u
    rw [hSame]
    exact T.coeFn_holder (r := 2) c u
  · intro c u
    rw [hSame]
    exact T.norm_holder_apply_apply_le (r := 2) c u

run_cmd phase "SMOOTH_COMPACT_COEFFICIENTS_AND_THEIR_ACTUAL_MULTIPLIER"

set_option maxHeartbeats 2000000 in
private theorem multiply_approximants
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E4) [IsFiniteMeasureOnCompacts μ]
    (m : ℕ) (M : E4 → EndF F) (hMs : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M)
    (z : ℕ → E4 → F) (hz : ∀ n, ContDiff ℝ ∞ (z n)) (hzc : ∀ n, HasCompactSupport (z n))
    (base : Word → Lp F 2 μ) (L : ℝ) (hL : 0 ≤ L)
    (hConv : ∀ w, w.length ≤ m → Tendsto
      (fun k => jetLp μ 2 (z k) (hz k) (hzc k) w) atTop (𝓝 (base w)))
    (hBase : ∀ w, w.length ≤ m → ‖base w‖ ≤ L) :
    ∃ (out : Word → Lp F 2 μ) (hS : ∀ n, ContDiff ℝ ∞ (fun x => M x (z n x)))
        (hC : ∀ n, HasCompactSupport (fun x => M x (z n x))),
      (∀ w, w.length ≤ m → (fun x => out w x) =ᵐ[μ]
        fun x => ((splitWord w).map fun p => WD p.1 M x (base p.2 x)).sum) ∧
      (∀ w, w.length ≤ m → ‖out w‖ ≤ multiplierBound μ m M hMs hMc * L) ∧
      ∀ w, w.length ≤ m → Tendsto (fun n =>
        jetLp μ 2 (fun x => M x (z n x)) (hS n) (hC n) w) atTop (𝓝 (out w)) := by
  obtain ⟨P,hRead,hNorm⟩ := evaluate_on_L2 (F := F) μ
  let T : EndF F →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.id ℝ (EndF F)
  let g (n : ℕ) (x : E4) := M x (z n x)
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := hMs.clm_apply (hz n)
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    (hzc n).of_isClosed_subset (isClosed_tsupport _) (eval_support M (z n))
  let c (w : Word) := jetLp μ ∞ M hMs hMc w
  let slot (p : Word × Word) := P (c p.1) (base p.2)
  let seq (p : Word × Word) (n : ℕ) := P (c p.1) (jetLp μ 2 (z n) (hz n) (hzc n) p.2)
  let out (w : Word) := ((splitWord w).map slot).sum
  refine ⟨out,hg,hgc,?_,?_,?_⟩
  · intro w hw
    exact coe_sumLp _ _ _ fun p hp => by
      filter_upwards [hRead (c p.1) (base p.2),smoothLp_read μ ∞ (WD p.1 M) (wd_smooth hMs p.1) (wd_compact hMc p.1)]
        with x hpx hcx
      exact hpx.trans (congrArg (fun l : EndF F => l (base p.2 x)) hcx)
  · intro w hw
    let N := wordMass m (fun w => ‖c w‖)
    have hN : 0 ≤ N := wordMass_nonneg _ fun _ => norm_nonneg _
    have hSlot (p : Word × Word) (hp : p ∈ splitWord w) :
        ‖slot p‖ ≤ (1 + ‖T‖) * (1 + N) * L := by
      have hl := split_length_eq w p hp
      have hcoef : ‖c p.1‖ ≤ N :=
        word_le_mass m _ (fun _ => norm_nonneg _) p.1 (by omega)
      have hval := hBase p.2 (by omega)
      refine (hNorm (c p.1) (base p.2)).trans ?_
      have hCt : ‖T‖ ≤ 1 + ‖T‖ := by linarith
      have hCn : ‖c p.1‖ ≤ 1 + N := hcoef.trans (by linarith)
      exact mul_le_mul
        (mul_le_mul hCt hCn (norm_nonneg _) (by positivity)) hval
        (norm_nonneg _) (by positivity)
    have hs := norm_sumList_bound (splitWord w) slot _ hSlot
    rw [split_count,Nat.cast_pow,Nat.cast_ofNat] at hs
    refine hs.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hw) (by positivity : 0 ≤ (1 + ‖T‖) * (1 + N) * L)).trans_eq ?_)
    unfold multiplierBound
    change (2 : ℝ)^m * ((1 + ‖T‖) * (1 + N) * L) =
      (2 : ℝ)^m * (1 + ‖T‖) * (1 + N) * L
    ring
  · intro w hw
    have hSum := tendsto_sumList (splitWord w) seq slot fun p hp => by
      have hl := split_length_eq w p hp
      exact ((P (c p.1)).continuous.tendsto _).comp (hConv p.2 (by omega))
    refine hSum.congr fun n => ?_
    apply Lp.ext
    have hReadSeq := coe_sumLp (splitWord w) (fun p => seq p n)
      (fun p x => WD p.1 M x (WD p.2 (z n) x)) fun p hp => by
        filter_upwards [hRead (c p.1) (jetLp μ 2 (z n) (hz n) (hzc n) p.2),
          smoothLp_read μ ∞ (WD p.1 M) (wd_smooth hMs p.1) (wd_compact hMc p.1),
          smoothLp_read μ 2 (WD p.2 (z n)) (wd_smooth (hz n) p.2) (wd_compact (hzc n) p.2)]
          with x h1 h2 h3
        exact h1.trans (congrArg₂ (fun l : EndF F => fun y => l y) h2 h3)
    filter_upwards [hReadSeq,smoothLp_read μ 2 (WD w (g n)) (wd_smooth (hg n) w)
      (wd_compact (hgc n) w)] with x h1 h2
    have hLeibniz : WD w (g n) x = _ := smooth_leibniz T hMs (hz n) w x
    exact h1.trans (hLeibniz.symm.trans h2.symm)

run_cmd phase "EXACT_WEIGHTED_SMOOTH_JETS_AND_THEIR_STRONG_L2_LIMITS"

private theorem make_weighted_slots {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {B : Set E4} {ν : Measure E4} (hν : ν ≤ volume.restrict B)
    (m : ℕ) (z : ℕ → E4 → F) (hz : ∀ n, ContDiff ℝ ∞ (z n))
    (hzc : ∀ n, HasCompactSupport (z n)) (hB : ∀ n, tsupport (z n) ⊆ B)
    (base : Word → Lp F 2 (volume.restrict B)) (read : Word → E4 → F)
    (hConv : ∀ w, w.length ≤ m → Tendsto (fun n =>
      jetLp (volume.restrict B) 2 (z n) (hz n) (hzc n) w) atTop (𝓝 (base w)))
    (hValue : ∀ w, w.length ≤ m → (fun x => base w x) =ᵐ[ν] read w)
    (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hBase : ∀ w, w.length ≤ m → ‖base w‖ ≤ L)
    (hEst : ∀ (f : E4 → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
      tsupport f ⊆ B → ∀ (w : Word) (q : Slot), w.length + q.cost ≤ m →
        ‖jetLp (volume.restrict B) q.exponent f hf hc w‖ ≤
          C * wordMass m (fun w => ‖jetLp (volume.restrict B) 2 f hf hc w‖)) :
    SlotLimits (volume.restrict B) ν m z read (C * (1 + wordMass m (fun _ => 1)) * L) := by
  intro q w hw
  obtain ⟨val,hVal,hValLim,hValBound⟩ := upgrade_slot z hz hzc hB base hConv C hEst w q hw
  exact ⟨val,fun n => jetLp (volume.restrict B) q.exponent (z n) (hz n) (hzc n) w,
    (hVal.filter_mono (ae_mono hν)).trans (hValue w (by omega)),
    fun n => smoothLp_read _ _ _ _ _, hValLim,
    hValBound.trans ((mul_le_mul_of_nonneg_left (wordMass_bound m _ hL hBase) hC).trans_eq (by ring))⟩

run_cmd phase "INPUT_MULTIPLICATION_PRESERVES_THE_SAME_COMPACT_APPROXIMANTS"
set_option linter.unusedTactic false in
theorem the_same_smoothly_weighted_zero_order_bilinear_products_have_all_their_ordered_weak_jets :
∀ (rA rB rC : ℕ),
  let E := EuclideanSpace ℝ (Fin 4);
  let F := fun r : ℕ => EuclideanSpace ℝ (Fin r);
  let vol := (volume : Measure E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
  let δ := fun (r : ℕ) (v : E → F r) (i : Fin 4) x => fderiv ℝ v x (dir i);
  let Test := fun (r : ℕ) (O : Set E) (v : E → F r) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let W := fun (r : ℕ) (O : Set E) (m : ℕ) (jets : List (Fin 4) → Lp (F r) 2 (vol.restrict O)) =>
    ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test r O v →
      (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict O)) =
        -(∫ x : E, inner ℝ (jets word x) (δ r v i x) ∂(vol.restrict O));
  let splits := fun (word : List (Fin 4)) =>
    word.foldr (fun i (s : List (List (Fin 4) × List (Fin 4))) =>
      (s.map fun p => (i :: p.1, p.2)) ++ (s.map fun p => (p.1, i :: p.2))) [([], [])];
  let End := fun r => F r →L[ℝ] F r;
  let dEnd := fun (r : ℕ) (i : Fin 4) (f : E → End r) (x : E) => fderiv ℝ f x (dir i);
  let iterEnd := fun (r : ℕ) (word : List (Fin 4)) (f : E → End r) => word.foldr (dEnd r) f;
  ∀ (x₀ : E) (R r : ℝ), 0 < r → r < R → Metric.closedBall x₀ R ⊆ openBox →
    let outer := Metric.ball x₀ R;
    let innerBall := Metric.ball x₀ r;
    let μ := vol.restrict outer;
    let μsmall := vol.restrict innerBall;
    ∀ (U : Set E), IsOpen U → Metric.closedBall x₀ R ⊆ U →
    ∀ (Min : E → End rB) (Mout : E → End rC),
      ContDiffOn ℝ ∞ Min U → ContDiffOn ℝ ∞ Mout U →
    ∀ (s m : ℕ), 4 ≤ s → m < s →
      ∃ D > (0 : ℝ),
      ∀ (T : F rA →L[ℝ] F rB →L[ℝ] F rC)
        (a : List (Fin 4) → Lp (F rA) 2 μ) (u : List (Fin 4) → Lp (F rB) 2 μ),
        W rA outer s a → W rB outer m u →
        let uIn := fun (word : List (Fin 4)) (x : E) =>
          ((splits word).map fun p => iterEnd rB p.1 Min x (u p.2 x)).sum;
        let prod := fun (word : List (Fin 4)) (x : E) =>
          ((splits word).map fun p => T (a p.1 x) (uIn p.2 x)).sum;
        let val := fun (word : List (Fin 4)) (x : E) =>
          ((splits word).map fun p => iterEnd rC p.1 Mout x (prod p.2 x)).sum;
        ∃ out : List (Fin 4) → Lp (F rC) 2 μsmall,
          W rC innerBall m out ∧
          (∀ word, word.length ≤ m → (fun x : E => out word x) =ᵐ[μsmall] val word) ∧
          ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
            ‖out (List.ofFn i)‖ ≤
              D * ‖T‖ * (∑ n : Fin (s + 1), ∑ b : Fin n.val → Fin 4, ‖a (List.ofFn b)‖) *
                (∑ n : Fin (m + 1), ∑ c : Fin n.val → Fin 4, ‖u (List.ofFn c)‖) := by
  classical
  intro rA rB rC E F vol dir₀ openBox δ Test W splits End dEnd iterEnd
    x₀ R r hr hrr hBox outer innerBall μ μsmall U hU hRU Min Mout hMin hMout s m hs hm
  have hR : 0 < R := hr.trans hrr
  let Q := Metric.closedBall x₀ r
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQouter : Q ⊆ outer := Metric.closedBall_subset_ball hrr
  have hSmallQ : innerBall ⊆ Q := Metric.ball_subset_closedBall
  have hμsmallQ : μsmall ≤ vol.restrict Q := Measure.restrict_mono hSmallQ le_rfl
  have hμsmall : μsmall ≤ μ := Measure.restrict_mono (hSmallQ.trans hQouter) le_rfl
  have hOuterFin : (volume : Measure E) outer ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall x₀ R).measure_lt_top).ne
  obtain ⟨χA,ηA,hχAs,hχAc,hχAB,hηAs,hηAc,hηAB,hχA1,hηA1,hCoreA⟩ :=
    OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore.the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      rA x₀ R hR hBox Q hQ hQouter
  obtain ⟨χU,ηU,hχUs,hχUc,hχUB,hηUs,hηUc,hηUB,hχU1,hηU1,hCoreU⟩ :=
    OriginalASDCompactLocalWeakJetsHaveOneSmoothPhysicalCore.the_same_cutoff_local_weak_jets_have_one_compact_smooth_physical_core
      rB x₀ R hR hBox Q hQ hQouter
  have hOuterU : outer ⊆ U := Metric.ball_subset_closedBall.trans hRU
  let MI (x : E) : End rB := χA x • Min x
  let MO (x : E) : End rC := χA x • Mout x
  obtain ⟨hMIs,hMIc⟩ := smooth_compact_multiplier hU hχAs hχAc (hχAB.trans hOuterU) hMin
  obtain ⟨hMOs,hMOc⟩ := smooth_compact_multiplier hU hχAs hχAc (hχAB.trans hOuterU) hMout
  have hMI (w : Word) (x : E) (hx : x ∈ innerBall) : WD w MI x = WD w Min x :=
    multiplier_plateau Min (hχA1 x (hSmallQ hx)) w
  have hMO (w : Word) (x : E) (hx : x ∈ innerBall) : WD w MO x = WD w Mout x :=
    multiplier_plateau Mout (hχA1 x (hSmallQ hx)) w
  obtain ⟨CA,hCA,hAppA⟩ := hCoreA s
  obtain ⟨CU,hCU,hAppU⟩ := hCoreU m
  obtain ⟨HA,hHA,hA4⟩ := original_four_dimensional_compact_H1_L4_bound (F := F rA)
  obtain ⟨HU,hHU,hU4⟩ := original_four_dimensional_compact_H1_L4_bound (F := F rB)
  let G := (((volume : Measure E) outer) ^ (1/2 : ℝ)).toReal
  let KA := 1 + HA.toReal * 4 + G
  let KU := 1 + HU.toReal * 4 + G
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hA4pos : 0 ≤ HA.toReal * 4 := mul_nonneg ENNReal.toReal_nonneg (by norm_num)
  have hU4pos : 0 ≤ HU.toReal * 4 := mul_nonneg ENNReal.toReal_nonneg (by norm_num)
  have hKA1 : 1 ≤ KA := by dsimp [KA]; linarith
  have hKU1 : 1 ≤ KU := by dsimp [KU]; linarith
  have hKA4 : HA.toReal * 4 ≤ KA := by dsimp [KA]; linarith
  have hKU4 : HU.toReal * 4 ≤ KU := by dsimp [KU]; linarith
  have hKAinf : G ≤ KA := by dsimp [KA]; linarith
  have hKUinf : G ≤ KU := by dsimp [KU]; linarith
  let SA := KA * (1 + wordMass s (fun _ => 1)) * CA
  let KI := multiplierBound μ m MI hMIs hMIc
  let KO := multiplierBound μsmall m MO hMOs hMOc
  have hKI : 0 < KI := multiplierBound_pos μ m MI hMIs hMIc
  have hKO : 0 < KO := multiplierBound_pos μsmall m MO hMOs hMOc
  let SU := KU * (1 + wordMass m (fun _ => 1)) * (KI * CU)
  have hSA : 0 < SA :=
    mul_pos (mul_pos (zero_lt_one.trans_le hKA1)
      (add_pos_of_pos_of_nonneg zero_lt_one (wordMass_nonneg _ fun _ => zero_le_one))) hCA
  have hSU : 0 < SU :=
    mul_pos (mul_pos (zero_lt_one.trans_le hKU1)
      (add_pos_of_pos_of_nonneg zero_lt_one (wordMass_nonneg _ fun _ => zero_le_one))) (mul_pos hKI hCU)
  let Cbound := KO * (2 : ℝ)^m * SA * SU
  refine ⟨Cbound,by dsimp [Cbound]; positivity,?_⟩
  run_tac liftM (phase "SAME_CUTOFF_FOOTPRINT_AND_POSITIVE_CONSTANT_BEFORE_INPUTS")
  intro T a u ha hu uIn prod val
  obtain ⟨localA,vA,appA,hvA,hReadA,hBoundA⟩ := hAppA a ha
  obtain ⟨localU,vU,appU,hvU,hReadU,hBoundU⟩ := hAppU u hu
  let MA := SA * wordMass s (fun w => ‖a w‖)
  let MU := SU * wordMass m (fun w => ‖u w‖)
  have hMA : 0 ≤ MA := mul_nonneg hSA.le (wordMass_nonneg _ fun _ => norm_nonneg _)
  have hMU : 0 ≤ MU := mul_nonneg hSU.le (wordMass_nonneg _ fun _ => norm_nonneg _)
  have hAlim : SlotLimits μ μsmall s vA (fun w x => a w x) MA := by
    apply make_slot_limits hμsmall s a localA vA (fun k => (hvA k).1)
      (fun k => (hvA k).2.1) (fun k => (hvA k).2.2.trans hηAB) appA
      (fun w hw => (hReadA w hw).2.2.2.1) (fun w hw => (hReadA w hw).2.2.2.2)
      (fun w hw => ae_mono hμsmallQ (hReadA w hw).2.2.1)
      KA CA (zero_le_one.trans hKA1) hCA.le
    · intro w hw
      have h := hBoundA w.length w.get hw
      rwa [List.ofFn_get] at h
    · intro f hf hc hB w q hw
      exact smooth_slot_estimate hOuterFin HA hHA hA4 KA hKA1 hKA4 hKAinf f hf hc hB s w q hw
  let LU := CU * wordMass m (fun w => ‖u w‖)
  have hLU : 0 ≤ LU := mul_nonneg hCU.le (wordMass_nonneg _ fun _ => norm_nonneg _)
  have hUL (w : Word) (hw : w.length ≤ m) :
      Tendsto (fun n => jetLp μ 2 (vU n) (hvU n).1 (hvU n).2.1 w) atTop
        (𝓝 (localU w)) := by
    refine ((hReadU w hw).2.2.2.2).congr fun n => ?_
    apply Lp.ext
    exact ((hReadU w hw).2.2.2.1 n).trans (smoothLp_read _ _ _ _ _).symm
  have hUB (w : Word) (hw : w.length ≤ m) : ‖localU w‖ ≤ LU := by
    have h := hBoundU w.length w.get hw
    rwa [List.ofFn_get] at h
  obtain ⟨weightedU,hWeightedS,hWeightedC,hWeightedRead,hWeightedBound,hWeightedLim⟩ :=
    multiply_approximants μ m MI hMIs hMIc vU (fun n => (hvU n).1)
      (fun n => (hvU n).2.1) localU LU hLU hUL hUB
  let vWeighted (n : ℕ) (x : E) := MI x (vU n x)
  have hWeightedB (n : ℕ) : tsupport (vWeighted n) ⊆ outer :=
    (eval_support MI (vU n)).trans ((hvU n).2.2.trans hηUB)
  have hAEInner : ∀ᵐ x ∂μsmall, x ∈ innerBall :=
    ae_restrict_mem Metric.isOpen_ball.measurableSet
  have hWeightedReadSmall (w : Word) (hw : w.length ≤ m) :
      (fun x => weightedU w x) =ᵐ[μsmall] uIn w := by
    refine ((hWeightedRead w hw).filter_mono (ae_mono hμsmall)).trans ?_
    refine ae_sumList_congr (splitWord w) _ _ fun p hp => ?_
    have hl := split_length_eq w p hp
    filter_upwards [hAEInner, ae_mono hμsmallQ (hReadU p.2 (by omega)).2.2.1] with x hx hu
    change WD p.1 MI x (localU p.2 x) = WD p.1 Min x (u p.2 x)
    rw [hMI p.1 x hx,hu]
  have hWeightedBound' (w : Word) (hw : w.length ≤ m) :
      ‖weightedU w‖ ≤ KI * LU := hWeightedBound w hw
  have hULim : SlotLimits μ μsmall m vWeighted uIn MU := by
    have hSlots := make_weighted_slots hμsmall m vWeighted hWeightedS hWeightedC hWeightedB
      weightedU uIn hWeightedLim hWeightedReadSmall KU (KI * LU)
      (zero_le_one.trans hKU1) (mul_nonneg hKI.le hLU) hWeightedBound'
      (fun f hf hc hB w q hw =>
        smooth_slot_estimate hOuterFin HU hHU hU4 KU hKU1 hKU4 hKUinf f hf hc hB m w q hw)
    have hSame : KU * (1 + wordMass m (fun _ => 1)) * (KI * LU) = MU := by
      dsimp only [MU,SU,LU]
      ring
    rwa [hSame] at hSlots
  run_tac liftM (phase "EXACT_INPUT_WEIGHTED_JETS_AND_SOBLEV_LIMITS")
  obtain ⟨z,hzs,hzc,hz,product,hProductRead,hProductBound,hProductLim⟩ :=
    construct_pair_tower (U := innerBall) hμsmall s m m T
      vA vWeighted (fun n => (hvA n).1) hWeightedS (fun n => (hvA n).2.1) _ _
      MA MU hMA hMU hAlim hULim (allocation_zero s m hs hm)
  have hProductRead' (w : Word) (hw : w.length ≤ m) :
      (fun x => product w x) =ᵐ[μsmall] prod w := hProductRead w hw
  let LP := (2 : ℝ)^m * (‖T‖ * MA * MU)
  have hLP : 0 ≤ LP := mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (norm_nonneg T) hMA) hMU)
  obtain ⟨out,hOutS,hOutC,hOutRead,hOutBound,hOutLim⟩ :=
    multiply_approximants μsmall m MO hMOs hMOc z hzs hzc product LP hLP hProductLim hProductBound
  refine ⟨out, weak_from_smooth (U := innerBall) m (fun n x => MO x (z n x))
    hOutS hOutC out hOutLim,?_,?_⟩
  · intro w hw
    refine (hOutRead w hw).trans ?_
    refine ae_sumList_congr (splitWord w) _ _ fun p hp => ?_
    have hl := split_length_eq w p hp
    filter_upwards [hAEInner, hProductRead' p.2 (by omega)] with x hx hprod
    change WD p.1 MO x (product p.2 x) = WD p.1 Mout x (prod p.2 x)
    rw [hMO p.1 x hx,hprod]
  · intro k i hk
    have hLen : (List.ofFn i).length ≤ m := by simpa only [List.length_ofFn] using hk
    refine (hOutBound (List.ofFn i) hLen).trans_eq ?_
    change KO * LP = Cbound * ‖T‖ * wordMass s (fun w => ‖a w‖) * wordMass m (fun w => ‖u w‖)
    dsimp only [LP,Cbound,MA,MU]
    ring

run_cmd phase "SOURCE_EOF"
#print axioms the_same_smoothly_weighted_zero_order_bilinear_products_have_all_their_ordered_weak_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDZeroOrderConnectionProductsHaveTheirActualOrderedSobolevJets
