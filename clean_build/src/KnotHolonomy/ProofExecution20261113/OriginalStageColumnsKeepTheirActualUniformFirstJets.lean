import KnotHolonomy.ProofExecution20261113.OriginalProjectionWeightsHaveTheirActualSupportedRows
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalStageColumnsKeepTheirActualUniformFirstJets

universe u
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (AmbientMatrix FrameColumn SupportedCutoffs actualWeight actualColumn localProjection)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

def ExpectedActualStageColumnsHaveTheirSameSupportedClassicalFirstRows : Prop :=
  ∀ (I : Type u) [Fintype I] (O : I → Set E4) (η : I → E4 → ℝ)
    (h : I → I → E4 → SU2),
    let Ω := {x : E4 | ∃ q, 0 < η q x}
    let w := actualWeight η
    let H := fun i j x => (h i j x : Matrix2)
    let F := actualColumn η h
    SupportedCutoffs O η → (∀ i, IsOpen (O i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i j, ContDiffOn ℝ 1 (H i j) (O i ∩ O j)) →
    (∀ i, ContDiffOn ℝ 1 (F i) (Ω ∩ O i)) ∧
    ∀ i k x, x ∈ Ω ∩ O i → ∀ p : I × Fin 2, ∀ b : Fin 2,
      derivativeRow (F i) k x p b =
        Complex.ofReal (derivativeRow (E := ℝ) (w p.1) k x) * H p.1 i x p.2 b +
          (w p.1 x : ℂ) * derivativeRow (H p.1 i) k x p.2 b

def ExpectedActualStageCocycleConvergenceKeepsItsSameColumnFirstJets : Prop :=
  ∀ (I : Type u) [Fintype I] (O : I → Set E4) (η : I → E4 → ℝ)
    (g : ℕ → I → I → E4 → SU2) (h : I → I → E4 → SU2),
    let Ω := {x : E4 | ∃ q, 0 < η q x}
    let H := fun i j x => (h i j x : Matrix2)
    let G := fun n i j x => (g n i j x : Matrix2)
    let Fn := fun n => actualColumn η (g n)
    let F := actualColumn η h
    SupportedCutoffs O η → (∀ i, IsOpen (O i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i j, ContDiffOn ℝ 1 (H i j) (O i ∩ O j) ∧
      ∀ n, ContDiffOn ℝ 1 (G n i j) (O i ∩ O j)) →
    (∀ i j K, IsCompact K → K ⊆ O i ∩ O j →
      TendstoUniformlyOn (fun n => G n i j) (H i j) atTop K ∧
      ∀ k, TendstoUniformlyOn (fun n => derivativeRow (G n i j) k)
        (derivativeRow (H i j) k) atTop K) →
    ∀ i K, IsCompact K → K ⊆ Ω ∩ O i →
      TendstoUniformlyOn (fun n => Fn n i) (F i) atTop K ∧
      ∀ k, TendstoUniformlyOn (fun n => derivativeRow (Fn n i) k)
        (derivativeRow (F i) k) atTop K

def ExpectedActualStageProjectionProductsKeepTheirSameUniformFirstJets : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K : Set E4)
    (f : ℕ → E4 → FrameColumn I) (F : E4 → FrameColumn I),
    let Pn := fun n x => f n x * (f n x)ᴴ
    let P := fun x => F x * (F x)ᴴ
    let DPn := fun n k x => derivativeRow (f n) k x * (f n x)ᴴ +
      f n x * (derivativeRow (f n) k x)ᴴ
    let DP := fun k x => derivativeRow F k x * (F x)ᴴ + F x * (derivativeRow F k x)ᴴ
    IsOpen U → IsCompact K → K ⊆ U →
    ContDiffOn ℝ 1 F U → (∀ n, ContDiffOn ℝ 1 (f n) U) →
    TendstoUniformlyOn f F atTop K →
    (∀ k, TendstoUniformlyOn (fun n => derivativeRow (f n) k) (derivativeRow F k) atTop K) →
    ContDiffOn ℝ 1 P U ∧ (∀ n, ContDiffOn ℝ 1 (Pn n) U) ∧
    (∀ k x, x ∈ U → derivativeRow P k x = DP k x ∧
      ∀ n, derivativeRow (Pn n) k x = DPn n k x) ∧
    TendstoUniformlyOn Pn P atTop K ∧
    ∀ k, TendstoUniformlyOn (fun n => DPn n k) (DP k) atTop K


open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (the_actual_finite_cutoffs_normalize_on_their_same_cover)
open OriginalProjectionWeightsHaveTheirActualSupportedRows
  (the_same_actual_projection_weights_have_their_supported_ordered_rows)

set_option Elab.async false
set_option maxRecDepth 4096

private def assembleColumn {I : Type u} (A : I → Matrix2) : FrameColumn I :=
  fun p b => A p.1 p.2 b

private theorem derivativeRow_entry {m n : Type*} [Fintype m] [Fintype n]
    {f : E4 → Matrix m n ℂ} {x : E4} (hf : DifferentiableAt ℝ f x)
    (k : Fin 4) (i : m) (j : n) :
    derivativeRow (fun y => f y i j) k x = derivativeRow f k x i j := by
  have hi := (hasFDerivAt_pi'.mp hf.hasFDerivAt) i
  have hij := (hasFDerivAt_pi'.mp hi) j
  rw [derivativeRow, hij.fderiv]
  rfl

private theorem zero_row_of_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E4 → E} {x : E4} (h : f =ᶠ[𝓝 x] fun _ => 0) (k : Fin 4) :
    derivativeRow f k x = 0 := by
  have he := DFunLike.congr_fun (h.fderiv_eq (𝕜 := ℝ)) (S4StereographicMetric.basis k)
  simpa only [derivativeRow, fderiv_const_apply, _root_.zero_apply] using he

private theorem supported_block_first {W : Set E4} {a : E4 → ℝ} {H : E4 → Matrix2}
    {x : E4} (ha : ContDiffAt ℝ 1 a x) (hH : ContDiffOn ℝ 1 H W) (hW : IsOpen W)
    (hSupport : x ∈ tsupport a → x ∈ W) :
    ContDiffAt ℝ 1 (fun y => a y • H y) x ∧
      ∀ k, derivativeRow (fun y => a y • H y) k x =
        derivativeRow a k x • H x + a x • derivativeRow H k x := by
  by_cases hx : x ∈ tsupport a
  · have hHx := hH.contDiffAt (hW.mem_nhds (hSupport hx))
    refine ⟨ha.smul hHx, fun k => ?_⟩
    simp only [derivativeRow, fderiv_fun_smul (ha.differentiableAt one_ne_zero)
      (hHx.differentiableAt one_ne_zero), _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
    exact add_comm _ _
  · have hZero : a =ᶠ[𝓝 x] (fun _ : E4 => 0) := by
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hGerm : (fun y => a y • H y) =ᶠ[𝓝 x] (fun _ : E4 => (0 : Matrix2)) := by
      filter_upwards [hZero] with y hy
      rw [hy, zero_smul]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hGerm, fun k => ?_⟩
    rw [zero_row_of_germ hGerm k, zero_row_of_germ hZero k, hZero.eq_of_nhds,
      zero_smul, zero_smul, add_zero]

theorem the_actual_stage_columns_have_their_same_supported_classical_first_rows :
    ExpectedActualStageColumnsHaveTheirSameSupportedClassicalFirstRows.{u} := by
  intro I _ O η h Ω w H F hη hO hH
  have hΩ : IsOpen Ω := by
    have hUnion : Ω = ⋃ i, {x : E4 | 0 < η i x} := by
      ext x
      simp [Ω]
    rw [hUnion]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (hO i).2.continuous
  obtain ⟨_, _, _, _, hwSupport, hwSmooth⟩ :=
    the_actual_finite_cutoffs_normalize_on_their_same_cover I O Ω η hη (fun _ hx => hx)
  have hBlock (i j : I) (x : E4) (hx : x ∈ Ω ∩ O i) :
      ContDiffAt ℝ 1 (fun y => w j y • H j i y) x ∧
        ∀ k, derivativeRow (fun y => w j y • H j i y) k x =
          derivativeRow (w j) k x • H j i x + w j x • derivativeRow (H j i) k x :=
    supported_block_first
      (((hwSmooth (fun l => (hO l).2) j).contDiffAt (hΩ.mem_nhds hx.1)).of_le (by simp))
      (hH j i) ((hO j).1.inter (hO i).1) (fun hy => ⟨hwSupport j hy, hx.2⟩)
  have hRead (i : I) (p : I × Fin 2) (b : Fin 2) :
      (fun y => F i y p b) = fun y => (w p.1 y • H p.1 i y : Matrix2) p.2 b := by
    funext y
    simp only [F, H, w, actualColumn, Matrix.smul_apply, Complex.real_smul]
  have hF (i : I) : ContDiffOn ℝ 1 (F i) (Ω ∩ O i) := by
    refine contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun b => ?_
    rw [hRead i p b]
    intro x hx
    have hm := (hBlock i p.1 x hx).1
    exact ((contDiffAt_pi.1 (contDiffAt_pi.1 hm p.2) b)).contDiffWithinAt
  refine ⟨hF, ?_⟩
  intro i k x hx p b
  have hf := ((hF i).contDiffAt ((hΩ.inter (hO i).1).mem_nhds hx)).differentiableAt one_ne_zero
  have hb := (hBlock i p.1 x hx).1.differentiableAt one_ne_zero
  rw [← derivativeRow_entry hf k p b, hRead i p b, derivativeRow_entry hb k p.2 b,
    (hBlock i p.1 x hx).2 k]
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]

private theorem uniform_column {I : Type u} [Fintype I] {K : Set E4}
    {f : I → ℕ → E4 → Matrix2} {F : I → E4 → Matrix2}
    (h : ∀ j, TendstoUniformlyOn (f j) (F j) atTop K) :
    TendstoUniformlyOn (fun n x => assembleColumn (fun j => f j n x))
      (fun x => assembleColumn (fun j => F j x)) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Filter.eventually_all.mpr
    (fun j => (Metric.tendstoUniformlyOn_iff.mp (h j)) ε hε)] with n hn
  intro x hx
  rw [dist_eq_norm, Matrix.norm_lt_iff hε]
  intro p b
  have hp := hn p.1 x hx
  rw [dist_eq_norm] at hp
  exact (Matrix.norm_entry_le_entrywise_sup_norm (F p.1 x - f p.1 n x)
    (i := p.2) (j := b)).trans_lt hp


private theorem uniform_pair_on {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K : Set E4} {f : ℕ → E4 → X} {F : E4 → X} {g : ℕ → E4 → Y} {G : E4 → Y}
    (hf : TendstoUniformlyOn f F atTop K) (hg : TendstoUniformlyOn g G atTop K) :
    TendstoUniformlyOn (fun n x => (f n x, g n x)) (fun x => (F x, G x)) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf ε hε,
    Metric.tendstoUniformlyOn_iff.mp hg ε hε] with n hn hm x hx
  rw [Prod.dist_eq]
  exact max_lt (hn x hx) (hm x hx)


private theorem uniform_add_on {E : Type*} [NormedAddCommGroup E] {K : Set E4}
    {f g : ℕ → E4 → E} {A B : E4 → E}
    (hf : TendstoUniformlyOn f A atTop K) (hg : TendstoUniformlyOn g B atTop K) :
    TendstoUniformlyOn (fun n x => f n x + g n x) (fun x => A x + B x) atTop K :=
  uniformContinuous_add.comp_tendstoUniformlyOn (uniform_pair_on hf hg)

private theorem uniform_supported_smul {K S : Set E4} {a : E4 → ℝ}
    {f : ℕ → E4 → Matrix2} {F : E4 → Matrix2}
    (hK : IsCompact K) (ha : ContinuousOn a K)
    (hZero : ∀ x ∈ K, x ∉ S → a x = 0)
    (h : TendstoUniformlyOn f F atTop S) :
    TendstoUniformlyOn (fun n x => a x • f n x) (fun x => a x • F x) atTop K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha
  let M := max 1 C
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / M) (div_pos hε hM)] with n hn
  intro x hx
  by_cases hxS : x ∈ S
  · have hSmall := hn x hxS
    rw [dist_eq_norm] at hSmall ⊢
    rw [← smul_sub, norm_smul]
    calc
      _ ≤ M * ‖F x - f n x‖ := mul_le_mul_of_nonneg_right
        ((hC x hx).trans (le_max_right _ _)) (norm_nonneg _)
      _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hSmall
  · simpa only [hZero x hx hxS, zero_smul, dist_self] using hε

theorem the_actual_stage_cocycle_convergence_keeps_its_same_column_first_jets :
    ExpectedActualStageCocycleConvergenceKeepsItsSameColumnFirstJets.{u} := by
  intro I _ O η g h Ω H G Fn F hη hO hC hU i K hK hSub
  obtain ⟨χ, N, w, _, hKN, _, _, _, _, _, _, hw, hDws, _, _, hwJet⟩ :=
    the_same_actual_projection_weights_have_their_supported_ordered_rows
      I O η K hη (fun j => (hO j).2) hK (hSub.trans inter_subset_left)
  let S (j : I) := K ∩ tsupport (w j)
  have hS (j : I) : IsCompact (S j) :=
    hK.inter_right (isClosed_tsupport (w j))
  have hSO (j : I) : S j ⊆ O j ∩ O i :=
    fun _ hx => ⟨((hw j).2.2 hx.2).2, (hSub hx.1).2⟩
  let d (j : I) (k : Fin 4) := derivativeRow (w j) k
  have hD (j : I) (k : Fin 4) : Continuous (d j k) :=
    (((hw j).1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hz (j : I) (x : E4) (hx : x ∈ K) (hxS : x ∉ S j) : w j x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs => hxS ⟨hx, hs⟩
  have hdz (j : I) (k : Fin 4) (x : E4) (hx : x ∈ K) (hxS : x ∉ S j) : d j k x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs => hxS ⟨hx, hDws j k hs⟩
  have hw1 (j : I) (x : E4) (hx : x ∈ K) :
      w j x = actualWeight η j x := (hwJet j x (hKN hx)).1
  have hd1 (j : I) (k : Fin 4) (x : E4) (hx : x ∈ K) :
      d j k x = derivativeRow (actualWeight η j) k x := (hwJet j x (hKN hx)).2.1 k
  have hWeighted (j : I) :
      TendstoUniformlyOn (fun n x => w j x • G n j i x) (fun x => w j x • H j i x) atTop K :=
    uniform_supported_smul hK (hw j).1.continuous.continuousOn (hz j)
      (hU j i (S j) (hS j) (hSO j)).1
  have hWeightedD (j : I) (k : Fin 4) :
      TendstoUniformlyOn (fun n x => d j k x • G n j i x + w j x • derivativeRow (G n j i) k x)
        (fun x => d j k x • H j i x + w j x • derivativeRow (H j i) k x) atTop K :=
    uniform_add_on
      (uniform_supported_smul hK (hD j k).continuousOn (hdz j k) (hU j i (S j) (hS j) (hSO j)).1)
      (uniform_supported_smul hK (hw j).1.continuous.continuousOn (hz j)
        ((hU j i (S j) (hS j) (hSO j)).2 k))
  have hRead (a : I → I → E4 → SU2) (x : E4) (hx : x ∈ K) :
      assembleColumn (fun j => w j x • (a j i x : Matrix2)) = actualColumn η a i x := by
    ext p b
    simp only [assembleColumn, Matrix.smul_apply, Complex.real_smul, hw1 _ _ hx, actualColumn]
  have hReadD (a : I → I → E4 → SU2)
      (ha : ∀ j l, ContDiffOn ℝ 1 (fun x => (a j l x : Matrix2)) (O j ∩ O l))
      (k : Fin 4) (x : E4) (hx : x ∈ K) :
      assembleColumn (fun j => d j k x • (a j i x : Matrix2) +
        w j x • derivativeRow (fun y => (a j i y : Matrix2)) k x) =
        derivativeRow (actualColumn η a i) k x := by
    ext p b
    change (d p.1 k x • (a p.1 i x : Matrix2) +
      w p.1 x • derivativeRow (fun y => (a p.1 i y : Matrix2)) k x) p.2 b =
      derivativeRow (actualColumn η a i) k x p b
    rw [(the_actual_stage_columns_have_their_same_supported_classical_first_rows
      I O η a hη hO ha).2 i k x (hSub hx) p b, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.real_smul, hw1 _ _ hx, hd1 _ _ _ hx]
  refine ⟨?_, fun k => ?_⟩
  · exact ((uniform_column hWeighted).congr (Eventually.of_forall (fun n x hx => hRead (g n) x hx))).congr_right
      (fun x hx => hRead h x hx)
  · exact ((uniform_column (fun j => hWeightedD j k)).congr
      (Eventually.of_forall (fun n x hx => hReadD (g n) (fun j l => (hC j l).2 n) k x hx))).congr_right
      (fun x hx => hReadD h (fun j l => (hC j l).1) k x hx)



private def columnAdjoint {I : Type u} [Fintype I] :
    FrameColumn I →L[ℝ] Matrix (Fin 2) (I × Fin 2) ℂ :=
  (show FrameColumn I →ₗ[ℝ] Matrix (Fin 2) (I × Fin 2) ℂ from
    ⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_add⟩, fun a A => by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply]⟩).toContinuousLinearMap

private theorem columnProduct {I : Type u} [Fintype I] :
    IsBoundedBilinearMap ℝ
      (fun p : FrameColumn I × Matrix (Fin 2) (I × Fin 2) ℂ => p.1 * p.2) := by
  refine ⟨Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, (fun c x y => Matrix.mul_smul x c y), ?_⟩
  refine ⟨2, by norm_num, fun A B => ?_⟩
  apply (Matrix.norm_le_iff (by positivity)).2
  intro i j
  rw [Matrix.mul_apply]
  calc
    ‖∑ l : Fin 2, A i l * B l j‖ ≤ ∑ l : Fin 2, ‖A i l * B l j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun l _ => by
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = 2 * ‖A‖ * ‖B‖ := by simp [Finset.sum_const, mul_assoc]

private theorem projection_first {I : Type u} [Fintype I] {U : Set E4}
    {F : E4 → FrameColumn I} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ContDiffOn ℝ 1 (fun x => F x * (F x)ᴴ) U ∧
      ∀ k x, x ∈ U → derivativeRow (fun y => F y * (F y)ᴴ) k x =
        derivativeRow F k x * (F x)ᴴ + F x * (derivativeRow F k x)ᴴ := by
  let A := columnAdjoint (I := I)
  have hAF : ContDiffOn ℝ 1 (fun x => A (F x)) U := A.contDiff.comp_contDiffOn hF
  refine ⟨(columnProduct (I := I)).contDiff.comp_contDiffOn (hF.prodMk hAF), ?_⟩
  intro k x hx
  have hd := (hF.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have ha := A.hasFDerivAt.comp x hd.hasFDerivAt
  have hprod := ((columnProduct (I := I)).hasFDerivAt (F x, A (F x))).comp x
    (hd.hasFDerivAt.prodMk ha)
  have hp := DFunLike.congr_fun hprod.fderiv (S4StereographicMetric.basis k)
  change derivativeRow (fun y => F y * (F y)ᴴ) k x = _ at hp
  rw [hp]
  exact add_comm _ _

private theorem uniform_continuous_on_compact_limit {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y]
    {K : Set E4} {F : E4 → X} {f : ℕ → E4 → X} {g : X → Y}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hg : Continuous g)
    (h : TendstoUniformlyOn f F atTop K) :
    TendstoUniformlyOn (fun n x => g (f n x)) (fun x => g (F x)) atTop K := by
  let C := Metric.cthickening 1 (F '' K)
  have hC : IsCompact C := (hK.image_of_continuousOn hF).cthickening
  have hLim : MapsTo F K C := fun x hx =>
    Metric.self_subset_cthickening _ (mem_image_of_mem F hx)
  have hSeq : ∀ᶠ n in atTop, MapsTo (f n) K C := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with n hn x hx
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem F hx)
      (by rw [dist_comm]; exact (hn x hx).le)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hSeq hLim
    (hC.uniformContinuousOn_of_continuous hg.continuousOn) h

private theorem uniform_column_product {I : Type u} [Fintype I]
    {K : Set E4} {f g : ℕ → E4 → FrameColumn I} {F G : E4 → FrameColumn I}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hf : TendstoUniformlyOn f F atTop K) (hg : TendstoUniformlyOn g G atTop K) :
    TendstoUniformlyOn (fun n x => f n x * (g n x)ᴴ) (fun x => F x * (G x)ᴴ) atTop K := by
  let : ProperSpace (FrameColumn I × FrameColumn I) := FiniteDimensional.proper ℝ _
  have hProduct : Continuous (fun p : FrameColumn I × FrameColumn I => p.1 * p.2ᴴ) :=
    (columnProduct (I := I)).continuous.comp
      (continuous_fst.prodMk ((columnAdjoint (I := I)).continuous.comp continuous_snd))
  exact uniform_continuous_on_compact_limit hK (hF.prodMk hG) hProduct (uniform_pair_on hf hg)

theorem the_actual_stage_projection_products_keep_their_same_uniform_first_jets :
    ExpectedActualStageProjectionProductsKeepTheirSameUniformFirstJets.{u} := by
  intro I _ _ U K f F Pn P DPn DP hU hK hKU hF hf hValues hRows
  have hProjection := projection_first hU hF
  have hStage (n : ℕ) := projection_first hU (hf n)
  have hFCont : ContinuousOn F K := hF.continuousOn.mono hKU
  have hDCont (k : Fin 4) : ContinuousOn (derivativeRow F k) K :=
    ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hKU
  refine ⟨hProjection.1, fun n => (hStage n).1,
    fun k x hx => ⟨hProjection.2 k x hx, fun n => (hStage n).2 k x hx⟩,
    uniform_column_product hK hFCont hFCont hValues hValues, fun k => ?_⟩
  exact uniform_add_on
    (uniform_column_product hK (hDCont k) hFCont (hRows k) hValues)
    (uniform_column_product hK hFCont (hDCont k) hValues (hRows k))


end KnotHolonomy.ProofExecution20261113.OriginalStageColumnsKeepTheirActualUniformFirstJets
