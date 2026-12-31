import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 900000

namespace KnotHolonomy.ProofExecution20261113.OriginalColumnApproximantsReachTheirActualWeakPolarFrames

universe u
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection (FrameColumn AmbientMatrix)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (actualPolarTest actualPolarComparison IsNativeProjection)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
  (StrongSixOn SmoothSecondApproximation WeakSecondJet derivativeRow chainFirst chainSecond)
open OriginalLocalWeakSixJetsHaveTheirActualSupportedApproximation (strongSixOnWindow)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)

open scoped Matrix.Norms.Elementwise in
def EntrywiseFrameApproximation {I : Type u} [Fintype I]
    (K W : Set E4) (f : ℕ → E4 → FrameColumn I) (F : E4 → FrameColumn I)
    (DF : Fin 4 → E4 → FrameColumn I) (JF : Fin 4 → Fin 4 → E4 → FrameColumn I) : Prop :=
  (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n)) ∧
  ContinuousOn F K ∧ (∀ i, ContinuousOn (DF i) K) ∧
  TendstoUniformlyOn f F atTop K ∧
  (∀ i, TendstoUniformlyOn (fun n => D (f n) i) (DF i) atTop K) ∧
  strongSixOnWindow W f F ∧
  (∀ i, strongSixOnWindow W (fun n => D (f n) i) (DF i)) ∧
  (∀ j i, strongSixOnWindow W (fun n => D (D (f n) i) j) (JF j i)) ∧
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K →
    ‖f n x‖ ≤ M ∧ ‖F x‖ ≤ M ∧ ∀ i, ‖D (f n) i x‖ ≤ M ∧ ‖DF i x‖ ≤ M

open scoped Matrix.Norms.L2Operator

def fixedProjectionFirst {I : Type u} [Fintype I]
    (F : E4 → FrameColumn I) (DF : Fin 4 → E4 → FrameColumn I)
    (i : Fin 4) (x : E4) : AmbientMatrix I :=
  DF i x * (F x)ᴴ + F x * (DF i x)ᴴ

def fixedProjectionSecond {I : Type u} [Fintype I]
    (F : E4 → FrameColumn I) (DF : Fin 4 → E4 → FrameColumn I)
    (JF : Fin 4 → Fin 4 → E4 → FrameColumn I) (j i : Fin 4) (x : E4) : AmbientMatrix I :=
  JF j i x * (F x)ᴴ + DF i x * (DF j x)ᴴ + DF j x * (DF i x)ᴴ + F x * (JF j i x)ᴴ

def ExpectedActualFrameColumnNormChangePreservesItsExactJet : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (K W : Set E4)
    (f : ℕ → E4 → FrameColumn I) (F : E4 → FrameColumn I)
    (DF : Fin 4 → E4 → FrameColumn I) (JF : Fin 4 → Fin 4 → E4 → FrameColumn I),
    IsOpen W → W ⊆ K → EntrywiseFrameApproximation K W f F DF JF →
    SmoothSecondApproximation W f F DF JF ∧
    ContinuousOn F K ∧ (∀ i, ContinuousOn (DF i) K) ∧
    TendstoUniformlyOn f F atTop K ∧
    (∀ i, TendstoUniformlyOn (fun n => derivativeRow (f n) i) (DF i) atTop K) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K →
      ‖f n x‖ ≤ M ∧ ‖F x‖ ≤ M ∧ ∀ i, ‖derivativeRow (f n) i x‖ ≤ M ∧ ‖DF i x‖ ≤ M

def ExpectedActualFrameAdjointsKeepTheirSameOrderedApproximation : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (W : Set E4)
    (f : ℕ → E4 → FrameColumn I) (F : E4 → FrameColumn I)
    (DF : Fin 4 → E4 → FrameColumn I) (JF : Fin 4 → Fin 4 → E4 → FrameColumn I),
    IsOpen W → SmoothSecondApproximation W f F DF JF →
    SmoothSecondApproximation W (fun n x => (f n x)ᴴ) (fun x => (F x)ᴴ)
      (fun i x => (DF i x)ᴴ) (fun j i x => (JF j i x)ᴴ)

def ExpectedActualColumnProductsHaveTheirSameProjectionJets : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (K W : Set E4)
    (f : ℕ → E4 → FrameColumn I) (F : E4 → FrameColumn I)
    (DF : Fin 4 → E4 → FrameColumn I) (JF : Fin 4 → Fin 4 → E4 → FrameColumn I),
    let p := fun n x => f n x * (f n x)ᴴ
    let P := fun x => F x * (F x)ᴴ
    let DP := fixedProjectionFirst F DF
    let JP := fixedProjectionSecond F DF JF
    IsOpen W → Bornology.IsBounded W → W ⊆ K →
    SmoothSecondApproximation W f F DF JF →
    ContinuousOn F K → (∀ i, ContinuousOn (DF i) K) →
    TendstoUniformlyOn f F atTop K →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K →
      ‖f n x‖ ≤ M ∧ ‖F x‖ ≤ M ∧ ∀ i, ‖derivativeRow (f n) i x‖ ≤ M ∧ ‖DF i x‖ ≤ M) →
    SmoothSecondApproximation W p P DP JP ∧ WeakSecondJet W P DP JP ∧
    ContinuousOn P K ∧ (∀ i, ContinuousOn (DP i) K) ∧ TendstoUniformlyOn p P atTop K

def ExpectedActualNativeProjectionDefectControlsItsPolarTest : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P Q : AmbientMatrix I),
    IsNativeProjection P → actualPolarTest P Q = P * (Q - P) * P ∧
    ‖actualPolarTest P Q‖ ≤ ‖Q - P‖

def ExpectedActualUniformProjectionTailHasItsSameCompactPolarBuffer : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (K : Set E4)
    (p : ℕ → E4 → AmbientMatrix I) (P Q : E4 → AmbientMatrix I),
    IsCompact K → ContinuousOn P K → ContinuousOn Q K →
    (∀ x ∈ K, IsNativeProjection (P x) ∧ ‖Q x - P x‖ < 1) →
    TendstoUniformlyOn p P atTop K →
    ∃ (N : ℕ) (C : Set (AmbientMatrix I × AmbientMatrix I)),
      IsCompact C ∧ (∀ y ∈ C, ‖actualPolarTest y.1 y.2‖ < 1) ∧
      MapsTo (fun x => (P x, Q x)) K C ∧
      ∀ n, MapsTo (fun x => (p (n + N) x, Q x)) K C

def ExpectedActualSmoothJetTailKeepsItsSameOrderedLimit : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Set E4) (f : ℕ → E4 → E) (F : E4 → E)
    (DF : Fin 4 → E4 → E) (JF : Fin 4 → Fin 4 → E4 → E) (N : ℕ),
    SmoothSecondApproximation W f F DF JF →
    SmoothSecondApproximation W (fun n => f (n + N)) F DF JF

def ExpectedActualFixedSmoothTargetPairsWithTheSameProjectionJet : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K W : Set E4)
    (p : ℕ → E4 → AmbientMatrix I) (P Q : E4 → AmbientMatrix I)
    (DP : Fin 4 → E4 → AmbientMatrix I) (JP : Fin 4 → Fin 4 → E4 → AmbientMatrix I),
    let DQ := fun i => derivativeRow Q i
    let JQ := fun j i => derivativeRow (DQ i) j
    IsOpen U → IsCompact K → K ⊆ U → IsOpen W → W ⊆ K →
    ContDiffOn ℝ ∞ Q U → SmoothSecondApproximation W p P DP JP →
    SmoothSecondApproximation W (fun n x => (p n x, Q x)) (fun x => (P x, Q x))
      (fun i x => (DP i x, DQ i x)) (fun j i x => (JP j i x, JQ j i x))

def ExpectedActualProjectionJetPassesToTheSameFixedTargetPolar : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K W : Set E4)
    (p : ℕ → E4 → AmbientMatrix I) (P Q : E4 → AmbientMatrix I)
    (DP : Fin 4 → E4 → AmbientMatrix I) (JP : Fin 4 → Fin 4 → E4 → AmbientMatrix I),
    let a := fun x => (P x, Q x)
    let g := fun pq : AmbientMatrix I × AmbientMatrix I => actualPolarComparison pq.1 pq.2
    let V := fun x => actualPolarComparison (P x) (Q x)
    let DV := chainFirst g a (fun i x => (DP i x, derivativeRow Q i x))
    let JV := chainSecond g a (fun i x => (DP i x, derivativeRow Q i x))
      (fun j i x => (JP j i x, derivativeRow (derivativeRow Q i) j x))
    IsOpen U → IsCompact K → K ⊆ U → IsOpen W → Bornology.IsBounded W → W ⊆ K →
    ContDiffOn ℝ ∞ Q U → ContinuousOn P K →
    (∀ x ∈ K, IsNativeProjection (P x) ∧ ‖Q x - P x‖ < 1) →
    TendstoUniformlyOn p P atTop K → SmoothSecondApproximation W p P DP JP →
    ∃ (N : ℕ) (C : Set (AmbientMatrix I × AmbientMatrix I)),
      IsCompact C ∧ (∀ y ∈ C, ‖actualPolarTest y.1 y.2‖ < 1) ∧
      MapsTo a K C ∧ (∀ n, MapsTo (fun x => (p (n + N) x, Q x)) K C) ∧
      SmoothSecondApproximation W (fun n x => actualPolarComparison (p (n + N) x) (Q x)) V DV JV ∧
      WeakSecondJet W V DV JV

def ExpectedActualFixedPolarAndColumnGiveTheirSameFrameApproximation : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (W : Set E4)
    (P Q V : E4 → AmbientMatrix I) (F : E4 → FrameColumn I)
    (v : ℕ → E4 → AmbientMatrix I) (f : ℕ → E4 → FrameColumn I)
    (DV : Fin 4 → E4 → AmbientMatrix I) (DF : Fin 4 → E4 → FrameColumn I)
    (JV : Fin 4 → Fin 4 → E4 → AmbientMatrix I) (JF : Fin 4 → Fin 4 → E4 → FrameColumn I),
    let G := fun x => V x * F x
    let DG := fun i x => DV i x * F x + V x * DF i x
    let JG := fun j i x => JV j i x * F x + DV i x * DF j x + DV j x * DF i x + V x * JF j i x
    IsOpen W → Bornology.IsBounded W →
    (∀ x ∈ W, IsNativeProjection (P x) ∧ IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1 ∧
      V x = actualPolarComparison (P x) (Q x) ∧ (F x)ᴴ * F x = 1 ∧ F x * (F x)ᴴ = P x) →
    (∀ i, ContinuousOn (DV i) W ∧ ContinuousOn (DF i) W) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W, ‖V x‖ ≤ M ∧ ‖F x‖ ≤ M ∧ ∀ i, ‖DV i x‖ ≤ M ∧ ‖DF i x‖ ≤ M) →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ W → ‖v n x‖ ≤ M ∧ ‖f n x‖ ≤ M ∧
      ∀ i, ‖derivativeRow (v n) i x‖ ≤ M ∧ ‖derivativeRow (f n) i x‖ ≤ M) →
    SmoothSecondApproximation W v V DV JV → SmoothSecondApproximation W f F DF JF →
    SmoothSecondApproximation W (fun n x => v n x * f n x) G DG JG ∧
    WeakSecondJet W G DG JG ∧
    ∀ x ∈ W, (G x)ᴴ * G x = 1 ∧ G x * (G x)ᴴ = Q x ∧ (V x)ᴴ * G x = F x

def ExpectedActualColumnFeedsItsOriginalWeakPolarFrameInOneTail : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (U K W : Set E4)
    (f : ℕ → E4 → FrameColumn I) (F : E4 → FrameColumn I)
    (DF : Fin 4 → E4 → FrameColumn I) (JF : Fin 4 → Fin 4 → E4 → FrameColumn I)
    (P Q : E4 → AmbientMatrix I),
    let p := fun n x => f n x * (f n x)ᴴ
    let DP := fixedProjectionFirst F DF
    let JP := fixedProjectionSecond F DF JF
    let a := fun x => (P x, Q x)
    let g := fun pq : AmbientMatrix I × AmbientMatrix I => actualPolarComparison pq.1 pq.2
    let V := fun x => actualPolarComparison (P x) (Q x)
    let DV := chainFirst g a (fun i x => (DP i x, derivativeRow Q i x))
    let JV := chainSecond g a (fun i x => (DP i x, derivativeRow Q i x))
      (fun j i x => (JP j i x, derivativeRow (derivativeRow Q i) j x))
    let G := fun x => V x * F x
    let DG := fun i x => DV i x * F x + V x * DF i x
    let JG := fun j i x => JV j i x * F x + DV i x * DF j x + DV j x * DF i x + V x * JF j i x
    IsOpen U → IsCompact K → K ⊆ U → IsOpen W → Bornology.IsBounded W → W ⊆ K →
    ContDiffOn ℝ ∞ Q U → EntrywiseFrameApproximation K W f F DF JF →
    (∀ x ∈ K, P x = F x * (F x)ᴴ ∧ (F x)ᴴ * F x = 1 ∧
      IsNativeProjection (P x) ∧ IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1) →
    ∃ (N : ℕ) (C : Set (AmbientMatrix I × AmbientMatrix I)),
      IsCompact C ∧ (∀ y ∈ C, ‖actualPolarTest y.1 y.2‖ < 1) ∧
      MapsTo a K C ∧ (∀ n, MapsTo (fun x => (p (n + N) x, Q x)) K C) ∧
      SmoothSecondApproximation W (fun n x => p (n + N) x) P DP JP ∧
      SmoothSecondApproximation W (fun n x => actualPolarComparison (p (n + N) x) (Q x)) V DV JV ∧
      WeakSecondJet W V DV JV ∧
      SmoothSecondApproximation W
        (fun n x => actualPolarComparison (p (n + N) x) (Q x) * f (n + N) x) G DG JG ∧
      WeakSecondJet W G DG JG ∧
      ∀ x ∈ W, (G x)ᴴ * G x = 1 ∧ G x * (G x)ᴴ = Q x ∧ (V x)ᴴ * G x = F x


open OriginalWeakPolarComparisonCarriesItsActualSobolevJets
open scoped Matrix

private theorem strongSix_congr_on {E : Type*} [NormedAddCommGroup E] {W : Set E4}
    {f g : ℕ → E4 → E} {F G : E4 → E} (hW : IsOpen W)
    (h : StrongSixOn W f F) (hf : ∀ n, EqOn (f n) (g n) W) (hF : EqOn F G W) :
    StrongSixOn W g G := by
  let μ : Measure E4 := volume.restrict W
  have hfg (n : ℕ) : f n =ᵐ[μ] g n := by
    filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx using hf n hx
  have hFG : F =ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx using hF hx
  exact ⟨fun n => (h.1 n).ae_eq (hfg n), h.2.1.ae_eq hFG,
    h.2.2.congr (fun n => eLpNorm_congr_ae ((hfg n).sub hFG))⟩

private theorem derivativeRow_congr_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f g : E4 → E} (hW : IsOpen W) (h : EqOn f g W) :
    ∀ i, EqOn (derivativeRow f i) (derivativeRow g i) W := by
  intro i x hx
  have he : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hW.mem_nhds hx) (fun _ hy => h hy)
  exact congrArg (fun L : E4 →L[ℝ] E => L (S4StereographicMetric.basis i)) he.fderiv_eq

private theorem derivativeRow_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {f : E4 → E} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (derivativeRow f i) W :=
  (hf.fderiv_of_isOpen (m := ∞) hW (by simp)).clm_apply contDiffOn_const

private theorem derivativeRow_comp_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : E4 → E} {x : E4} (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    derivativeRow (L ∘ f) i x = L (derivativeRow f i x) :=
  congrArg (fun K : E4 →L[ℝ] F => K (S4StereographicMetric.basis i))
    (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem map_strongSix {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {W : Set E4} (hW : IsOpen W) {f : ℕ → E4 → E} {a : E4 → E}
    (h : StrongSixOn W f a) : StrongSixOn W (fun n => L ∘ f n) (L ∘ a) :=
  the_actual_uniform_coefficients_multiply_the_same_strong_lp_six_values E F W
    (fun _ _ => L) (fun _ => L) f a ‖L‖ hW h (fun _ => continuousOn_const)
    continuousOn_const (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => L) atTop (𝓝 L)).tendstoUniformlyOn_const W)

private theorem uniform_congr_on {E : Type*} [UniformSpace E] {K : Set E4}
    {f g : ℕ → E4 → E} {F G : E4 → E} (h : TendstoUniformlyOn f F atTop K)
    (hf : ∀ n, EqOn (f n) (g n) K) (hF : EqOn F G K) : TendstoUniformlyOn g G atTop K :=
  (h.congr (Eventually.of_forall hf)).congr_right hF

private theorem map_ordered_approximation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {W : Set E4} (hW : IsOpen W)
    {f : ℕ → E4 → E} {a : E4 → E} {Da : Fin 4 → E4 → E} {Ja : Fin 4 → Fin 4 → E4 → E}
    (h : SmoothSecondApproximation W f a Da Ja) :
    SmoothSecondApproximation W (fun n => L ∘ f n) (L ∘ a)
      (fun i => L ∘ Da i) (fun j i => L ∘ Ja j i) := by
  have hFirst (n : ℕ) (i : Fin 4) : EqOn (L ∘ derivativeRow (f n) i)
      (derivativeRow (L ∘ f n) i) W := by
    intro x hx
    exact (derivativeRow_comp_linear L
      (((h.1.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i).symm
  have hSecond (n : ℕ) (j i : Fin 4) : EqOn (L ∘ derivativeRow (derivativeRow (f n) i) j)
      (derivativeRow (derivativeRow (L ∘ f n) i) j) W := by
    intro x hx
    exact (derivativeRow_comp_linear L
      (((derivativeRow_contDiffOn hW (h.1.1 n) i).contDiffAt (hW.mem_nhds hx)).differentiableAt
        (by simp)) j).symm.trans (derivativeRow_congr_on hW (hFirst n i) j hx)
  refine ⟨⟨fun n => L.contDiff.comp_contDiffOn (h.1.1 n),
    L.uniformContinuous.comp_tendstoUniformlyOn h.1.2.1, map_strongSix L hW h.1.2.2.1,
    fun i => strongSix_congr_on hW (map_strongSix L hW (h.1.2.2.2 i))
      (fun n => hFirst n i) (fun _ _ => rfl)⟩,
    fun i => uniform_congr_on (L.uniformContinuous.comp_tendstoUniformlyOn (h.2.1 i))
      (fun n => hFirst n i) (fun _ _ => rfl), ?_,
    fun j i => strongSix_congr_on hW (map_strongSix L hW (h.2.2.2 j i))
      (fun n => hSecond n j i) (fun _ _ => rfl)⟩
  obtain ⟨M, hM, bound⟩ := h.2.2.1
  refine ⟨‖L‖ * M, mul_nonneg (norm_nonneg _) hM, ?_⟩
  intro n x hx i
  rw [← hFirst n i hx]
  exact ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound n x hx i).1 (norm_nonneg _)),
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound n x hx i).2 (norm_nonneg _))⟩

/-- A private view of the same matrix that selects its elementwise norm. -/
private def EntryColumn (I : Type u) := FrameColumn I

private instance {I : Type u} [Fintype I] : NormedAddCommGroup (EntryColumn I) :=
  Matrix.normedAddCommGroup

open scoped Matrix.Norms.Elementwise in
private instance {I : Type u} [Fintype I] : NormedSpace ℝ (EntryColumn I) :=
  Matrix.normedSpace

private instance {I : Type u} [Fintype I] : FiniteDimensional ℝ (EntryColumn I) :=
  inferInstanceAs (FiniteDimensional ℝ (FrameColumn I))

private def columnNormEquiv (I : Type u) [Fintype I] : EntryColumn I ≃L[ℝ] FrameColumn I :=
  (show EntryColumn I ≃ₗ[ℝ] FrameColumn I from
    { toFun := fun A => A
      invFun := fun A => A
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

theorem the_actual_frame_column_norm_change_preserves_its_exact_jet :
    ExpectedActualFrameColumnNormChangePreservesItsExactJet.{u} := by
  intro I _ _ K W f F DF JF hW hWK h
  let f₀ : ℕ → E4 → EntryColumn I := f
  let F₀ : E4 → EntryColumn I := F
  let D₀ : Fin 4 → E4 → EntryColumn I := DF
  let J₀ : Fin 4 → Fin 4 → E4 → EntryColumn I := JF
  change (∀ n, ContDiff ℝ ∞ (f₀ n) ∧ HasCompactSupport (f₀ n)) ∧
    ContinuousOn F₀ K ∧ (∀ i, ContinuousOn (D₀ i) K) ∧
    TendstoUniformlyOn f₀ F₀ atTop K ∧
    (∀ i, TendstoUniformlyOn (fun n => derivativeRow (f₀ n) i) (D₀ i) atTop K) ∧
    StrongSixOn W f₀ F₀ ∧
    (∀ i, StrongSixOn W (fun n => derivativeRow (f₀ n) i) (D₀ i)) ∧
    (∀ j i, StrongSixOn W (fun n => derivativeRow (derivativeRow (f₀ n) i) j) (J₀ j i)) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n x, x ∈ K →
      ‖f₀ n x‖ ≤ M ∧ ‖F₀ x‖ ≤ M ∧
      ∀ i, ‖derivativeRow (f₀ n) i x‖ ≤ M ∧ ‖D₀ i x‖ ≤ M) at h
  obtain ⟨hs, hc, hdc, hu, hdu, hl, hdl, hjl, M, hM, hb⟩ := h
  let L := (columnNormEquiv I).toContinuousLinearMap
  have source : SmoothSecondApproximation W f₀ F₀ D₀ J₀ :=
    ⟨⟨fun n => (hs n).1.contDiffOn, hu.mono hWK, hl, hdl⟩, fun i => (hdu i).mono hWK,
      ⟨M, hM, fun n x hx i => (hb n x (hWK hx)).2.2 i⟩, hjl⟩
  have hRow (n : ℕ) (i : Fin 4) (x : E4) :
      derivativeRow (f n) i x = L (derivativeRow (f₀ n) i x) :=
    derivativeRow_comp_linear L ((hs n).1.differentiable (by simp) x) i
  have approx : SmoothSecondApproximation W f F DF JF := map_ordered_approximation L hW source
  refine ⟨approx, L.continuous.comp_continuousOn hc,
    fun i => L.continuous.comp_continuousOn (hdc i),
    L.uniformContinuous.comp_tendstoUniformlyOn hu, ?_, ?_⟩
  · intro i
    exact uniform_congr_on (L.uniformContinuous.comp_tendstoUniformlyOn (hdu i))
      (fun n x _ => (hRow n i x).symm) (fun _ _ => rfl)
  · refine ⟨‖L‖ * M, mul_nonneg L.opNorm_nonneg hM, ?_⟩
    intro n x hx
    obtain ⟨hn, hF, hD⟩ := hb n x hx
    have bound (A : EntryColumn I) (hA : ‖A‖ ≤ M) : ‖L A‖ ≤ ‖L‖ * M :=
      (L.le_opNorm A).trans (mul_le_mul_of_nonneg_left hA L.opNorm_nonneg)
    exact ⟨bound _ hn, bound _ hF, fun i => ⟨(congrArg norm (hRow n i x)).le.trans
      (bound _ (hD i).1), bound _ (hD i).2⟩⟩

private def adjointLinear {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix m n ℂ →L[ℝ] Matrix n m ℂ :=
  (show Matrix m n ℂ →ₗ[ℝ] Matrix n m ℂ from
    ⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_add⟩, fun c A => by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply]⟩).toContinuousLinearMap

theorem the_actual_frame_adjoints_keep_their_same_ordered_approximation :
    ExpectedActualFrameAdjointsKeepTheirSameOrderedApproximation.{u} := by
  intro I _ _ W f F DF JF hW hf
  exact map_ordered_approximation adjointLinear hW hf

private def matrixProduct {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] :
    Matrix m n ℂ →L[ℝ] Matrix n l ℂ →L[ℝ] Matrix m l ℂ :=
  (show IsBoundedBilinearMap ℝ (fun p : Matrix m n ℂ × Matrix n l ℂ => p.1 * p.2) from
    ⟨fun x y z => Matrix.add_mul x y z, fun c x y => Matrix.smul_mul c x y,
      fun x y z => Matrix.mul_add x y z, fun c x y => Matrix.mul_smul x c y,
      ⟨1, one_pos, fun x y => by simpa only [one_mul] using Matrix.l2_opNorm_mul x y⟩⟩
    ).toContinuousLinearMap

private theorem projection_uniform {I : Type u} [Fintype I] [DecidableEq I]
    {K : Set E4} {f : ℕ → E4 → FrameColumn I} {F : E4 → FrameColumn I}
    (hu : TendstoUniformlyOn f F atTop K) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ n x, x ∈ K → ‖f n x‖ ≤ M ∧ ‖F x‖ ≤ M) :
    TendstoUniformlyOn (fun n x => f n x * (f n x)ᴴ) (fun x => F x * (F x)ᴴ) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let δ := ε / (2 * M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
  intro x hx
  let A := f n x
  let B := F x
  have hAB : ‖A - B‖ ≤ δ := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hn x hx).le
  have hsplit : A * Aᴴ - B * Bᴴ = (A - B) * Aᴴ + B * (A - B)ᴴ := by
    rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]
    abel
  change dist (B * Bᴴ) (A * Aᴴ) < ε
  rw [dist_comm, dist_eq_norm, hsplit]
  calc
    _ ≤ ‖A - B‖ * ‖A‖ + ‖B‖ * ‖A - B‖ := by
      apply (norm_add_le _ _).trans
      simpa only [Matrix.l2_opNorm_conjTranspose] using
        add_le_add (Matrix.l2_opNorm_mul (A - B) Aᴴ) (Matrix.l2_opNorm_mul B (A - B)ᴴ)
    _ ≤ δ * M + M * δ := add_le_add
      (mul_le_mul hAB (hb n x hx).1 (norm_nonneg _) hδ.le)
      (mul_le_mul (hb n x hx).2 hAB (norm_nonneg _) hM)
    _ < ε := by
      have he : δ * (2 * M + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith only [he, hδ]

theorem the_actual_column_products_have_their_same_projection_jets :
    ExpectedActualColumnProductsHaveTheirSameProjectionJets.{u} := by
  intro I _ _ K W f F DF JF p P DP JP hW hb hWK hf hc hdc hu hbound
  obtain ⟨M, hM, hM'⟩ := hbound
  have ha := the_actual_frame_adjoints_keep_their_same_ordered_approximation I W f F DF JF hW hf
  have hadj (i : Fin 4) : ContinuousOn (fun x => (DF i x)ᴴ) K :=
    (adjointLinear (m := _) (n := _)).continuous.comp_continuousOn (hdc i)
  have haF : ContinuousOn (fun x => (F x)ᴴ) K :=
    (adjointLinear (m := _) (n := _)).continuous.comp_continuousOn hc
  have hAn (n : ℕ) (i : Fin 4) (x : E4) (hx : x ∈ W) :
      derivativeRow (fun x => (f n x)ᴴ) i x = (derivativeRow (f n) i x)ᴴ :=
    derivativeRow_comp_linear (adjointLinear (m := I × Fin 2) (n := Fin 2))
      (((hf.1.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i
  have hProd := the_actual_smooth_bilinear_product_keeps_its_same_ordered_weak_jet
    (FrameColumn I) _ (AmbientMatrix I) W matrixProduct f (fun n x => (f n x)ᴴ) F
      (fun x => (F x)ᴴ) DF (fun i x => (DF i x)ᴴ) JF (fun j i x => (JF j i x)ᴴ) hW hb
      (fun i => ⟨(hdc i).mono hWK, (hadj i).mono hWK⟩)
      ⟨M, hM, fun x hx => by
        obtain ⟨_, hF, hD⟩ := hM' 0 x (hWK hx)
        exact ⟨hF, by rwa [Matrix.l2_opNorm_conjTranspose], fun i => ⟨(hD i).2,
          by simpa only [Matrix.l2_opNorm_conjTranspose] using (hD i).2⟩⟩⟩
      ⟨M, hM, fun n x hx => by
        obtain ⟨hn, _, hD⟩ := hM' n x (hWK hx)
        exact ⟨hn, by rwa [Matrix.l2_opNorm_conjTranspose], fun i => ⟨(hD i).1,
          by rw [hAn n i x hx, Matrix.l2_opNorm_conjTranspose]; exact (hD i).1⟩⟩⟩ hf ha
  refine ⟨hProd.1, hProd.2, ?_, ?_, projection_uniform hu hM (fun n x hx =>
    ⟨(hM' n x hx).1, (hM' n x hx).2.1⟩)⟩
  · exact ((matrixProduct (m := _) (n := Fin 2) (l := _)).continuous.comp_continuousOn hc).clm_apply haF
  · intro i
    exact (((matrixProduct (m := _) (n := Fin 2) (l := _)).continuous.comp_continuousOn
      (hdc i)).clm_apply haF).add
      (((matrixProduct (m := _) (n := Fin 2) (l := _)).continuous.comp_continuousOn hc).clm_apply (hadj i))



theorem the_actual_native_projection_defect_controls_its_polar_test :
    ExpectedActualNativeProjectionDefectControlsItsPolarTest.{u} := by
  intro I _ _ P Q hP
  have he : actualPolarTest P Q = P * (Q - P) * P := by
    unfold actualPolarTest
    rw [Matrix.mul_sub, Matrix.sub_mul, hP.2.1, hP.2.1]
    abel
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [hP.1, hP.2.1] at hn
  have hle : ‖P‖ ≤ 1 := by nlinarith [norm_nonneg P]
  refine ⟨he, ?_⟩
  rw [he]
  calc
    _ ≤ ‖P * (Q - P)‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖P‖ * ‖Q - P‖) * ‖P‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖Q - P‖) * 1 := by gcongr
    _ = _ := by simp

open OriginalCoulombPolarComparisonHasItsSameQuantitativeJets
  (the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain)

private theorem uniform_fixed_pair {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set E4} {p : ℕ → E4 → E} {P : E4 → E} (Q : E4 → F)
    (h : TendstoUniformlyOn p P atTop K) :
    TendstoUniformlyOn (fun n x => (p n x, Q x)) (fun x => (P x, Q x)) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn
  intro x hx
  simpa only [Prod.dist_eq, dist_self, max_lt_iff, hε, and_true] using
    (show max (dist (P x) (p n x)) 0 < ε from max_lt (hn x hx) hε)

theorem the_actual_uniform_projection_tail_has_its_same_compact_polar_buffer :
    ExpectedActualUniformProjectionTailHasItsSameCompactPolarBuffer.{u} := by
  intro I _ _ K p P Q hK hP hQ hclose hu
  let a : E4 → AmbientMatrix I × AmbientMatrix I := fun x => (P x, Q x)
  let A := a '' K
  let S : Set (AmbientMatrix I × AmbientMatrix I) := {pq | ‖actualPolarTest pq.1 pq.2‖ < 1}
  have hA : IsCompact A := hK.image_of_continuousOn (hP.prodMk hQ)
  have hS : IsOpen S := (the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain I).1
  have hAS : A ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((the_actual_native_projection_defect_controls_its_polar_test I
      (P x) (Q x) (hclose x hx).1).2).trans_lt (hclose x hx).2
  obtain ⟨δ, hδ, hCS⟩ := hA.exists_cthickening_subset_open hS hAS
  let C := Metric.cthickening δ A
  let : ProperSpace (AmbientMatrix I × AmbientMatrix I) := FiniteDimensional.proper ℝ _
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (uniform_fixed_pair Q hu) δ hδ)
  refine ⟨N, C, hA.cthickening, fun y hy => hCS hy,
    fun x hx => Metric.self_subset_cthickening _ ⟨x, hx, rfl⟩, ?_⟩
  intro n x hx
  exact Metric.mem_cthickening_of_dist_le _ (a x) δ A ⟨x, hx, rfl⟩
    (by rw [dist_comm]; exact (hN (n + N) (Nat.le_add_left N n) x hx).le)

private theorem uniform_nat_tail {E : Type*} [PseudoMetricSpace E] {W : Set E4}
    {f : ℕ → E4 → E} {F : E4 → E} (h : TendstoUniformlyOn f F atTop W) (N : ℕ) :
    TendstoUniformlyOn (fun n => f (n + N)) F atTop W :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)

private theorem strongSix_nat_tail {E : Type*} [NormedAddCommGroup E] {W : Set E4}
    {f : ℕ → E4 → E} {F : E4 → E} (h : StrongSixOn W f F) (N : ℕ) :
    StrongSixOn W (fun n => f (n + N)) F :=
  ⟨fun n => h.1 (n + N), h.2.1, h.2.2.comp (tendsto_add_atTop_nat N)⟩

theorem the_actual_smooth_jet_tail_keeps_its_same_ordered_limit :
    ExpectedActualSmoothJetTailKeepsItsSameOrderedLimit.{u} := by
  intro E _ _ W f F DF JF N h
  obtain ⟨M, hM, hB⟩ := h.2.2.1
  exact ⟨⟨fun n => h.1.1 (n + N), uniform_nat_tail h.1.2.1 N, strongSix_nat_tail h.1.2.2.1 N,
    fun i => strongSix_nat_tail (h.1.2.2.2 i) N⟩, fun i => uniform_nat_tail (h.2.1 i) N,
    ⟨M, hM, fun n => hB (n + N)⟩, fun j i => strongSix_nat_tail (h.2.2.2 j i) N⟩

private theorem strongSix_fixed_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set E4} {p : ℕ → E4 → E} {P : E4 → E} (Q : E4 → F)
    (h : StrongSixOn W p P) (hQ : MemLp Q 6 ((volume : Measure E4).restrict W)) :
    StrongSixOn W (fun n x => (p n x, Q x)) (fun x => (P x, Q x)) := by
  let L := ContinuousLinearMap.inl ℝ E F
  let R := ContinuousLinearMap.inr ℝ E F
  have hPair {z : E4 → E} (hz : MemLp z 6 ((volume : Measure E4).restrict W)) :
      MemLp (fun x => (z x, Q x)) 6 ((volume : Measure E4).restrict W) := by
    have hs := (hz.continuousLinearMap_comp L).add (hQ.continuousLinearMap_comp R)
    change MemLp (fun x => L (z x) + R (Q x)) 6 ((volume : Measure E4).restrict W) at hs
    simpa only [L, R, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      Prod.add_def, add_zero, zero_add] using hs
  refine ⟨fun n => hPair (h.1 n), hPair h.2.1, ?_⟩
  have hsame (n : ℕ) :
      (fun x => (p n x, Q x) - (P x, Q x)) = fun x => L (p n x - P x) := by
    funext x
    simp [L, Prod.sub_def]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => zero_le)
  intro n
  change eLpNorm (fun x => (p n x, Q x) - (P x, Q x)) 6 ((volume : Measure E4).restrict W) ≤
    eLpNorm (fun x => p n x - P x) 6 ((volume : Measure E4).restrict W)
  rw [hsame n]
  apply eLpNorm_mono ((L.continuous.comp_aestronglyMeasurable
    ((h.1 n).sub h.2.1).aestronglyMeasurable))
  intro x
  simp [L, Prod.norm_def]

private theorem derivativeRow_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : E4 → E} {q : E4 → F} {x : E4}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) (i : Fin 4) :
    derivativeRow (fun y => (p y, q y)) i x = (derivativeRow p i x, derivativeRow q i x) :=
  congrArg (fun L : E4 →L[ℝ] E × F => L (S4StereographicMetric.basis i))
    (hp.hasFDerivAt.prodMk hq.hasFDerivAt).fderiv

private theorem compact_norm_bound {E : Type*} [NormedAddCommGroup E]
    {K : Set E4} {f : E4 → E} (hK : IsCompact K) (hf : ContinuousOn f K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hf.norm).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun x hx => (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private theorem compact_window_memLp {E : Type*} [NormedAddCommGroup E]
    {K W : Set E4} {f : E4 → E} (hK : IsCompact K) (hW : IsOpen W) (hWK : W ⊆ K)
    (hf : ContinuousOn f K) : MemLp f 6 ((volume : Measure E4).restrict W) := by
  let : IsFiniteMeasure ((volume : Measure E4).restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hK.isBounded.subset hWK).measure_lt_top⟩
  obtain ⟨M, _, hM⟩ := compact_norm_bound hK hf
  refine MemLp.of_bound ((hf.mono hWK).aestronglyMeasurable hW.measurableSet) M ?_
  filter_upwards [ae_restrict_mem (μ := volume) hW.measurableSet] with x hx using hM x (hWK hx)

theorem the_actual_fixed_smooth_target_pairs_with_the_same_projection_jet :
    ExpectedActualFixedSmoothTargetPairsWithTheSameProjectionJet.{u} := by
  intro I _ _ U K W p P Q DP JP DQ JQ hU hK hKU hW hWK hQ hp
  have hQU (i : Fin 4) : ContDiffOn ℝ ∞ (DQ i) U := derivativeRow_contDiffOn hU hQ i
  have hQW := hQ.mono (hWK.trans hKU)
  have hDQW (i : Fin 4) := (hQU i).mono (hWK.trans hKU)
  have hQK := hQ.continuousOn.mono hKU
  have hDQK (i : Fin 4) := (hQU i).continuousOn.mono hKU
  have hJQK (j i : Fin 4) := (derivativeRow_contDiffOn hU (hQU i) j).continuousOn.mono hKU
  have hFirst (n : ℕ) (i : Fin 4) :
      EqOn (fun x => (derivativeRow (p n) i x, DQ i x))
        (derivativeRow (fun x => (p n x, Q x)) i) W := by
    intro x hx
    exact (derivativeRow_pair (((hp.1.1 n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
      ((hQW.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) i).symm
  have hSecond (n : ℕ) (j i : Fin 4) :
      EqOn (fun x => (derivativeRow (derivativeRow (p n) i) j x, JQ j i x))
        (derivativeRow (derivativeRow (fun x => (p n x, Q x)) i) j) W := by
    intro x hx
    have hp' := derivativeRow_contDiffOn hW (hp.1.1 n) i
    exact (derivativeRow_pair ((hp'.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
      (((hDQW i).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) j).symm.trans
      (derivativeRow_congr_on hW (hFirst n i) j hx)
  refine ⟨⟨fun n => (hp.1.1 n).prodMk hQW, uniform_fixed_pair Q hp.1.2.1,
    strongSix_fixed_pair Q hp.1.2.2.1 (compact_window_memLp hK hW hWK hQK),
    fun i => strongSix_congr_on hW
      (strongSix_fixed_pair (DQ i) (hp.1.2.2.2 i) (compact_window_memLp hK hW hWK (hDQK i)))
      (fun n => hFirst n i) (fun _ _ => rfl)⟩,
    fun i => uniform_congr_on (uniform_fixed_pair (DQ i) (hp.2.1 i))
      (fun n => hFirst n i) (fun _ _ => rfl), ?_,
    fun j i => strongSix_congr_on hW
      (strongSix_fixed_pair (JQ j i) (hp.2.2.2 j i) (compact_window_memLp hK hW hWK (hJQK j i)))
      (fun n => hSecond n j i) (fun _ _ => rfl)⟩
  obtain ⟨M, hM, hMp⟩ := hp.2.2.1
  let qrows : E4 → Fin 4 → AmbientMatrix I := fun x i => DQ i x
  have hqrows : ContinuousOn qrows K := continuousOn_pi.mpr hDQK
  obtain ⟨R, _, hR⟩ := compact_norm_bound hK hqrows
  refine ⟨max M R, hM.trans (le_max_left _ _), ?_⟩
  intro n x hx i
  have hi : ‖DQ i x‖ ≤ max M R :=
    (norm_le_pi_norm (qrows x) i).trans ((hR x (hWK hx)).trans (le_max_right _ _))
  rw [← hFirst n i hx]
  exact ⟨norm_prod_le_iff.mpr ⟨(hMp n x hx i).1.trans (le_max_left _ _), hi⟩,
    norm_prod_le_iff.mpr ⟨(hMp n x hx i).2.trans (le_max_left _ _), hi⟩⟩

theorem the_actual_projection_jet_passes_to_the_same_fixed_target_polar :
    ExpectedActualProjectionJetPassesToTheSameFixedTargetPolar.{u} := by
  intro I _ _ U K W p P Q DP JP a g V DV JV hU hK hKU hW hB hWK hQ hP hclose hu hp
  obtain ⟨N, C, hC, hs, ha, htail⟩ :=
    the_actual_uniform_projection_tail_has_its_same_compact_polar_buffer I K p P Q hK hP
      (hQ.continuousOn.mono hKU) hclose hu
  have ht := the_actual_smooth_jet_tail_keeps_its_same_ordered_limit (AmbientMatrix I) W p P DP JP N hp
  have hpair := the_actual_fixed_smooth_target_pairs_with_the_same_projection_jet I U K W
    (fun n => p (n + N)) P Q DP JP hU hK hKU hW hWK hQ ht
  have hv := the_actual_weak_polar_comparison_has_its_identical_fixed_qsecond_jet I W C
    (fun n => p (n + N)) P Q (fun i x => (DP i x, derivativeRow Q i x))
    (fun j i x => (JP j i x, derivativeRow (derivativeRow Q i) j x))
    hW hB hC hs (fun n => (htail n).mono_left hWK) (ha.mono_left hWK) hpair
  exact ⟨N, C, hC, hs, ha, htail, hv.1, hv.2⟩

theorem the_actual_fixed_polar_and_column_give_their_same_frame_approximation :
    ExpectedActualFixedPolarAndColumnGiveTheirSameFrameApproximation.{u} := by
  intro I _ _ W P Q V F v f DV DF JV JF G DG JG hW hB hAt hCont hBound hBoundN hv hf
  have hprod := the_actual_smooth_bilinear_product_keeps_its_same_ordered_weak_jet
    (AmbientMatrix I) (FrameColumn I) (FrameColumn I) W matrixProduct v f V F DV DF JV JF
    hW hB hCont hBound hBoundN hv hf
  exact ⟨hprod.1, the_actual_polar_frame_product_keeps_its_same_weak_jets_and_image I W
    P Q V F v f DV DF JV JF hW hB hAt hBound hBoundN hCont hv hf⟩



private theorem approximation_limit_congr_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E4} {p : ℕ → E4 → E} {P P' : E4 → E}
    {DP : Fin 4 → E4 → E} {JP : Fin 4 → Fin 4 → E4 → E}
    (hW : IsOpen W) (h : SmoothSecondApproximation W p P DP JP) (hPP' : EqOn P P' W) :
    SmoothSecondApproximation W p P' DP JP :=
  ⟨⟨h.1.1, h.1.2.1.congr_right hPP',
    strongSix_congr_on hW h.1.2.2.1 (fun _ _ _ => rfl) hPP', h.1.2.2.2⟩, h.2⟩

theorem the_actual_column_feeds_its_original_weak_polar_frame_in_one_tail :
    ExpectedActualColumnFeedsItsOriginalWeakPolarFrameInOneTail.{u} := by
  intro I _ _ U K W f F DF JF P Q p DP JP a g V DV JV G DG JG hU hK hKU hW hB hWK hQ hf hAt
  obtain ⟨hfW, hFc, hDFc, hFu, _, hFbound⟩ :=
    the_actual_frame_column_norm_change_preserves_its_exact_jet I K W f F DF JF hW hWK hf
  let P₀ : E4 → AmbientMatrix I := fun x => F x * (F x)ᴴ
  have he : EqOn P₀ P K := fun x hx => (hAt x hx).1.symm
  have hprod := the_actual_column_products_have_their_same_projection_jets I K W f F DF JF
    hW hB hWK hfW hFc hDFc hFu hFbound
  have hp : SmoothSecondApproximation W p P DP JP :=
    approximation_limit_congr_on hW hprod.1 (he.mono hWK)
  have hPc : ContinuousOn P K := hprod.2.2.1.congr (fun x hx => (he hx).symm)
  have hDPc : ∀ i, ContinuousOn (DP i) K := hprod.2.2.2.1
  have hpu : TendstoUniformlyOn p P atTop K := hprod.2.2.2.2.congr_right he
  obtain ⟨N, C, hC, hSbuff, ha, htail, hv, hvweak⟩ :=
    the_actual_projection_jet_passes_to_the_same_fixed_target_polar I U K W p P Q DP JP
      hU hK hKU hW hB hWK hQ hPc (fun x hx => ⟨(hAt x hx).2.2.1, (hAt x hx).2.2.2.2⟩) hpu hp
  let v := fun n x => actualPolarComparison (p (n + N) x) (Q x)
  let S : Set (AmbientMatrix I × AmbientMatrix I) := {pq | ‖actualPolarTest pq.1 pq.2‖ < 1}
  have hs := the_actual_polar_comparison_is_jointly_smooth_on_its_own_open_domain I
  have hg : ContDiffOn ℝ ∞ g S := hs.2
  have hS : IsOpen S := hs.1
  have hCS : C ⊆ S := hSbuff
  have haq : ContinuousOn a K := hPc.prodMk (hQ.continuousOn.mono hKU)
  have hQRows (i : Fin 4) : ContinuousOn (derivativeRow Q i) K :=
    (derivativeRow_contDiffOn hU hQ i).continuousOn.mono hKU
  have hDg : ContinuousOn (fderiv ℝ g) S :=
    (hg.fderiv_of_isOpen (m := ∞) hS (by simp)).continuousOn
  have hDV (i : Fin 4) : ContinuousOn (DV i) W :=
    (hDg.comp (haq.mono hWK) ((ha.mono_left hWK).mono_right hCS)).clm_apply
      (((hDPc i).prodMk (hQRows i)).mono hWK)
  obtain ⟨L, hL, hLbound, _⟩ :=
    the_actual_compact_spectral_values_control_the_same_two_differential_operators
      (AmbientMatrix I × AmbientMatrix I) (AmbientMatrix I) C S g hC hS hCS hg
  obtain ⟨M, hM, hMbound⟩ := hFbound
  obtain ⟨R, hR, hRbound⟩ := hv.2.2.1
  let B := max (max L M) R
  have hLB : L ≤ B := (le_max_left L M).trans (le_max_left _ _)
  have hMB : M ≤ B := (le_max_right L M).trans (le_max_left _ _)
  have hRB : R ≤ B := le_max_right _ _
  have hBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ W, ‖V x‖ ≤ B ∧ ‖F x‖ ≤ B ∧
      ∀ i, ‖DV i x‖ ≤ B ∧ ‖DF i x‖ ≤ B := by
    refine ⟨B, hL.trans hLB, ?_⟩
    intro x hx
    have hxK := hWK hx
    refine ⟨(hLbound (a x) (ha hxK)).1.trans hLB, (hMbound 0 x hxK).2.1.trans hMB, ?_⟩
    intro i
    exact ⟨(hRbound 0 x hx i).2.trans hRB, ((hMbound 0 x hxK).2.2 i).2.trans hMB⟩
  have hBoundN : ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, x ∈ W → ‖v n x‖ ≤ B ∧ ‖f (n + N) x‖ ≤ B ∧
      ∀ i, ‖derivativeRow (v n) i x‖ ≤ B ∧ ‖derivativeRow (f (n + N)) i x‖ ≤ B := by
    refine ⟨B, hR.trans hRB, ?_⟩
    intro n x hx
    have hxK := hWK hx
    refine ⟨(hLbound (p (n + N) x, Q x) (htail n hxK)).1.trans hLB,
      (hMbound (n + N) x hxK).1.trans hMB, ?_⟩
    intro i
    exact ⟨(hRbound n x hx i).1.trans hRB, ((hMbound (n + N) x hxK).2.2 i).1.trans hMB⟩
  have hfTail := the_actual_smooth_jet_tail_keeps_its_same_ordered_limit (FrameColumn I) W f F DF JF N hfW
  have hFrame := the_actual_fixed_polar_and_column_give_their_same_frame_approximation I W
    P Q V F v (fun n => f (n + N)) DV DF JV JF hW hB
    (fun x hx => by
      obtain ⟨heq, hFF, hP, hQ, hclose⟩ := hAt x (hWK hx)
      exact ⟨hP, hQ, hclose, rfl, hFF, heq.symm⟩)
    (fun i => ⟨hDV i, (hDFc i).mono hWK⟩) hBound hBoundN hv hfTail
  exact ⟨N, C, hC, hSbuff, ha, htail,
    the_actual_smooth_jet_tail_keeps_its_same_ordered_limit (AmbientMatrix I) W p P DP JP N hp,
    hv, hvweak, hFrame.1, hFrame.2.1, hFrame.2.2⟩

end KnotHolonomy.ProofExecution20261113.OriginalColumnApproximantsReachTheirActualWeakPolarFrames

