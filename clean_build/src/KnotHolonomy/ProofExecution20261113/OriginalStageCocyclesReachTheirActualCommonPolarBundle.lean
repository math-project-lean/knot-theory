import KnotHolonomy.ProofExecution20261113.OriginalFiniteCoulombCocycleHasItsAmbientProjection
import KnotHolonomy.ProofExecution20261113.OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
import KnotHolonomy.ProofExecution20261113.OriginalCoulombPolarComparisonHasItsSameQuantitativeJets
import KnotHolonomy.ProofExecution20261113.OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames

noncomputable section
open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.L2Operator
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 950000

namespace KnotHolonomy.ProofExecution20261113.OriginalStageCocyclesReachTheirActualCommonPolarBundle

universe u v
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalFiniteCoulombCocycleHasItsAmbientProjection
  (FrameColumn AmbientMatrix SupportedCutoffs ActualCocycle actualWeight actualColumn localProjection deckBlocks)
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
  (actualPolarComparison actualPolarTest IsNativeProjection)
open OriginalAmbientCoulombProjectionHasItsActualInverseRoots (inverseRootCoeff)

open scoped Matrix.Norms.Elementwise in
def ActualStageOverlapLimits {I : Type u} [Fintype I] (O : I → Set E4) (η : I → E4 → ℝ)
    (C : I → Set E4) (hn : ℕ → I → I → E4 → SU2) (h : I → I → E4 → SU2) : Prop :=
  ∀ i j, TendstoUniformlyOn (fun n x => (hn n j i x : Matrix2)) (fun x => (h j i x : Matrix2))
    atTop (C i ∩ tsupport (η j) ∩ (O j ∩ O i))

def actualAveragedHom {I : Type u} [Fintype I]
    (η : I → E4 → ℝ) (h' h : I → I → E4 → SU2) (i : I) (x : E4) : Matrix2 :=
  ∑ j : I, (actualWeight η j x)^2 • ((h' i j x : Matrix2) * (h j i x : Matrix2))

def ExpectedActualStageChartWindowsHaveTheirSameCompactSupportedOverlaps : Prop :=
  ∀ (I : Type u) (O : I → Set E4) (η : I → E4 → ℝ) (C : I → Set E4),
    SupportedCutoffs O η → (∀ i, IsCompact (C i) ∧ C i ⊆ O i) →
    ∀ i j, C i ∩ tsupport (η j) ∩ (O j ∩ O i) = C i ∩ tsupport (η j) ∧
      IsCompact (C i ∩ tsupport (η j)) ∧ C i ∩ tsupport (η j) ⊆ O j ∩ O i

def ExpectedActualStageColumnsConvergeOnTheirSameCompactChartWindows : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (O : I → Set E4) (Ω : Set E4)
    (η : I → E4 → ℝ) (C : I → Set E4) (hn : ℕ → I → I → E4 → SU2) (h : I → I → E4 → SU2),
    SupportedCutoffs O η → (∀ x ∈ Ω, ∃ j, 0 < η j x) →
    (∀ i, IsCompact (C i) ∧ C i ⊆ Ω ∩ O i) → ActualStageOverlapLimits O η C hn h →
    ∀ i, TendstoUniformlyOn (fun n => actualColumn η (hn n) i) (actualColumn η h i) atTop (C i)

def ExpectedActualFiniteStageCocyclesHaveTheirSameNativeProjections : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (O : I → Set E4) (Ω : Set E4)
    (η : I → E4 → ℝ) (hn : ℕ → I → I → E4 → SU2),
    IsOpen Ω → Ω ⊆ ⋃ i, O i → (∀ i, IsOpen (O i)) → (∀ i, ContDiff ℝ ∞ (η i)) →
    SupportedCutoffs O η → (∀ x ∈ Ω, ∃ i, 0 < η i x) →
    (∀ n, ActualCocycle O (hn n)) →
    (∀ n i j, ContinuousOn (fun x => (hn n i j x : Matrix2)) (O i ∩ O j)) →
    ∃ Pn : ℕ → E4 → AmbientMatrix I,
      (∀ n, ContinuousOn (Pn n) Ω) ∧ (∀ n x, x ∈ Ω → IsNativeProjection (Pn n x)) ∧
      (∀ n i x, x ∈ Ω → x ∈ O i → Pn n x = localProjection η (hn n) i x) ∧
      ∀ Pn' : ℕ → E4 → AmbientMatrix I, (∀ n i x, x ∈ Ω → x ∈ O i →
        Pn' n x = localProjection η (hn n) i x) → ∀ n, EqOn (Pn' n) (Pn n) Ω

def ExpectedActualStageProjectionsConvergeOnTheirSameFiniteCover : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (K : Set E4) (C : I → Set E4)
    (Pn : ℕ → E4 → AmbientMatrix I) (P : E4 → AmbientMatrix I)
    (Fn : ℕ → I → E4 → FrameColumn I) (F : I → E4 → FrameColumn I),
    K ⊆ ⋃ i, C i → (∀ i, IsCompact (C i) ∧ ContinuousOn (F i) (C i)) →
    (∀ i, TendstoUniformlyOn (fun n => Fn n i) (F i) atTop (C i)) →
    (∀ n i x, x ∈ C i → Pn n x = Fn n i x * (Fn n i x)ᴴ) →
    (∀ i x, x ∈ C i → P x = F i x * (F i x)ᴴ) →
    TendstoUniformlyOn Pn P atTop K

def ExpectedActualNativeStagePolarsShareTheirSameLimitTail : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (K : Set E4)
    (Pn : ℕ → E4 → AmbientMatrix I) (P : E4 → AmbientMatrix I),
    IsCompact K → ContinuousOn P K → (∀ n, ContinuousOn (Pn n) K) →
    (∀ x ∈ K, IsNativeProjection (P x)) →
    (∀ n x, x ∈ K → IsNativeProjection (Pn n x)) →
    TendstoUniformlyOn Pn P atTop K →
    ∃ (N : ℕ) (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ n x, x ∈ K → ‖Pn (n + N) x - P x‖ ≤ ρ ∧
        ‖actualPolarTest (Pn (n + N) x) (P x)‖ ≤ ρ) ∧
      TendstoUniformlyOn (fun n x => actualPolarComparison (Pn (n + N) x) (P x)) P atTop K

def ExpectedActualStageHomReadsItsSameWeightedOverlapAverage : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (O : I → Set E4) (Ω : Set E4)
    (η : I → E4 → ℝ) (h' h : I → I → E4 → SU2) (i : I) (x : E4),
    let F := actualColumn η h i x
    let F' := actualColumn η h' i x
    let P := localProjection η h i x
    let P' := localProjection η h' i x
    let L := actualAveragedHom η h' h i x
    SupportedCutoffs O η → (∀ y ∈ Ω, ∃ j, 0 < η j y) → ActualCocycle O h' →
    x ∈ Ω → x ∈ O i →
    L = (F')ᴴ * F ∧ (F')ᴴ * (P' * P) * F = L ∧
    Fᴴ * actualPolarTest P P' * F = Lᴴ * L - 1

def ExpectedActualStageHomPolarUsesItsSameTwoByTwoInverseRoot : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (F F' : FrameColumn I)
    (P P' : AmbientMatrix I),
    let L := (F')ᴴ * F
    let Z := Lᴴ * L - 1
    let R₂ := ∑' m : ℕ, inverseRootCoeff m • Z ^ m
    Fᴴ * F = (1 : Matrix2) → (F')ᴴ * F' = (1 : Matrix2) →
    F * Fᴴ = P → F' * (F')ᴴ = P' → IsNativeProjection P → IsNativeProjection P' →
    ‖P' - P‖ < 1 →
    ‖Z‖ < 1 ∧ (F')ᴴ * actualPolarComparison P P' * F = L * R₂ ∧
    (L * R₂)ᴴ * (L * R₂) = 1 ∧ (L * R₂) * (L * R₂)ᴴ = 1

def ExpectedActualStagePolarsComposeIntoTheirSameSmoothImage : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (P' P Q : AmbientMatrix I),
    let V := actualPolarComparison P' P
    let R := actualPolarComparison P Q
    let C := R * V
    IsNativeProjection P' → IsNativeProjection P → IsNativeProjection Q →
    ‖P - P'‖ < 1 → ‖Q - P‖ < 1 →
    Cᴴ * C = P' ∧ C * Cᴴ = Q ∧ Q * C = C ∧ C * P' = C ∧
    Rᴴ * C = V ∧ Cᴴ * R = Vᴴ

def ExpectedOriginalStageCocyclesReachTheirActualCommonPolarBundle : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Γ : Type v)
    (O : I → Set E4) (Ω K : Set E4) (C : I → Set E4)
    (η : I → E4 → ℝ) (hn : ℕ → I → I → E4 → SU2) (h : I → I → E4 → SU2)
    (D : Γ → E4 → E4) (p : Γ → Equiv.Perm I) (w : Γ → I → E4 → SU2)
    (P Q : E4 → AmbientMatrix I),
    let B := fun g x => deckBlocks (p g) (w g) x
    let R := fun x => actualPolarComparison (P x) (Q x)
    let F := actualColumn η h
    let Fn := fun n => actualColumn η (hn n)
    IsOpen Ω → Ω ⊆ ⋃ i, O i → (∀ i, IsOpen (O i)) →
    (∀ i, ContDiff ℝ ∞ (η i)) → SupportedCutoffs O η → (∀ x ∈ Ω, ∃ i, 0 < η i x) →
    IsCompact K → K ⊆ Ω → (∀ i, IsCompact (C i) ∧ C i ⊆ K ∩ O i) → K ⊆ ⋃ i, C i →
    (∀ n, ActualCocycle O (hn n)) → ActualCocycle O h →
    (∀ n i j, ContinuousOn (fun x => (hn n i j x : Matrix2)) (O i ∩ O j)) →
    (∀ i j, ContinuousOn (fun x => (h i j x : Matrix2)) (O i ∩ O j)) →
    ActualStageOverlapLimits O η C hn h →
    (∀ g, MapsTo (D g) Ω Ω ∧ MapsTo (D g) K K) →
    (∀ g i, MapsTo (D g) (O i) (O (p g i))) →
    (∀ g i x, actualWeight η (p g i) (D g x) = actualWeight η i x) →
    (∀ g n i j x, x ∈ O i → x ∈ O j →
      hn n (p g i) (p g j) (D g x) = w g i x * hn n i j x * (w g j x)⁻¹) →
    (∀ g i j x, x ∈ O i → x ∈ O j →
      h (p g i) (p g j) (D g x) = w g i x * h i j x * (w g j x)⁻¹) →
    ContinuousOn P Ω → ContinuousOn Q K →
    (∀ i x, x ∈ Ω → x ∈ O i → P x = localProjection η h i x) →
    (∀ x ∈ K, IsNativeProjection (P x) ∧ IsNativeProjection (Q x) ∧ ‖Q x - P x‖ < 1) →
    (∀ g x, x ∈ K → Q (D g x) = B g x * Q x * (B g x)ᴴ) →
    ∃ (Pn : ℕ → E4 → AmbientMatrix I) (N : ℕ) (ρ : ℝ),
      let V := fun n x => actualPolarComparison (Pn (n + N) x) (P x)
      let T := fun n x => R x * V n x
      let gNative := fun n i x => (F i x)ᴴ * V n x * Fn (n + N) i x
      (∀ n, ContinuousOn (Pn n) Ω) ∧
      (∀ n i x, x ∈ Ω → x ∈ O i → Pn n x = localProjection η (hn n) i x) ∧
      TendstoUniformlyOn Pn P atTop K ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ n x, x ∈ K → ‖Pn (n + N) x - P x‖ ≤ ρ ∧
        ‖actualPolarTest (Pn (n + N) x) (P x)‖ ≤ ρ) ∧
      TendstoUniformlyOn V P atTop K ∧ TendstoUniformlyOn T R atTop K ∧
      (∀ n x, x ∈ K → (V n x)ᴴ * V n x = Pn (n + N) x ∧ V n x * (V n x)ᴴ = P x ∧
        (T n x)ᴴ * T n x = Pn (n + N) x ∧ T n x * (T n x)ᴴ = Q x ∧ (R x)ᴴ * T n x = V n x) ∧
      (∀ g n x, x ∈ K → V n (D g x) = B g x * V n x * (B g x)ᴴ ∧
        T n (D g x) = B g x * T n x * (B g x)ᴴ) ∧
      (∀ n i x, x ∈ K → x ∈ O i →
        let L := actualAveragedHom η h (hn (n + N)) i x
        gNative n i x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        gNative n i x = L * (∑' m : ℕ, inverseRootCoeff m • (Lᴴ * L - 1) ^ m) ∧
        (gNative n i x)ᴴ * gNative n i x = 1 ∧ gNative n i x * (gNative n i x)ᴴ = 1 ∧
        F i x * gNative n i x = V n x * Fn (n + N) i x) ∧
      (∀ n i j x, x ∈ K → x ∈ O i → x ∈ O j →
        gNative n i x * (hn (n + N) i j x : Matrix2) = (h i j x : Matrix2) * gNative n j x) ∧
      (∀ g n i x, x ∈ K → x ∈ O i →
        gNative n (p g i) (D g x) * (w g i x : Matrix2) = (w g i x : Matrix2) * gNative n i x) ∧
      ∀ i, TendstoUniformlyOn (fun n => gNative n i) (fun _ => (1 : Matrix2)) atTop (C i)


open OriginalFiniteCoulombCocycleHasItsAmbientProjection
open OriginalCoulombCocycleHasItsActualSmoothProjectionAndPolarMap
open OriginalAmbientCoulombProjectionHasItsActualInverseRoots
open OriginalCoulombPolarComparisonHasItsSameQuantitativeJets
open OriginalSmoothCoulombProjectionHasItsNativeQuaternionicFrames
open OriginalAmbientCoulombProjectionHasItsSmoothComparison
  (quaternionicConj the_actual_quaternionic_conjugation_is_its_real_isometric_involution)

private def finiteMatrixNormEquiv (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    (m → n → ℂ) ≃L[ℝ] Matrix m n ℂ :=
  (show (m → n → ℂ) ≃ₗ[ℝ] Matrix m n ℂ from
    { toFun := fun A => A
      invFun := fun A => A
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private theorem uniform_entry_read {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {K : Set E4} {A : ℕ → E4 → Matrix m n ℂ} {B : E4 → Matrix m n ℂ}
    (h : TendstoUniformlyOn A B atTop K) (i : m) (j : n) :
    TendstoUniformlyOn (fun k x => A k x i j) (fun x => B x i j) atTop K := by
  have h' : TendstoUniformlyOn (β := m → n → ℂ) A B atTop K :=
    (finiteMatrixNormEquiv m n).symm.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn h
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h' ε hε] with k hk x hx
  have hd : dist (fun i' j' => B x i' j') (fun i' j' => A k x i' j') < ε := hk x hx
  rw [dist_eq_norm] at hd ⊢
  change ‖fun i' j' => B x i' j' - A k x i' j'‖ < ε at hd
  exact ((norm_le_pi_norm (fun j' => B x i j' - A k x i j') j).trans
    (norm_le_pi_norm (fun i' j' => B x i' j' - A k x i' j') i)).trans_lt hd

private theorem uniform_of_matrix_entries {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {K : Set E4} {A : ℕ → E4 → Matrix m n ℂ} {B : E4 → Matrix m n ℂ}
    (h : ∀ i j, TendstoUniformlyOn (fun k x => A k x i j) (fun x => B x i j) atTop K) :
    TendstoUniformlyOn A B atTop K := by
  suffices he : TendstoUniformlyOn (β := m → n → ℂ) A B atTop K from
    (finiteMatrixNormEquiv m n).toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn he
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hE : ∀ᶠ k in atTop, ∀ i j x, x ∈ K → dist (B x i j) (A k x i j) < ε :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => Metric.tendstoUniformlyOn_iff.mp (h i j) ε hε
  filter_upwards [hE] with k hk x hx
  change dist (fun i j => B x i j) (fun i j => A k x i j) < ε
  rw [dist_eq_norm]
  change ‖fun i j => B x i j - A k x i j‖ < ε
  exact (pi_norm_lt_iff hε).mpr fun i => (pi_norm_lt_iff hε).mpr fun j => by
    simpa only [Pi.sub_apply, ← dist_eq_norm] using hk i j x hx

private theorem uniform_tail {E : Type*} [PseudoMetricSpace E] {K : Set E4}
    {f : ℕ → E4 → E} {F : E4 → E} (h : TendstoUniformlyOn f F atTop K) (N : ℕ) :
    TendstoUniformlyOn (fun n => f (n + N)) F atTop K :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
    (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)

private theorem uniform_pair {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set E4} {a : ℕ → E4 → E} {A : E4 → E} {b : ℕ → E4 → F} {B : E4 → F}
    (ha : TendstoUniformlyOn a A atTop K) (hb : TendstoUniformlyOn b B atTop K) :
    TendstoUniformlyOn (fun n x => (a n x, b n x)) (fun x => (A x, B x)) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ha ε hε,
    Metric.tendstoUniformlyOn_iff.mp hb ε hε] with n han hbn x hx
  rw [Prod.dist_eq]
  exact max_lt (han x hx) (hbn x hx)

private theorem uniform_const_sequence {E : Type*} [PseudoMetricSpace E]
    (K : Set E4) (A : E4 → E) : TendstoUniformlyOn (fun _ : ℕ => A) A atTop K :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ _ _ => by simpa

private theorem uniform_compact_image {E F : Type*} [MetricSpace E] [ProperSpace E]
    [MetricSpace F] {K : Set E4} {f : ℕ → E4 → E} {A : E4 → E} {g : E → F}
    (hK : IsCompact K) (hA : ContinuousOn A K) (hg : Continuous g)
    (h : TendstoUniformlyOn f A atTop K) :
    TendstoUniformlyOn (fun n x => g (f n x)) (fun x => g (A x)) atTop K := by
  let C := Metric.cthickening 1 (A '' K)
  have hC : IsCompact C := (hK.image_of_continuousOn hA).cthickening
  have hLim : MapsTo A K C := fun x hx => Metric.self_subset_cthickening _ (mem_image_of_mem A hx)
  have hSeq : ∀ᶠ n in atTop, MapsTo (f n) K C := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 one_pos] with n hn x hx
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem A hx)
      (by rw [dist_comm]; exact (hn x hx).le)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hSeq hLim
    (hC.uniformContinuousOn_of_continuous hg.continuousOn) h

private def matrixProduct {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] :
    Matrix m n ℂ →L[ℝ] Matrix n l ℂ →L[ℝ] Matrix m l ℂ :=
  (show IsBoundedBilinearMap ℝ (fun p : Matrix m n ℂ × Matrix n l ℂ => p.1 * p.2) from
    ⟨fun x y z => Matrix.add_mul x y z, fun c x y => Matrix.smul_mul c x y,
      fun x y z => Matrix.mul_add x y z, fun c x y => Matrix.mul_smul x c y,
      ⟨1, one_pos, fun x y => by simpa only [one_mul] using Matrix.l2_opNorm_mul x y⟩⟩
    ).toContinuousLinearMap

private def matrixAdjoint {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    Matrix m n ℂ →L[ℝ] Matrix n m ℂ :=
  (show Matrix m n ℂ →ₗ[ℝ] Matrix n m ℂ from
    ⟨⟨Matrix.conjTranspose, Matrix.conjTranspose_add⟩, fun c A => by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.smul_apply]⟩).toContinuousLinearMap

private theorem continuousOn_matrix_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] {K : Set E4} {f : E4 → Matrix m n ℂ} {g : E4 → Matrix n l ℂ}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ContinuousOn (fun x => f x * g x) K :=
  ((matrixProduct (m := m) (n := n) (l := l)).continuous.comp_continuousOn hf).clm_apply hg

private theorem uniform_matrix_mul {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l] {K : Set E4} {f : ℕ → E4 → Matrix m n ℂ}
    {g : ℕ → E4 → Matrix n l ℂ} {F : E4 → Matrix m n ℂ} {G : E4 → Matrix n l ℂ}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hf : TendstoUniformlyOn f F atTop K) (hg : TendstoUniformlyOn g G atTop K) :
    TendstoUniformlyOn (fun k x => f k x * g k x) (fun x => F x * G x) atTop K := by
  let : ProperSpace (Matrix m n ℂ × Matrix n l ℂ) := FiniteDimensional.proper ℝ _
  have hm : Continuous (fun p : Matrix m n ℂ × Matrix n l ℂ => p.1 * p.2) :=
    ((matrixProduct (m := m) (n := n) (l := l)).continuous.comp continuous_fst).clm_apply continuous_snd
  exact uniform_compact_image hK (hF.prodMk hG) hm (uniform_pair hf hg)

private theorem weight_zero_off_support {I : Type u} [Fintype I] (η : I → E4 → ℝ) (j : I)
    {x : E4} (hx : x ∉ tsupport (η j)) : actualWeight η j x = 0 := by
  have he : η j x = 0 := by
    by_contra h
    exact hx (subset_tsupport _ h)
  simp [actualWeight, he]

theorem the_actual_stage_chart_windows_have_their_same_compact_supported_overlaps :
    ExpectedActualStageChartWindowsHaveTheirSameCompactSupportedOverlaps.{u} := by
  intro I O η C hη hC i j
  have hsub : C i ∩ tsupport (η j) ⊆ O j ∩ O i :=
    fun _ hx => ⟨(hη j).2 hx.2, (hC i).2 hx.1⟩
  exact ⟨inter_eq_left.mpr hsub, (hC i).1.inter_right (isClosed_tsupport _), hsub⟩

theorem the_actual_stage_columns_converge_on_their_same_compact_chart_windows :
    ExpectedActualStageColumnsConvergeOnTheirSameCompactChartWindows.{u} := by
  intro I _ _ O Ω η C hn h hη hPos hC hConv i
  have hWin := the_actual_stage_chart_windows_have_their_same_compact_supported_overlaps I O η C
    hη (fun i => ⟨(hC i).1, fun _ hx => ((hC i).2 hx).2⟩)
  have hWeights := the_actual_finite_cutoffs_normalize_on_their_same_cover I O Ω η hη hPos
  have hWeightNorm (j : I) {x : E4} (hx : x ∈ Ω) : ‖(actualWeight η j x : ℂ)‖ ≤ 1 := by
    have h0 := hWeights.2.1 j x
    have h1 : (actualWeight η j x)^2 ≤ 1 := by
      rw [← hWeights.2.2.2.1 x hx]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (actualWeight η k x)) (Finset.mem_univ j)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (sq_le_sq₀ h0 zero_le_one).mp (by simpa using h1)
  apply uniform_of_matrix_entries
  intro a b
  let j := a.1
  have hRaw : TendstoUniformlyOn (β := Fin 2 → Fin 2 → ℂ) (fun n x => (hn n j i x : Matrix2))
      (fun x => (h j i x : Matrix2)) atTop (C i ∩ tsupport (η j)) := by
    rw [← (hWin i j).1]
    exact hConv i j
  have hMat : TendstoUniformlyOn (fun n x => (hn n j i x : Matrix2))
      (fun x => (h j i x : Matrix2)) atTop (C i ∩ tsupport (η j)) :=
    (finiteMatrixNormEquiv (Fin 2) (Fin 2)).toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn hRaw
  have hEntry := uniform_entry_read hMat a.2 b
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hEntry ε hε] with n hn' x hx
  by_cases hs : x ∈ tsupport (η j)
  · have hd := hn' x ⟨hx, hs⟩
    rw [dist_eq_norm] at hd ⊢
    change ‖(actualWeight η j x : ℂ) * (h j i x : Matrix2) a.2 b -
      (actualWeight η j x : ℂ) * (hn n j i x : Matrix2) a.2 b‖ < ε
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hWeightNorm j ((hC i).2 hx).1) (norm_nonneg _)).trans_lt
      (by simpa using hd)
  · simp [actualColumn, show actualWeight η a.1 x = 0 from weight_zero_off_support η j hs, hε]

private theorem local_projection_native {I : Type u} [Fintype I] [DecidableEq I]
    (η : I → E4 → ℝ) (h : I → I → E4 → SU2) (i : I) (x : E4)
    (hnorm : ∑ k, (actualWeight η k x)^2 = 1) : IsNativeProjection (localProjection η h i x) := by
  let P := localProjection η h i x
  have hP := the_actual_column_projection_fixes_exactly_its_frame_range I η h i x hnorm
  have hQuat := (the_actual_quaternionic_conjugation_is_its_real_isometric_involution I).2.2.2.2 P
  exact ⟨hP.1, hP.2.1, hQuat.mpr hP.2.2.2.2.2.2.2⟩

theorem the_actual_finite_stage_cocycles_have_their_same_native_projections :
    ExpectedActualFiniteStageCocyclesHaveTheirSameNativeProjections.{u} := by
  intro I _ _ O Ω η hn hΩ hCover hO hη hSupport hPos hCoc hCont
  have hRoot (n : ℕ) :=
    the_actual_local_projections_give_one_same_global_projection I O Ω η (hn n)
      hΩ hCover hO hη hSupport hPos (hCoc n)
  let Pn := fun n => (hRoot n).choose
  have hSpec (n : ℕ) := (hRoot n).choose_spec
  have hnorm := (the_actual_finite_cutoffs_normalize_on_their_same_cover I O Ω η hSupport hPos).2.2.2.1
  refine ⟨Pn, fun n => (hSpec n).2.2.1 (hCont n), ?_, fun n => (hSpec n).1, ?_⟩
  · intro n x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover hx)
    have hp : Pn n x = localProjection η (hn n) i x := (hSpec n).1 i x hx hi
    rw [hp]
    exact local_projection_native η (hn n) i x (hnorm x hx)
  · intro Pn' hPn' n
    exact (hSpec n).2.2.2.2 (Pn' n) (hPn' n)

theorem the_actual_stage_projections_converge_on_their_same_finite_cover :
    ExpectedActualStageProjectionsConvergeOnTheirSameFiniteCover.{u} := by
  intro I _ _ K C Pn P Fn F hCover hC hConv hPn hP
  have hLocal (i : I) : TendstoUniformlyOn Pn P atTop (C i) := by
    have hAdj : TendstoUniformlyOn (fun n x => (Fn n i x)ᴴ) (fun x => (F i x)ᴴ)
        atTop (C i) :=
      (matrixAdjoint (m := I × Fin 2) (n := Fin 2)).uniformContinuous.comp_tendstoUniformlyOn (hConv i)
    have hAdjC : ContinuousOn (fun x => (F i x)ᴴ) (C i) :=
      (matrixAdjoint (m := I × Fin 2) (n := Fin 2)).continuous.comp_continuousOn (hC i).2
    exact ((uniform_matrix_mul (hC i).1 (hC i).2 hAdjC (hConv i) hAdj).congr
      (Eventually.of_forall fun n x hx => (hPn n i x hx).symm)).congr_right
      (fun x hx => (hP i x hx).symm)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have he : ∀ᶠ n in atTop, ∀ i x, x ∈ C i → dist (P x) (Pn n x) < ε :=
    eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (hLocal i) ε hε
  filter_upwards [he] with n hn x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover hx)
  exact hn i x hi

private theorem native_projection_norm_le {I : Type u} [Fintype I] [DecidableEq I]
    {P : AmbientMatrix I} (h : IsNativeProjection P) : ‖P‖ ≤ 1 := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [h.1, h.2.1] at hn
  nlinarith [norm_nonneg P]

private theorem polar_test_corner {I : Type u} [Fintype I] [DecidableEq I]
    {P : AmbientMatrix I} (Q : AmbientMatrix I) (hP : P * P = P) :
    actualPolarTest P Q = P * (Q - P) * P := by
  unfold actualPolarTest
  rw [Matrix.mul_sub, Matrix.sub_mul, hP, hP]
  abel

private theorem polar_same_projection {I : Type u} [Fintype I] [DecidableEq I]
    {P : AmbientMatrix I} (hP : IsNativeProjection P) :
    actualPolarComparison P P = P := by
  have ht : actualPolarTest P P = 0 := by rw [polar_test_corner _ hP.2.1]; simp
  have hr : actualInverseRoot (0 : AmbientMatrix I) = 1 := by
    unfold actualInverseRoot
    rw [tsum_eq_single 0]
    · simp [(the_actual_inverse_root_coefficients_give_their_geometric_majorant).1]
    · intro n hn
      simp [zero_pow hn]
  rw [actualPolarComparison, ht, hr, hP.2.1, mul_one]

theorem the_actual_native_stage_polars_share_their_same_limit_tail :
    ExpectedActualNativeStagePolarsShareTheirSameLimitTail.{u} := by
  intro I _ _ K Pn P _ _ _ hP hPn hConv
  let ρ : ℝ := 1 / 2
  have hρ : 0 ≤ ρ := by norm_num [ρ]
  have hρ' : ρ < 1 := by norm_num [ρ]
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hConv ρ (by norm_num [ρ]))
  have hBound (n : ℕ) (x : E4) (hx : x ∈ K) : ‖Pn (n + N) x - P x‖ ≤ ρ ∧
      ‖actualPolarTest (Pn (n + N) x) (P x)‖ ≤ ρ := by
    have hn : ‖Pn (n + N) x - P x‖ ≤ ρ := by
      simpa only [dist_eq_norm, norm_sub_rev] using (hN (n + N) (Nat.le_add_left N n) x hx).le
    exact ⟨hn, (the_actual_polar_test_stays_in_the_same_projection_blocks I _ _
      (hPn (n + N) x hx) (hP x hx)).2.2.2.trans (by rwa [norm_sub_rev])⟩
  have hu := the_actual_varying_original_projections_converge_with_one_fixed_smooth_comparison I K
    (fun n => Pn (n + N)) P P ρ 1 hρ hρ' zero_le_one
    (fun x hx => ⟨native_projection_norm_le (hP x hx), native_projection_norm_le (hP x hx), by
      rw [polar_test_corner _ (hP x hx).2.1]; simpa using hρ⟩)
    (fun n x hx => ⟨native_projection_norm_le (hPn (n + N) x hx), (hBound n x hx).2⟩)
    (uniform_tail hConv N)
  exact ⟨N, ρ, hρ, hρ', hBound, hu.congr_right (fun x hx => polar_same_projection (hP x hx))⟩



private theorem frame_projection_mul {I : Type u} [Fintype I]
    {F : FrameColumn I} (hF : Fᴴ * F = (1 : Matrix2)) : (F * Fᴴ) * F = F := by
  rw [Matrix.mul_assoc, hF, Matrix.mul_one]

private theorem frame_adjoint_projection_mul {I : Type u} [Fintype I]
    {F : FrameColumn I} (hF : Fᴴ * F = (1 : Matrix2)) : Fᴴ * (F * Fᴴ) = Fᴴ := by
  rw [← Matrix.mul_assoc, hF, Matrix.one_mul]

private theorem frame_mul_injective {I : Type u} [Fintype I] {F : FrameColumn I}
    (hF : Fᴴ * F = (1 : Matrix2)) {A B : Matrix2} (h : F * A = F * B) : A = B := by
  have hc := congrArg (fun X : FrameColumn I => Fᴴ * X) h
  simpa only [← Matrix.mul_assoc, hF, Matrix.one_mul] using hc

private theorem su2_inv_read (g : SU2) : (↑g⁻¹ : Matrix2) = (g : Matrix2)ᴴ := rfl

private theorem su2_adjoint_mul (g : SU2) : (g : Matrix2)ᴴ * (g : Matrix2) = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp g.property.1

private theorem hom_test_read {I : Type u} [Fintype I] [DecidableEq I]
    (F F' : FrameColumn I) (P P' : AmbientMatrix I) (hF : Fᴴ * F = (1 : Matrix2))
    (hP : F * Fᴴ = P) (hP' : F' * F'ᴴ = P') :
    Fᴴ * actualPolarTest P P' * F = (F'ᴴ * F)ᴴ * (F'ᴴ * F) - 1 := by
  have hPF : P * F = F := hP ▸ frame_projection_mul hF
  have hFP : Fᴴ * P = Fᴴ := hP ▸ frame_adjoint_projection_mul hF
  have ht : actualPolarTest P P' = P * P' * P - P := by unfold actualPolarTest; abel
  rw [ht, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · calc
      _ = (Fᴴ * P) * P' * (P * F) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hFP, hPF, ← hP', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
  · rw [hFP, hF]

theorem the_actual_stage_hom_reads_its_same_weighted_overlap_average :
    ExpectedActualStageHomReadsItsSameWeightedOverlapAverage.{u} := by
  intro I _ _ O Ω η h' h i x F F' P P' L hη hPos hCoc hx hi
  have hWeights := the_actual_finite_cutoffs_normalize_on_their_same_cover I O Ω η hη hPos
  have hnorm := hWeights.2.2.2.1 x hx
  have hF : Fᴴ * F = (1 : Matrix2) := the_actual_finite_frame_is_its_block_column I η h i x hnorm
  have hF' : F'ᴴ * F' = (1 : Matrix2) := the_actual_finite_frame_is_its_block_column I η h' i x hnorm
  have hAdj (j : I) (hj : x ∈ O j) : (h' j i x : Matrix2)ᴴ = (h' i j x : Matrix2) := by
    have hmul : h' j i x * h' i j x = 1 := (hCoc.2 j i j x hj hi hj).trans (hCoc.1 j x hj)
    exact (su2_inv_read (h' j i x)).symm.trans
      (congrArg (fun g : SU2 => (g : Matrix2)) (eq_inv_of_mul_eq_one_right hmul).symm)
  have hRead : L = F'ᴴ * F := by
    symm
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    change (∑ j : I, ∑ d : Fin 2, star (F' (j, d) a) * F (j, d) b) = L a b
    calc
      _ = ∑ j : I, (actualWeight η j x : ℂ)^2 *
          (((h' i j x : Matrix2) * (h j i x : Matrix2)) a b) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : x ∈ O j
        · rw [← hAdj j hj, Matrix.mul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          simp only [F, F', actualColumn, Matrix.conjTranspose_apply, star_mul, Complex.star_def,
            Complex.conj_ofReal]
          ring
        · simp [F, F', actualColumn, hWeights.2.2.1 j x hj]
      _ = L a b := by
        simp only [L, actualAveragedHom, Matrix.sum_apply, Matrix.smul_apply,
          Complex.real_smul, Complex.ofReal_pow]
  have hPF : P * F = F := frame_projection_mul hF
  have hF'P' : F'ᴴ * P' = F'ᴴ := frame_adjoint_projection_mul hF'
  refine ⟨hRead, ?_, ?_⟩
  · rw [hRead, ← Matrix.mul_assoc F'ᴴ P' P, Matrix.mul_assoc (F'ᴴ * P') P F, hPF, hF'P']
  · rw [hRead]
    exact hom_test_read F F' P P' hF rfl rfl

private theorem frame_norm_le_one {I : Type u} [Fintype I] {F : FrameColumn I}
    (h : Fᴴ * F = (1 : Matrix2)) : ‖F‖ ≤ 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self F
  rw [h, norm_one] at he
  nlinarith [norm_nonneg F]

private theorem frame_compress_norm {I : Type u} [Fintype I] [DecidableEq I]
    (F : FrameColumn I) (A : AmbientMatrix I) (hF : Fᴴ * F = (1 : Matrix2)) :
    ‖Fᴴ * A * F‖ ≤ ‖A‖ := by
  have hnorm := frame_norm_le_one hF
  have hadj : ‖Fᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hnorm
  calc
    _ ≤ ‖Fᴴ * A‖ * ‖F‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Fᴴ‖ * ‖A‖) * ‖F‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 := by gcongr
    _ = _ := by simp

private def frameCompression {I : Type u} [Fintype I] [DecidableEq I] (F : FrameColumn I) :
    AmbientMatrix I →L[ℝ] Matrix2 :=
  ((matrixProduct (m := Fin 2) (n := I × Fin 2) (l := Fin 2)).flip F).comp
    (matrixProduct (m := Fin 2) (n := I × Fin 2) (l := I × Fin 2) Fᴴ)

private theorem frame_read_both_unitary {I : Type u} [Fintype I] {J H : FrameColumn I}
    (hJ : Jᴴ * J = (1 : Matrix2)) (hH : Hᴴ * H = (1 : Matrix2))
    (hSame : J * Jᴴ = H * Hᴴ) :
    (Jᴴ * H)ᴴ * (Jᴴ * H) = 1 ∧ (Jᴴ * H) * (Jᴴ * H)ᴴ = 1 := by
  have hℓ : (J * Jᴴ) * H = H := hSame ▸ frame_projection_mul hH
  have hr : (H * Hᴴ) * J = J := hSame.symm ▸ frame_projection_mul hJ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  constructor
  · calc
      _ = Hᴴ * ((J * Jᴴ) * H) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hℓ, hH]
  · calc
      _ = Jᴴ * ((H * Hᴴ) * J) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hr, hJ]

theorem the_actual_stage_hom_polar_uses_its_same_two_by_two_inverse_root :
    ExpectedActualStageHomPolarUsesItsSameTwoByTwoInverseRoot.{u} := by
  intro I _ _ F F' P P' L Z R₂ hF hF' hP hP' hNP hNP' hclose
  let A := actualPolarTest P P'
  let S := actualInverseRoot A
  let V := actualPolarComparison P P'
  have hTest := the_actual_polar_test_stays_in_the_same_projection_blocks I P P' hNP hNP'
  have hA : ‖A‖ < 1 := hTest.2.2.2.trans_lt hclose
  have hGram : Fᴴ * A * F = Z := hom_test_read F F' P P' hF hP hP'
  have hZ : ‖Z‖ < 1 := hGram ▸ (frame_compress_norm F A hF).trans_lt hA
  have hPA : P * A = A := by
    change P * actualPolarTest P P' = actualPolarTest P P'
    rw [polar_test_corner _ hNP.2.1, ← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hNP.2.1]
  have hAF : A * F = F * Z := by
    rw [← hGram, ← Matrix.mul_assoc F, ← Matrix.mul_assoc F, hP, hPA]
  have hPow (k : ℕ) : A ^ k * F = F * Z ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' A, pow_succ' Z, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAF, Matrix.mul_assoc]
  have hPowRead (k : ℕ) : frameCompression F (A ^ k) = Z ^ k := by
    change Fᴴ * A ^ k * F = _
    rw [Matrix.mul_assoc, hPow, ← Matrix.mul_assoc, hF, Matrix.one_mul]
  have hASum := (the_actual_inverse_root_converges_in_its_ambient_operator_norm I A ‖A‖
    (norm_nonneg _) le_rfl hA).2.1
  have hSum : frameCompression F S = R₂ := by
    change frameCompression F (∑' k : ℕ, inverseRootCoeff k • A ^ k) = _
    rw [(frameCompression F).map_tsum hASum.summable]
    exact tsum_congr (fun k => by rw [map_smul, hPowRead])
  have hF'P' : F'ᴴ * P' = F'ᴴ := hP' ▸ frame_adjoint_projection_mul hF'
  have hRead : F'ᴴ * V * F = L * R₂ := by
    change F'ᴴ * (P' * P * S) * F = _
    calc
      _ = (F'ᴴ * P') * (P * S) * F := by simp only [Matrix.mul_assoc]
      _ = F'ᴴ * ((P * S) * F) := by rw [Matrix.mul_assoc, hF'P']
      _ = F'ᴴ * (F * (frameCompression F S)) := by
        congr 1
        change (P * S) * F = F * (Fᴴ * S * F)
        simp only [← Matrix.mul_assoc, hP]
      _ = L * R₂ := by rw [← Matrix.mul_assoc, hSum]
  have hv := the_actual_polar_comparison_carries_the_same_original_frame_columns I P P' F
    hNP hNP' hclose hF hP
  have hBoth := frame_read_both_unitary hF' hv.1 (hP'.trans hv.2.1.symm)
  have hSame : F'ᴴ * (V * F) = L * R₂ := (Matrix.mul_assoc _ _ _).symm.trans hRead
  exact ⟨hZ, hRead, hSame ▸ hBoth.1, hSame ▸ hBoth.2⟩

theorem the_actual_stage_polars_compose_into_their_same_smooth_image :
    ExpectedActualStagePolarsComposeIntoTheirSameSmoothImage.{u} := by
  intro I _ _ P' P Q V R C hP' hP hQ hnear hnear'
  have v := the_actual_polar_formula_gives_its_own_full_image_comparison I P' P hP' hP hnear
  have r := the_actual_polar_formula_gives_its_own_full_image_comparison I P Q hP hQ hnear'
  have hVpre : Vᴴ * V = P' := v.1
  have hVpost : V * Vᴴ = P := v.2.1
  have hPV : P * V = V := v.2.2.1
  have hVP' : V * P' = V := v.2.2.2.1
  have hRpre : Rᴴ * R = P := r.1
  have hRpost : R * Rᴴ = Q := r.2.1
  have hQR : Q * R = R := r.2.2.1
  have hRP : R * P = R := r.2.2.2.1
  have hRC : Rᴴ * C = V := by change Rᴴ * (R * V) = V; rw [← Matrix.mul_assoc, hRpre, hPV]
  have hCR : Cᴴ * R = Vᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hRC
  refine ⟨?_, ?_, ?_, ?_, hRC, hCR⟩
  · change Cᴴ * (R * V) = P'
    rw [← Matrix.mul_assoc, hCR, hVpre]
  · change (R * V) * (R * V)ᴴ = Q
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc R, ← Matrix.mul_assoc V, hVpost,
      ← Matrix.mul_assoc R, hRP, hRpost]
  · change Q * (R * V) = R * V
    rw [← Matrix.mul_assoc, hQR]
  · change (R * V) * P' = R * V
    rw [Matrix.mul_assoc, hVP']



private theorem polar_frame_transition {I : Type u} [Fintype I] [DecidableEq I]
    (P Q : AmbientMatrix I) (F F' : FrameColumn I)
    (hP : IsNativeProjection P) (hQ : IsNativeProjection Q) (hNear : ‖Q - P‖ < 1)
    (hF : NativeProjectionFrame P F) (hF' : NativeProjectionFrame Q F') :
    let V := actualPolarComparison P Q
    let g := F'ᴴ * V * F
    g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ F' * g = V * F := by
  intro V g
  have hv := the_actual_polar_formula_gives_its_own_full_image_comparison I P Q hP hQ hNear
  have hc := the_actual_polar_comparison_carries_the_same_original_frame_columns I P Q
    F hP hQ hNear hF.1 hF.2.1
  have hVq := ((the_actual_quaternionic_conjugation_is_its_real_isometric_involution I).2.2.2.2 V).mp
    hv.2.2.2.2
  have hVF : QuaternionicColumn (V * F) := by
    intro z
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hF.2.2, hVq]
  have hSame : NativeProjectionFrame Q (V * F) := ⟨hc.1, hc.2.1, hVF⟩
  obtain ⟨k, hk⟩ :=
    (the_actual_projection_frames_read_their_literal_su2_overlap I Q F' (V * F) hF' hSame).exists
  have hkg : (k : Matrix2) = g := hk.1.trans (Matrix.mul_assoc _ _ _).symm
  exact ⟨hkg ▸ k.property, hkg ▸ hk.2⟩

private theorem overlap_preserves_frame_read {I : Type u} [Fintype I]
    {F F' J J' : FrameColumn I} {V : AmbientMatrix I} {g g' a b : Matrix2}
    (hF : Fᴴ * F = (1 : Matrix2)) (hJ : J * a = J') (hFchange : F * b = F')
    (hg : F * g = V * J) (hg' : F' * g' = V * J') :
    g * a = b * g' := by
  apply frame_mul_injective hF
  calc
    F * (g * a) = (V * J) * a := by rw [← Matrix.mul_assoc, hg]
    _ = V * J' := by rw [Matrix.mul_assoc, hJ]
    _ = F * (b * g') := by rw [← hg', ← hFchange, Matrix.mul_assoc]

private theorem deck_frame_read {I : Type u} [Fintype I] [DecidableEq I]
    {J J' H H' : FrameColumn I} {B A A' : AmbientMatrix I} {W : Matrix2}
    (hB : Bᴴ * B = 1) (hW : W * Wᴴ = 1)
    (hJ : J' * W = B * J) (hH : H' * W = B * H)
    (hA : A' = B * A * Bᴴ) :
    (J'ᴴ * A' * H') * W = W * (Jᴴ * A * H) := by
  have he : Bᴴ * J' = J * Wᴴ := by
    calc
      _ = (Bᴴ * J') * (W * Wᴴ) := by rw [hW, Matrix.mul_one]
      _ = (Bᴴ * (J' * W)) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul]
  have hLeft : J'ᴴ * B = W * Jᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose he
  have hRight : Bᴴ * (H' * W) = H := by
    rw [hH, ← Matrix.mul_assoc, hB, Matrix.one_mul]
  rw [hA]
  calc
    _ = (J'ᴴ * B) * A * (Bᴴ * (H' * W)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hLeft, hRight]; simp only [Matrix.mul_assoc]

private theorem deck_reads_hom_and_polar {I : Type u} [Fintype I] [DecidableEq I]
    {F Ft Fn Fnt : FrameColumn I} {B V Vt : AmbientMatrix I} (w : SU2)
    (hB : Bᴴ * B = 1) (hB' : B * Bᴴ = 1)
    (hF : Ft * (w : Matrix2) = B * F) (hFn : Fnt * (w : Matrix2) = B * Fn)
    (hV : Vt = B * V * Bᴴ) :
    (Ftᴴ * Fnt) * (w : Matrix2) = (w : Matrix2) * (Fᴴ * Fn) ∧
    (Ftᴴ * Vt * Fnt) * (w : Matrix2) = (w : Matrix2) * (Fᴴ * V * Fn) := by
  have hw : (w : Matrix2) * (w : Matrix2)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff.mp w.property.1)
  refine ⟨?_, deck_frame_read hB hw hF hFn hV⟩
  have hOne : (1 : AmbientMatrix I) = B * 1 * Bᴴ := by rw [Matrix.mul_one, hB']
  simpa only [Matrix.mul_one] using deck_frame_read hB hw hF hFn hOne

private theorem deck_multiply {I : Type u} [Fintype I] [DecidableEq I]
    {B : AmbientMatrix I} (hB : Bᴴ * B = 1) (R V : AmbientMatrix I) :
    (B * R * Bᴴ) * (B * V * Bᴴ) = B * (R * V) * Bᴴ := by
  calc
    _ = B * R * (Bᴴ * B) * V * Bᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hB, Matrix.mul_one, Matrix.mul_assoc B R V]

private theorem uniform_stage_frame_read {I : Type u} [Fintype I] [DecidableEq I]
    {K : Set E4} {F : E4 → FrameColumn I} {Fn : ℕ → E4 → FrameColumn I}
    {P : E4 → AmbientMatrix I} {V : ℕ → E4 → AmbientMatrix I}
    (hK : IsCompact K) (hFc : ContinuousOn F K) (hPc : ContinuousOn P K)
    (hf : TendstoUniformlyOn Fn F atTop K) (hv : TendstoUniformlyOn V P atTop K)
    (hGram : ∀ x ∈ K, (F x)ᴴ * F x = (1 : Matrix2))
    (hProj : ∀ x ∈ K, F x * (F x)ᴴ = P x) :
    TendstoUniformlyOn (fun n x => (F x)ᴴ * V n x * Fn n x) (fun _ => (1 : Matrix2)) atTop K := by
  have hAc : ContinuousOn (fun x => (F x)ᴴ) K :=
    (matrixAdjoint (m := I × Fin 2) (n := Fin 2)).continuous.comp_continuousOn hFc
  have hL := uniform_matrix_mul hK hAc hPc (uniform_const_sequence K (fun x => (F x)ᴴ)) hv
  have hLC := continuousOn_matrix_mul hAc hPc
  refine (uniform_matrix_mul hK hLC hFc hL hf).congr_right ?_
  intro x hx
  change (F x)ᴴ * P x * F x = 1
  rw [← hProj x hx, frame_adjoint_projection_mul (hGram x hx), hGram x hx]

theorem the_original_stage_cocycles_reach_their_actual_common_polar_bundle :
    ExpectedOriginalStageCocyclesReachTheirActualCommonPolarBundle.{u,v} := by
  intro I _ _ Γ O Ω K C η hn h D p w P Q B R F Fn hΩ hCover hO hη hSupport hPos
    hK hKΩ hC hCK hcocn hcoc hconn hcon hLimits hD hDO hWeight hDeckn hDeck hPc hQc
    hP hNative hQDeck
  have hCW (i : I) : C i ⊆ Ω ∩ O i := fun _ hx => ⟨hKΩ ((hC i).2 hx).1, ((hC i).2 hx).2⟩
  have hNorm := (the_actual_finite_cutoffs_normalize_on_their_same_cover
    I O Ω η hSupport hPos).2.2.2.1
  have hFc (i : I) : ContinuousOn (F i) (C i) :=
    ((the_actual_cutoff_blocks_keep_the_same_overlap_regularity
      I O Ω η h hO hη hSupport hPos).1 hcon i).mono (hCW i)
  obtain ⟨Pn, hPnc, hPnative, hPn, _⟩ :=
    the_actual_finite_stage_cocycles_have_their_same_native_projections I O Ω η hn
      hΩ hCover hO hη hSupport hPos hcocn hconn
  have hFn := the_actual_stage_columns_converge_on_their_same_compact_chart_windows I O Ω η C hn h
    hSupport hPos (fun i => ⟨(hC i).1, hCW i⟩) hLimits
  have hPU := the_actual_stage_projections_converge_on_their_same_finite_cover I K C Pn P Fn F
    hCK (fun i => ⟨(hC i).1, hFc i⟩) hFn
    (fun n i x hx => hPn n i x (hCW i hx).1 (hCW i hx).2)
    (fun i x hx => hP i x (hCW i hx).1 (hCW i hx).2)
  have hPK : ∀ x ∈ K, IsNativeProjection (P x) := fun x hx => (hNative x hx).1
  have hQK : ∀ x ∈ K, IsNativeProjection (Q x) := fun x hx => (hNative x hx).2.1
  have hQP : ∀ x ∈ K, ‖Q x - P x‖ < 1 := fun x hx => (hNative x hx).2.2
  obtain ⟨N, ρ, hρ, hρ₁, hBuff, hVU⟩ :=
    the_actual_native_stage_polars_share_their_same_limit_tail I K Pn P hK (hPc.mono hKΩ)
      (fun n => (hPnc n).mono hKΩ) hPK (fun n x hx => hPnative n x (hKΩ hx)) hPU
  let V := fun n x => actualPolarComparison (Pn (n + N) x) (P x)
  let T := fun n x => R x * V n x
  let gNative := fun n i x => (F i x)ᴴ * V n x * Fn (n + N) i x
  have hVnear (n : ℕ) (x : E4) (hx : x ∈ K) : ‖P x - Pn (n + N) x‖ < 1 := by
    rw [norm_sub_rev]
    exact (hBuff n x hx).1.trans_lt hρ₁
  have hRbuff (x : E4) (hx : x ∈ K) : ‖actualPolarTest (P x) (Q x)‖ < 1 :=
    (the_actual_polar_test_stays_in_the_same_projection_blocks I _ _
      (hPK x hx) (hQK x hx)).2.2.2.trans_lt (hQP x hx)
  have hRc : ContinuousOn R K :=
    (the_actual_polar_comparison_retains_the_same_local_regularity I K P Q 0 hRbuff).1
      (hPc.mono hKΩ) hQc
  have hRRight (x : E4) (hx : x ∈ K) : R x * P x = R x :=
    (the_actual_polar_formula_gives_its_own_full_image_comparison I _ _
      (hPK x hx) (hQK x hx) (hQP x hx)).2.2.2.1
  have hTU : TendstoUniformlyOn T R atTop K :=
    (uniform_matrix_mul hK hRc (hPc.mono hKΩ) (uniform_const_sequence K R) hVU).congr_right hRRight
  have hPDeck (d : Γ) (x : E4) (hx : x ∈ K) : P (D d x) = B d x * P x * (B d x)ᴴ :=
    the_same_actual_global_projection_keeps_its_ambient_deck_action I (p d) O Ω η h (w d)
      (D d) P hCover (hD d).1 hSupport (hDO d) (hWeight d) (hDeck d) hP x (hKΩ hx)
  have hPnDeck (d : Γ) (n : ℕ) (x : E4) (hx : x ∈ K) :
      Pn n (D d x) = B d x * Pn n x * (B d x)ᴴ :=
    the_same_actual_global_projection_keeps_its_ambient_deck_action I (p d) O Ω η (hn n) (w d)
      (D d) (Pn n) hCover (hD d).1 hSupport (hDO d) (hWeight d) (hDeckn d n) (hPn n) x (hKΩ hx)
  have hVDeck (d : Γ) (n : ℕ) (x : E4) (hx : x ∈ K) :
      V n (D d x) = B d x * V n x * (B d x)ᴴ := by
    have hd := the_actual_deck_blocks_are_unitary_on_their_original_indices I (p d) (w d) x
    change actualPolarComparison (Pn (n + N) (D d x)) (P (D d x)) = _
    rw [hPnDeck d (n + N) x hx, hPDeck d x hx]
    exact (the_actual_polar_comparison_retains_its_original_deck_block I (p d) (w d) x _ _
      hd.1 hd.2.1 ((hBuff n x hx).2.trans_lt hρ₁)).2.2
  have hRDeck (d : Γ) (x : E4) (hx : x ∈ K) : R (D d x) = B d x * R x * (B d x)ᴴ := by
    have hd := the_actual_deck_blocks_are_unitary_on_their_original_indices I (p d) (w d) x
    change actualPolarComparison (P (D d x)) (Q (D d x)) = _
    rw [hPDeck d x hx, hQDeck d x hx]
    exact (the_actual_polar_comparison_retains_its_original_deck_block I (p d) (w d) x _ _
      hd.1 hd.2.1 (hRbuff x hx)).2.2
  have hFGram (i : I) (x : E4) (hx : x ∈ Ω) : (F i x)ᴴ * F i x = (1 : Matrix2) :=
    the_actual_finite_frame_is_its_block_column I η h i x (hNorm x hx)
  have hFFrame (i : I) (x : E4) (hx : x ∈ Ω) (hi : x ∈ O i) :
      NativeProjectionFrame (P x) (F i x) :=
    ⟨hFGram i x hx, (hP i x hx hi).symm, the_actual_weighted_cutoff_columns_keep_the_quaternionic_action I η h i x⟩
  have hFnFrame (n : ℕ) (i : I) (x : E4) (hx : x ∈ Ω) (hi : x ∈ O i) :
      NativeProjectionFrame (Pn n x) (Fn n i x) :=
    ⟨the_actual_finite_frame_is_its_block_column I η (hn n) i x (hNorm x hx), (hPn n i x hx hi).symm,
      the_actual_weighted_cutoff_columns_keep_the_quaternionic_action I η (hn n) i x⟩
  have hNativeG (n : ℕ) (i : I) (x : E4) (hx : x ∈ K) (hi : x ∈ O i) :
      gNative n i x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      F i x * gNative n i x = V n x * Fn (n + N) i x :=
    polar_frame_transition _ _ _ _ (hPnative (n + N) x (hKΩ hx)) (hPK x hx)
      (hVnear n x hx) (hFnFrame (n + N) i x (hKΩ hx) hi) (hFFrame i x (hKΩ hx) hi)
  refine ⟨Pn, N, ρ, hPnc, hPn, hPU, hρ, hρ₁, hBuff, hVU, hTU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x hx
    have hp := hPnative (n + N) x (hKΩ hx)
    have hV := the_actual_polar_formula_gives_its_own_full_image_comparison I _ _
      hp (hPK x hx) (hVnear n x hx)
    have hT := the_actual_stage_polars_compose_into_their_same_smooth_image I _ _ _
      hp (hPK x hx) (hQK x hx) (hVnear n x hx) (hQP x hx)
    exact ⟨hV.1, hV.2.1, hT.1, hT.2.1, hT.2.2.2.2.1⟩
  · intro d n x hx
    refine ⟨hVDeck d n x hx, ?_⟩
    change R (D d x) * V n (D d x) = _
    rw [hRDeck d x hx, hVDeck d n x hx]
    exact deck_multiply
      (the_actual_deck_blocks_are_unitary_on_their_original_indices I (p d) (w d) x).1 _ _
  · intro n i x hx hi L
    have hFt := hFFrame i x (hKΩ hx) hi
    have hFnt := hFnFrame (n + N) i x (hKΩ hx) hi
    have hHom : L = (F i x)ᴴ * Fn (n + N) i x :=
      (the_actual_stage_hom_reads_its_same_weighted_overlap_average I O Ω η h (hn (n + N)) i x
        hSupport hPos hcoc (hKΩ hx) hi).1
    have hCompressed := the_actual_stage_hom_polar_uses_its_same_two_by_two_inverse_root
      I (Fn (n + N) i x) (F i x) _ _ hFnt.1 hFt.1 hFnt.2.1 hFt.2.1
      (hPnative (n + N) x (hKΩ hx)) (hPK x hx) (hVnear n x hx)
    have hRead : gNative n i x = L * (∑' m : ℕ, inverseRootCoeff m • (Lᴴ * L - 1) ^ m) := by
      rw [hHom]
      exact hCompressed.2.1
    refine ⟨(hNativeG n i x hx hi).1, hRead, ?_, ?_, (hNativeG n i x hx hi).2⟩
    · change (gNative n i x)ᴴ * gNative n i x = 1
      rw [hRead, hHom]
      exact hCompressed.2.2.1
    · change gNative n i x * (gNative n i x)ᴴ = 1
      rw [hRead, hHom]
      exact hCompressed.2.2.2
  · intro n i j x hx hi hj
    exact overlap_preserves_frame_read (hFGram i x (hKΩ hx))
      (the_same_actual_overlapping_frames_give_their_column I O η (hn (n + N)) hSupport (hcocn (n + N))
        i j x hi hj)
      (the_same_actual_overlapping_frames_give_their_column I O η h hSupport hcoc i j x hi hj)
      (hNativeG n i x hx hi).2 (hNativeG n j x hx hj).2
  · intro d n i x hx hi
    have hB := the_actual_deck_blocks_are_unitary_on_their_original_indices I (p d) (w d) x
    have hDF := the_actual_deck_pullback_intertwines_the_same_columns I (p d) O η h
      (w d) (D d) hSupport (hWeight d) (hDeck d) i x hi
    have hDFn := the_actual_deck_pullback_intertwines_the_same_columns I (p d) O η (hn (n + N))
      (w d) (D d) hSupport (hWeight d) (hDeckn d (n + N)) i x hi
    have hBoth := deck_reads_hom_and_polar (w d i x) hB.1 hB.2.1 hDF hDFn (hVDeck d n x hx)
    have hHom := (the_actual_stage_hom_reads_its_same_weighted_overlap_average
      I O Ω η h (hn (n + N)) i x hSupport hPos hcoc (hKΩ hx) hi).1
    have hHomMoved := (the_actual_stage_hom_reads_its_same_weighted_overlap_average
      I O Ω η h (hn (n + N)) (p d i) (D d x) hSupport hPos hcoc
      (hKΩ ((hD d).2 hx)) (hDO d i hi)).1
    have hRows :
        actualAveragedHom η h (hn (n + N)) (p d i) (D d x) * (w d i x : Matrix2) =
          (w d i x : Matrix2) * actualAveragedHom η h (hn (n + N)) i x ∧
        gNative n (p d i) (D d x) * (w d i x : Matrix2) =
          (w d i x : Matrix2) * gNative n i x :=
      ⟨by simpa only [hHomMoved, hHom] using hBoth.1, hBoth.2⟩
    exact hRows.2
  · intro i
    exact uniform_stage_frame_read (hC i).1 (hFc i) (hPc.mono ((hCW i).trans inter_subset_left))
      (uniform_tail (hFn i) N) (hVU.mono (fun _ hx => ((hC i).2 hx).1))
      (fun x hx => hFGram i x (hCW i hx).1) (fun x hx => (hP i x (hCW i hx).1 (hCW i hx).2).symm)

end KnotHolonomy.ProofExecution20261113.OriginalStageCocyclesReachTheirActualCommonPolarBundle

