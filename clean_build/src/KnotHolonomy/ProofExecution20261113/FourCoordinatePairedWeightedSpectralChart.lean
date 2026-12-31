import KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedWeakDiracCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralChart

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B591:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_94f65e0f4407_B591_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B591" then
    IO.FS.withFile "B591_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private abbrev direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (basis i)

private abbrev testAdjoint
    (A : Fin 4 → E4 → Operator) (B : E4 → Operator) (φ : Field) (x : E4) : Coordinates :=
  -(∑ i : Fin 4, direction i (fun y : E4 => (A i y).adjoint (φ y)) x) +
    (B x).adjoint (φ x)

private abbrev WeakEquation
    (A : Fin 4 → E4 → Operator) (B : E4 → Operator) (u f : Field) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Integrable (fun x : E4 => inner ℂ (φ x) (f x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (testAdjoint A B φ x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (φ x) (f x) ∂volume4) =
      ∫ x : E4, inner ℂ (testAdjoint A B φ x) (u x) ∂volume4



private abbrev action (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (ψ : Field) (x : E4) : Coordinates :=
  (∑ i : Fin 4, A i x (direction i ψ x)) + B x (ψ x)

private theorem value_zero_off {φ : Field} {x : E4} (hx : x ∉ tsupport φ) : φ x = 0 :=
  Function.notMem_support.mp fun hp => hx (subset_closure hp)

private theorem adjoint_zero_off (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (φ : Field) {x : E4} (hx : x ∉ tsupport φ) : testAdjoint A B φ x = 0 := by
  have hDerivative (i : Fin 4) :
      direction i (fun y : E4 => (A i y).adjoint (φ y)) x = 0 := by
    let ψ : Field := fun y => (A i y).adjoint (φ y)
    have hs : tsupport ψ ⊆ tsupport φ := by
      apply closure_mono
      intro y hy
      by_contra hφ
      have hz : φ y = 0 := Function.notMem_support.mp hφ
      apply hy
      change (A i y).adjoint (φ y) = 0
      rw [hz, map_zero]
    have hOff : x ∉ tsupport ψ := fun h => hx (hs h)
    change direction i ψ x = 0
    simp only [direction, fderiv_of_notMem_tsupport ℝ hOff, zero_apply]
  have hsum : (∑ i : Fin 4, direction i (fun y : E4 => (A i y).adjoint (φ y)) x) = 0 :=
    Finset.sum_eq_zero fun i _ => hDerivative i
  simp only [testAdjoint, hsum, neg_zero, value_zero_off hx, map_zero, zero_add]


private abbrev Test (U : Set E4) (phi : Field) : Prop :=
  ContDiff ℝ ∞ phi ∧ HasCompactSupport phi ∧ tsupport phi ⊆ U

private abbrev cutoffSource (A : Fin 4 → E4 → Operator) (chi : E4 → ℝ)
    (u f : Field) : Field :=
  fun x => chi x • f x + ∑ i : Fin 4, direction i chi x • A i x (u x)

private abbrev LocalEquation (U : Set E4) (A : Fin 4 → E4 → Operator)
    (B : E4 → Operator) (u f : Field) : Prop :=
  ∀ phi : Field, Test U phi →
    Integrable (fun x : E4 => inner ℂ (phi x) (f x)) volume4 ∧
    Integrable (fun x : E4 => inner ℂ (testAdjoint A B phi x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (phi x) (f x) ∂volume4) =
      ∫ x : E4, inner ℂ (testAdjoint A B phi x) (u x) ∂volume4

private theorem local_equation_of_plateau {U : Set E4} {A A' : Fin 4 → E4 → Operator}
    {B' : E4 → Operator} {u f : Field} {chi : E4 → ℝ}
    (hPlateau : ∀ x ∈ U, chi x = 1 ∧ ∀ i : Fin 4, direction i chi x = 0)
    (hEq : WeakEquation A' B' (fun x => chi x • u x) (cutoffSource A chi u f)) :
    LocalEquation U A' B' u f := by
  intro phi hPhi
  obtain ⟨hLeft, hRight, hIntegral⟩ := hEq phi hPhi.1 hPhi.2.1
  have hSource :
      (fun x : E4 => inner ℂ (phi x) (cutoffSource A chi u f x)) =
        fun x => inner ℂ (phi x) (f x) := by
    funext x
    by_cases hx : x ∈ tsupport phi
    · have hFlat := hPlateau x (hPhi.2.2 hx)
      have hSum : (∑ i : Fin 4, direction i chi x • A i x (u x)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [hFlat.2 i]
        exact zero_smul ℝ (A i x (u x))
      simp only [cutoffSource, hFlat.1, one_smul, hSum, add_zero]
    · simp only [value_zero_off hx, inner_zero_left]
  have hSection :
      (fun x : E4 => inner ℂ (testAdjoint A' B' phi x) (chi x • u x)) =
        fun x => inner ℂ (testAdjoint A' B' phi x) (u x) := by
    funext x
    by_cases hx : x ∈ tsupport phi
    · simp only [(hPlateau x (hPhi.2.2 hx)).1, one_smul]
    · simp only [adjoint_zero_off A' B' phi hx, inner_zero_left]
  rw [hSource] at hLeft
  rw [hSection] at hRight
  rw [hSource, hSection] at hIntegral
  exact ⟨hLeft, hRight, hIntegral⟩

run_cmd recordBoundary "BOTH_NONZERO_PLATEAU_TESTS_READY"

private abbrev WeightedGreen (O : Set E4) (A Q : Fin 4 → E4 → Operator)
    (B N : E4 → Operator) (w : E4 → ℝ) : Prop :=
  ∀ psi eta : Field, Test O psi → Test O eta →
    (∫ x : E4, w x • inner ℂ (eta x) (action A B psi x) ∂volume4) =
      ∫ x : E4, w x • inner ℂ (action Q N eta x) (psi x) ∂volume4

private theorem weightedGreen_flip {O : Set E4} {A Q : Fin 4 → E4 → Operator}
    {B N : E4 → Operator} {w : E4 → ℝ}
    (hGreen : WeightedGreen O A Q B N w) : WeightedGreen O Q A N B w := by
  intro psi eta hPsi hEta
  have h := congrArg (starRingEnd ℂ) (hGreen eta psi hEta hPsi)
  simp only [← integral_conj, RCLike.conj_smul, inner_conj_symm] at h
  exact h.symm

private abbrev WeightedEquation (O : Set E4) (Q : Fin 4 → E4 → Operator)
    (N : E4 → Operator) (w : E4 → ℝ) (u f : Field) : Prop :=
  ∀ eta : Field, Test O eta →
    Integrable (fun x : E4 => w x • inner ℂ (eta x) (f x)) volume4 ∧
    Integrable (fun x : E4 => w x • inner ℂ (action Q N eta x) (u x)) volume4 ∧
    (∫ x : E4, w x • inner ℂ (eta x) (f x) ∂volume4) =
      ∫ x : E4, w x • inner ℂ (action Q N eta x) (u x) ∂volume4

private structure Extension (O K V : Set E4) (A Q A' : Fin 4 → E4 → Operator)
    (B N B' : E4 → Operator) (w : E4 → ℝ) : Prop where
  openSet : IsOpen V
  contains : K ⊆ V
  inside : V ⊆ O
  principal : ∀ i, ContDiff ℝ ∞ (A' i) ∧ HasCompactSupport (A' i) ∧ EqOn (A' i) (A i) V
  lower : ContDiff ℝ ∞ B' ∧ HasCompactSupport B' ∧ EqOn B' B V
  cutoffEquation :
    ∀ u f : Field,
      (∀ S : Set E4, IsCompact S → S ⊆ O →
        MemLp u 2 (volume4.restrict S) ∧ MemLp f 2 (volume4.restrict S)) →
      WeightedEquation O Q N w u f →
      ∀ chi : E4 → ℝ, ContDiff ℝ ∞ chi → HasCompactSupport chi → tsupport chi ⊆ V →
        WeakEquation A' B' (fun x => chi x • u x) (cutoffSource A chi u f)

private theorem get_extension {O K : Set E4} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (A Q : Fin 4 → E4 → Operator) (B N : E4 → Operator)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hQ : ∀ i, ContDiffOn ℝ ∞ (Q i) O)
    (hB : ContDiffOn ℝ ∞ B O) (hN : ContDiffOn ℝ ∞ N O)
    (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w) (hwPos : ∀ x, 0 < w x)
    (hGreen : WeightedGreen O A Q B N w) :
    ∃ (V : Set E4) (A' : Fin 4 → E4 → Operator) (B' : E4 → Operator),
      Extension O K V A Q A' B N B' w := by
  obtain ⟨V, A', B', hV, hKV, hVO, hA', hB', hBC, _, hBEq, _, hCutoff⟩ :=
    FourCoordinateWeightedWeakDiracCutoff.original_weighted_weak_dirac_compact_cutoff
      O K hO hK hKO A Q B N (fun i => ⟨hA i, hQ i⟩) hB hN w hw hwPos
      (fun psi eta hp hpc hpO he hec heO => hGreen psi eta ⟨hp, hpc, hpO⟩ ⟨he, hec, heO⟩)
  refine ⟨V, A', B', ⟨hV, hKV, hVO, ?_, ⟨hB', hBC, hBEq⟩, ?_⟩⟩
  · intro i
    exact ⟨(hA' i).1, (hA' i).2.1, (hA' i).2.2.2.1⟩
  · intro u f hLp hEq chi hChi hChiC hChiV
    exact (hCutoff u f hLp (fun eta he hec heO => hEq eta ⟨he, hec, heO⟩)
      chi hChi hChiC hChiV).2.2.2.2

run_cmd recordBoundary "ACTUAL_B352_EXTENSION_AND_SYMMETRY_READY"

private theorem controlled_ball {V : Set E4} {c : E4} {ellipticity : ℝ}
    {A' : Fin 4 → E4 → Operator} {B' : E4 → Operator}
    (hV : IsOpen V) (hcV : c ∈ V) (hEll : 0 < ellipticity)
    (hA' : ∀ i, Continuous (A' i)) (hB' : Continuous B') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball c δ,
      x ∈ V ∧ (∑ i : Fin 4, ‖A' i x - A' i c‖ ^ 2) < ellipticity / 4 ∧
        ‖B' x‖ < ‖B' c‖ + 1 := by
  let q : E4 → ℝ := fun x => ∑ i : Fin 4, ‖A' i x - A' i c‖ ^ 2
  let m : ℝ := ‖B' c‖ + 1
  let W : Set E4 := V ∩ ({x | q x < ellipticity / 4} ∩ {x | ‖B' x‖ < m})
  have hq : Continuous q :=
    continuous_finsetSum _ fun i _ => ((hA' i).sub continuous_const).norm.pow 2
  have hW : IsOpen W := hV.inter ((isOpen_lt hq continuous_const).inter
    (isOpen_lt hB'.norm continuous_const))
  have hz : q c = 0 := by simp [q]
  have hcW : c ∈ W := ⟨hcV, by change q c < ellipticity / 4; rw [hz]; linarith, by
    change ‖B' c‖ < m
    dsimp only [m]
    linarith⟩
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hW c hcW
  exact ⟨δ, hδ, fun x hx => hBall hx⟩

private theorem fixed_plateau {V : Set E4} {c : E4} {δ : ℝ} (hδ : 0 < δ)
    (hV : Metric.ball c δ ⊆ V) :
    ∃ χ : E4 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      ∀ x ∈ Metric.ball c (δ / 4), χ x = 1 ∧ ∀ i : Fin 4, direction i χ x = 0 := by
  let b : ContDiffBump c := ⟨δ / 2, 3 * δ / 4, by linarith, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    apply hV
    apply Metric.mem_ball.mpr
    have hxd := Metric.mem_closedBall.mp hx
    change dist x c ≤ 3 * δ / 4 at hxd
    linarith
  · intro x hx
    have hxIn : x ∈ Metric.ball c b.rIn := by
      apply Metric.mem_ball.mpr
      have hxd := Metric.mem_ball.mp hx
      change dist x c < δ / 2
      linarith
    refine ⟨b.one_of_mem_closedBall (Metric.ball_subset_closedBall hxIn), ?_⟩
    intro i
    have hNear : (b : E4 → ℝ) =ᶠ[𝓝 x] (1 : E4 → ℝ) := b.eventuallyEq_one_of_mem_ball hxIn
    have hZero : fderiv ℝ (b : E4 → ℝ) x = 0 := by
      rw [hNear.fderiv_eq, fderiv_one]
      rfl
    simp only [direction, hZero, zero_apply]


run_cmd recordBoundary "COMMON_BALL_PLATEAU_READY"

private abbrev density (w : E4 → ℝ) : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)

private theorem positive_density_measure_bound {U O : Set E4} (hU : MeasurableSet U) (hUO : U ⊆ O)
    {w : E4 → ℝ} (hw : Continuous w) {beta : ℝ} (hBeta : 0 < beta)
    (hWeight : ∀ x ∈ U, beta ≤ w x) :
    volume4.restrict U ≤ ENNReal.ofReal beta⁻¹ • (volume4.withDensity (density w)).restrict O := by
  let q := ENNReal.ofReal beta⁻¹
  have hDensity : Measurable (density w) := hw.measurable.ennreal_ofReal
  have hUnit : q * ENNReal.ofReal beta = 1 := by
    dsimp only [q]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hBeta.le), inv_mul_cancel₀ hBeta.ne', ENNReal.ofReal_one]
  calc
    volume4.restrict U = (volume4.restrict U).withDensity (fun _ => 1) := by
      rw [withDensity_const, one_smul]
    _ ≤ (volume4.restrict U).withDensity (q • density w) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem hU] with x hx
      change 1 ≤ q * ENNReal.ofReal (w x)
      rw [← hUnit]
      have hScalar := ENNReal.ofReal_le_ofReal (hWeight x hx)
      gcongr
    _ = q • (volume4.withDensity (density w)).restrict U := by
      rw [withDensity_smul q hDensity, ← restrict_withDensity hU]
    _ ≤ q • (volume4.withDensity (density w)).restrict O := by
      apply Measure.le_iff.mpr
      intro T hT
      have hRestrict := Measure.le_iff.mp
        (Measure.restrict_mono_set (volume4.withDensity (density w)) hUO) T hT
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr

private abbrev normFactor (beta : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal beta⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal

private theorem same_restricted_norm_bound {U O : Set E4} {w : E4 → ℝ} {beta L : ℝ}
    (hMeasure : volume4.restrict U ≤ ENNReal.ofReal beta⁻¹ •
      (volume4.withDensity (density w)).restrict O)
    (hL : 0 ≤ L) {u : Field} (hU : MemLp u 2 (volume4.restrict U))
    (hO : MemLp u 2 ((volume4.withDensity (density w)).restrict O))
    (hBound : ‖hO.toLp u‖ ≤ L) :
    ‖hU.toLp u‖ ≤ max 1 (normFactor beta).toReal * L := by
  have hFactor : normFactor beta ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  have hLp : eLpNorm u 2 (volume4.restrict U) ≤
      normFactor beta * eLpNorm u 2 ((volume4.withDensity (density w)).restrict O) := by
    refine (eLpNorm_mono_measure u hMeasure).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
    rfl
  rw [Lp.norm_toLp]
  calc
    _ ≤ (normFactor beta * eLpNorm u 2 ((volume4.withDensity (density w)).restrict O)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hFactor hO.eLpNorm_ne_top) hLp
    _ = (normFactor beta).toReal * ‖hO.toLp u‖ := by rw [ENNReal.toReal_mul, Lp.norm_toLp]
    _ ≤ (normFactor beta).toReal * L := mul_le_mul_of_nonneg_left hBound ENNReal.toReal_nonneg
    _ ≤ max 1 (normFactor beta).toReal * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL

run_cmd recordBoundary "ORIGINAL_WEIGHTED_NORM_TRANSFER_READY"

theorem original_paired_weighted_spectral_tests_give_same_local_unweighted_equations_and_norm :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let M := C →L[ℂ] C;
    let μ : Measure E4 := volume;
    let Act := fun (A : Fin 4 → E4 → M) (B : E4 → M) (ψ : E4 → C) (x : E4) =>
      (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
    let Adj := fun (A : Fin 4 → E4 → M) (B : E4 → M) (φ : E4 → C) (x : E4) =>
      -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
        (B x).adjoint (φ x);
    let Field := E4 → C;
    let Test := fun (U : Set E4) (phi : Field) =>
      ContDiff ℝ ∞ phi ∧ HasCompactSupport phi ∧ tsupport phi ⊆ U;
    let LocalEqn := fun (U : Set E4) (A : Fin 4 → E4 → M) (B : E4 → M) (u f : Field) =>
      ∀ phi : Field, Test U phi →
        Integrable (fun x : E4 => inner ℂ (phi x) (f x)) μ ∧
        Integrable (fun x : E4 => inner ℂ (Adj A B phi x) (u x)) μ ∧
        (∫ x : E4, inner ℂ (phi x) (f x) ∂μ) =
          ∫ x : E4, inner ℂ (Adj A B phi x) (u x) ∂μ;
    ∀ (O : Set E4) (c : E4), IsOpen O → c ∈ O →
      ∀ (A : Bool → Fin 4 → E4 → M) (B : Bool → E4 → M),
        (∀ (s : Bool) (i : Fin 4), ContDiffOn ℝ ∞ (A s i) O) →
        (∀ s : Bool, ContDiffOn ℝ ∞ (B s) O) →
        ∀ ell : ℝ, 0 < ell →
          (∀ (s : Bool) (xi : E4) (z : C),
            ell * (∑ i : Fin 4, (xi i) ^ 2) * ‖z‖ ^ 2 ≤
              ‖∑ i : Fin 4, xi i • A s i c z‖ ^ 2) →
          ∀ w : E4 → ℝ, ContDiff ℝ ∞ w → (∀ x : E4, 0 < w x) →
            (∀ psi eta : Field, Test O psi → Test O eta →
              Integrable (fun x : E4 => w x • inner ℂ (eta x) (Act (A false) (B false) psi x)) μ ∧
              Integrable (fun x : E4 => w x • inner ℂ (Act (A true) (B true) eta x) (psi x)) μ ∧
              (∫ x : E4, w x • inner ℂ (eta x) (Act (A false) (B false) psi x) ∂μ) =
                ∫ x : E4, w x • inner ℂ (Act (A true) (B true) eta x) (psi x) ∂μ) →
            let μw := μ.withDensity (fun x : E4 => ENNReal.ofReal (w x));
            ∃ (R M₀ C₀ : ℝ) (A' : Bool → Fin 4 → E4 → M) (B' : Bool → E4 → M),
              let U := Metric.ball c R;
              0 < R ∧ 0 ≤ M₀ ∧ 1 ≤ C₀ ∧ Metric.closedBall c R ⊆ O ∧
              (∀ (s : Bool) (i : Fin 4), ContDiff ℝ ∞ (A' s i) ∧ HasCompactSupport (A' s i) ∧
                EqOn (A' s i) (A s i) U) ∧
              (∀ s : Bool, ContDiff ℝ ∞ (B' s) ∧ HasCompactSupport (B' s) ∧ EqOn (B' s) (B s) U) ∧
              (∀ (s : Bool) (x : E4), x ∈ U → (∑ i : Fin 4, ‖A' s i x - A s i c‖ ^ 2) ≤ ell / 4) ∧
              (∀ (s : Bool) (x : E4), x ∈ U → ‖B' s x‖ ≤ M₀) ∧
              ∀ (lam L : ℝ) (u : Bool → Field), 0 ≤ L →
                (∀ (s : Bool) (K : Set E4), IsCompact K → K ⊆ O → MemLp (u s) 2 (μ.restrict K)) →
                (∀ s : Bool, ∃ h : MemLp (u s) 2 (μw.restrict O), ‖h.toLp (u s)‖ ≤ L) →
                (∀ (s : Bool) (eta : Field), Test O eta →
                  Integrable (fun x : E4 => w x • inner ℂ (eta x) ((lam : ℂ) • u (Bool.not s) x)) μ ∧
                  Integrable (fun x : E4 => w x • inner ℂ (Act (A (Bool.not s)) (B (Bool.not s)) eta x) (u s x)) μ ∧
                  (∫ x : E4, w x • inner ℂ (eta x) ((lam : ℂ) • u (Bool.not s) x) ∂μ) =
                    ∫ x : E4, w x • inner ℂ (Act (A (Bool.not s)) (B (Bool.not s)) eta x) (u s x) ∂μ) →
                (∀ s : Bool, ∃ h : MemLp (u s) 2 (μ.restrict U), ‖h.toLp (u s)‖ ≤ C₀ * L) ∧
                (∀ s : Bool, LocalEqn U (A' s) (B' s) (u s)
                  (fun x : E4 => (lam : ℂ) • u (Bool.not s) x)) := by
  classical
  dsimp only
  intro O c hO hcO A B hA hB ell hEll _hSymbol w hw hwPos hGreen
  obtain ⟨radius, hRadius, hBallO⟩ := Metric.isOpen_iff.mp hO c hcO
  let K := Metric.closedBall c (radius / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcK : c ∈ K := Metric.mem_closedBall_self (by linarith)
  have hKO : K ⊆ O := (Metric.closedBall_subset_ball (by linarith : radius / 2 < radius)).trans hBallO
  have hg0 : WeightedGreen O (A false) (A true) (B false) (B true) w :=
    fun psi eta hp he => (hGreen psi eta hp he).2.2
  have hg (s : Bool) : WeightedGreen O (A s) (A (Bool.not s)) (B s) (B (Bool.not s)) w := by
    cases s
    · exact hg0
    · exact weightedGreen_flip hg0
  have hExists (s : Bool) :
      ∃ (V : Set E4) (A' : Fin 4 → E4 → Operator) (B' : E4 → Operator),
        Extension O K V (A s) (A (Bool.not s)) A' (B s) (B (Bool.not s)) B' w :=
    get_extension hO hK hKO (A s) (A (Bool.not s)) (B s) (B (Bool.not s))
      (hA s) (hA (Bool.not s)) (hB s) (hB (Bool.not s)) w hw hwPos (hg s)
  choose V A' B' hExt using hExists
  let beta := w c / 2
  have hBeta : 0 < beta := div_pos (hwPos c) (by norm_num)
  let S : Set E4 := (V false ∩ V true) ∩ {x | beta < w x}
  have hS : IsOpen S := ((hExt false).openSet.inter (hExt true).openSet).inter
    (isOpen_lt continuous_const hw.continuous)
  have hcS : c ∈ S := ⟨⟨(hExt false).contains hcK, (hExt true).contains hcK⟩, by
    change beta < w c
    dsimp only [beta]
    linarith [hwPos c]⟩
  have hSO : S ⊆ O := fun x hx => (hExt false).inside hx.1.1
  obtain ⟨dFalse, hdFalse, hFalse⟩ := controlled_ball hS hcS hEll
    (fun i => ((hExt false).principal i).1.continuous) ((hExt false).lower).1.continuous
  obtain ⟨dTrue, hdTrue, hTrue⟩ := controlled_ball hS hcS hEll
    (fun i => ((hExt true).principal i).1.continuous) ((hExt true).lower).1.continuous
  let delta := min dFalse dTrue
  have hDelta : 0 < delta := lt_min hdFalse hdTrue
  have hOnBall (s : Bool) (x : E4) (hx : x ∈ Metric.ball c delta) :
      x ∈ S ∧ (∑ i : Fin 4, ‖A' s i x - A' s i c‖ ^ 2) < ell / 4 ∧
        ‖B' s x‖ < ‖B' s c‖ + 1 := by
    cases s
    · exact hFalse x (Metric.ball_subset_ball (min_le_left _ _) hx)
    · exact hTrue x (Metric.ball_subset_ball (min_le_right _ _) hx)
  have hBallS : Metric.ball c delta ⊆ S := fun x hx => (hOnBall false x hx).1
  obtain ⟨chi, hChi, hChiC, hChiS, hPlateau⟩ := fixed_plateau hDelta hBallS
  let R := delta / 4
  let U := Metric.ball c R
  have hR : 0 < R := div_pos hDelta (by norm_num)
  have hRdelta : R < delta := by dsimp only [R]; linarith
  have hClosed : Metric.closedBall c R ⊆ O :=
    ((Metric.closedBall_subset_ball hRdelta).trans hBallS).trans hSO
  have hUDelta : U ⊆ Metric.ball c delta := Metric.ball_subset_ball hRdelta.le
  have hUS : U ⊆ S := hUDelta.trans hBallS
  have hUO : U ⊆ O := Metric.ball_subset_closedBall.trans hClosed
  have hSV (s : Bool) : S ⊆ V s := by
    cases s
    · exact fun x hx => hx.1.1
    · exact fun x hx => hx.1.2
  have hCenter (s : Bool) (i : Fin 4) : A' s i c = A s i c :=
    ((hExt s).principal i).2.2 (hSV s hcS)
  let M₀ := ‖B' false c‖ + ‖B' true c‖ + 1
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hLower (s : Bool) : ‖B' s c‖ + 1 ≤ M₀ := by
    cases s <;> dsimp only [M₀] <;> linarith [norm_nonneg (B' false c), norm_nonneg (B' true c)]
  have hClose (s : Bool) (x : E4) (hx : x ∈ U) :
      (∑ i : Fin 4, ‖A' s i x - A s i c‖ ^ 2) ≤ ell / 4 := by
    simpa only [hCenter] using (hOnBall s x (hUDelta hx)).2.1.le
  have hBoundB (s : Bool) (x : E4) (hx : x ∈ U) : ‖B' s x‖ ≤ M₀ :=
    ((hOnBall s x (hUDelta hx)).2.2.le).trans (hLower s)
  have hMeasure := positive_density_measure_bound
    Metric.isOpen_ball.measurableSet hUO hw.continuous hBeta (fun x hx => (hUS hx).2.le)
  let C₀ := max 1 (normFactor beta).toReal
  refine ⟨R, M₀, C₀, A', B', hR, hM₀, le_max_left _ _, hClosed, ?_, ?_, hClose, hBoundB, ?_⟩
  · intro s i
    exact ⟨((hExt s).principal i).1, ((hExt s).principal i).2.1,
      ((hExt s).principal i).2.2.mono (hUS.trans (hSV s))⟩
  · intro s
    exact ⟨(hExt s).lower.1, (hExt s).lower.2.1, (hExt s).lower.2.2.mono (hUS.trans (hSV s))⟩
  · intro lam L u hL hLocal hWeighted hEq
    constructor
    · intro s
      obtain ⟨hW, hWL⟩ := hWeighted s
      have hU : MemLp (u s) 2 (volume4.restrict U) :=
        MemLp.mono_measure (volume4.restrict_mono_set Metric.ball_subset_closedBall)
          (hLocal s (Metric.closedBall c R) (isCompact_closedBall _ _) hClosed)
      exact ⟨hU, same_restricted_norm_bound hMeasure hL hU hW hWL⟩
    · intro s
      let f : Field := fun x => (lam : ℂ) • u (Bool.not s) x
      have hF (K' : Set E4) (hK' : IsCompact K') (hK'O : K' ⊆ O) :
          MemLp (u s) 2 (volume4.restrict K') ∧ MemLp f 2 (volume4.restrict K') :=
        ⟨hLocal s K' hK' hK'O, (hLocal (Bool.not s) K' hK' hK'O).const_smul (lam : ℂ)⟩
      have hGlobal := (hExt s).cutoffEquation (u s) f hF (hEq s) chi hChi hChiC
        (hChiS.trans (hSV s))
      exact local_equation_of_plateau hPlateau hGlobal

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralChart
