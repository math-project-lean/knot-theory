import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedWeakDiracCutoff
import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakDiracSmoothRepresentative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set Filter Function
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators InnerProductSpace
open scoped BoundedContinuousFunction NNReal Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedWeakDiracKernelSmoothRepresentative

private abbrev Coordinates := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Operator := Coordinates →L[ℂ] Coordinates
private abbrev Field := E4 → Coordinates
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B429:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bcc86334f6dd_B429_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B429" then
    IO.FS.withFile "B429_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private abbrev cutoff (χ : E4 → ℝ) (u : Field) : Field :=
  fun x => χ x • u x

private abbrev cutoffSource (A : Fin 4 → E4 → Operator) (χ : E4 → ℝ) (u : Field) : Field :=
  fun x => χ x • (0 : Field) x + ∑ i : Fin 4, direction i χ x • A i x (u x)

private abbrev LocalKernel (U : Set E4) (A : Fin 4 → E4 → Operator) (B : E4 → Operator)
    (u : Field) : Prop :=
  ∀ φ : Field, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    Integrable (fun x : E4 => inner ℂ (testAdjoint A B φ x) (u x)) volume4 ∧
    (∫ x : E4, inner ℂ (testAdjoint A B φ x) (u x) ∂volume4) = 0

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

private theorem local_kernel_of_cutoff {U : Set E4} {A A' : Fin 4 → E4 → Operator}
    {B' : E4 → Operator} {u : Field} {χ : E4 → ℝ}
    (hPlateau : ∀ x ∈ U, χ x = 1 ∧ ∀ i : Fin 4, direction i χ x = 0)
    (hLocal : WeakEquation A' B' (cutoff χ u) (cutoffSource A χ u)) :
    LocalKernel U A' B' u := by
  intro φ hφ hφC hφU
  have hLeft : (fun x : E4 => inner ℂ (φ x) (cutoffSource A χ u x)) = (0 : E4 → ℂ) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have hg : cutoffSource A χ u x = 0 := by
        have hs : (∑ i : Fin 4, direction i χ x • A i x (u x)) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [(hPlateau x (hφU hx)).2 i]
          exact zero_smul ℝ (A i x (u x))
        simp only [cutoffSource, Pi.zero_apply, smul_zero, zero_add, hs]
      simp only [hg, inner_zero_right, Pi.zero_apply]
    · simp only [value_zero_off hx, inner_zero_left, Pi.zero_apply]
  have hRight :
      (fun x : E4 => inner ℂ (testAdjoint A' B' φ x) (cutoff χ u x)) =
        fun x : E4 => inner ℂ (testAdjoint A' B' φ x) (u x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · simp only [cutoff, (hPlateau x (hφU hx)).1, one_smul]
    · simp only [adjoint_zero_off A' B' φ hx, inner_zero_left]
  obtain ⟨_, hInt, hEq⟩ := hLocal φ hφ hφC
  rw [hRight] at hInt
  rw [hLeft, hRight, integral_zero'] at hEq
  exact ⟨hInt, hEq.symm⟩

run_cmd recordBoundary "ORIGINAL_UNWEIGHTED_TESTS_READY"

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

run_cmd recordBoundary "ORIGINAL_COEFFICIENT_AND_PLATEAU_BALL_READY"

theorem original_weighted_weak_dirac_kernel_smooth_representative :
  let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let M := C →L[ℂ] C;
    let μ : Measure E4 := volume;
    let Act := fun (A : Fin 4 → E4 → M) (B : E4 → M) (ψ : E4 → C) (x : E4) =>
      (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
    ∀ (U : Set E4) (c : E4), IsOpen U → c ∈ U →
    ∀ (A Q : Fin 4 → E4 → M) (B N : E4 → M),
      (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) U ∧ ContDiffOn ℝ ∞ (Q i) U) →
      ContDiffOn ℝ ∞ B U → ContDiffOn ℝ ∞ N U →
    ∀ w : E4 → ℝ, ContDiff ℝ ∞ w → (∀ x : E4, 0 < w x) →
      (∀ ψ η : E4 → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
        (∫ x : E4, w x • inner ℂ (η x) (Act A B ψ x) ∂μ) =
          ∫ x : E4, w x • inner ℂ (Act Q N η x) (ψ x) ∂μ) →
    ∀ (ellipticity : ℝ), 0 < ellipticity →
      (∀ (ξ : E4) (z : C),
        ellipticity * (∑ i : Fin 4, (ξ i) ^ 2) * ‖z‖ ^ 2 ≤ ‖∑ i : Fin 4, ξ i • A i c z‖ ^ 2) →
    ∀ u : E4 → C,
      (∀ S : Set E4, IsCompact S → S ⊆ U → MemLp u 2 (μ.restrict S)) →
      (∀ η : E4 → C, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
        Integrable (fun x : E4 => w x • inner ℂ (Act Q N η x) (u x)) μ ∧
        (∫ x : E4, w x • inner ℂ (Act Q N η x) (u x) ∂μ) = 0) →
    ∃ (r : ℝ) (v : E4 → C), 0 < r ∧ Metric.closedBall c r ⊆ U ∧
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧
      v =ᵐ[μ.restrict (Metric.ball c r)] u ∧
      v =ᵐ[(μ.restrict (Metric.ball c r)).withDensity (fun x : E4 => ENNReal.ofReal (w x))] u := by
  dsimp only
  intro U c hU hcU A Q B N hA hB hN w hw hwPos hGreen ellipticity hEll hSymbol u hu huWeighted
  obtain ⟨V, A', B', hV, hCV, hVU, hA', hB', hBC, _, _, _, hCutoff⟩ :=
    FourCoordinateWeightedWeakDiracCutoff.original_weighted_weak_dirac_compact_cutoff
      U {c} hU (isCompact_singleton) (Set.singleton_subset_iff.mpr hcU)
      A Q B N hA hB hN w hw hwPos hGreen
  have hcV : c ∈ V := hCV (Set.mem_singleton c)
  have hCenter (i : Fin 4) : A' i c = A i c := (hA' i).2.2.2.1 hcV
  obtain ⟨δ, hδ, hδData⟩ :=
    controlled_ball hV hcV hEll (fun i => (hA' i).1.continuous) hB'.continuous
  have hδV : Metric.ball c δ ⊆ V := fun x hx => (hδData x hx).1
  obtain ⟨χ, hχ, hχC, hχV, hFlat⟩ := fixed_plateau hδ hδV
  have hWeighted (η : Field) (hη : ContDiff ℝ ∞ η)
      (hηC : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
      Integrable (fun x : E4 => w x • inner ℂ (η x) ((0 : Field) x)) volume4 ∧
      Integrable (fun x : E4 => w x • inner ℂ (action Q N η x) (u x)) volume4 ∧
      (∫ x : E4, w x • inner ℂ (η x) ((0 : Field) x) ∂volume4) =
        ∫ x : E4, w x • inner ℂ (action Q N η x) (u x) ∂volume4 := by
    obtain ⟨hInt, hEq⟩ := huWeighted η hη hηC hηU
    exact ⟨by simp, hInt, by simpa only [Pi.zero_apply, inner_zero_right, smul_zero, integral_zero]
      using hEq.symm⟩
  have hLocal : WeakEquation A' B' (cutoff χ u) (cutoffSource A χ u) :=
    (hCutoff u (0 : Field) (fun S hS hSU => ⟨hu S hS hSU, MemLp.zero⟩) hWeighted
      χ hχ hχC hχV).2.2.2.2
  let R := δ / 4
  have hR : 0 < R := by dsimp only [R]; linarith
  have hRδ : R < δ := by dsimp only [R]; linarith
  have hRV : Metric.ball c R ⊆ V := (Metric.ball_subset_ball hRδ.le).trans hδV
  have hRU : Metric.ball c R ⊆ U := hRV.trans hVU
  have hControl (x : E4) (hx : x ∈ Metric.ball c R) :
      (∑ i : Fin 4, ‖A' i x - A i c‖ ^ 2) ≤ ellipticity / 4 ∧ ‖B' x‖ ≤ ‖B' c‖ + 1 := by
    have hxδ : x ∈ Metric.ball c δ := Metric.ball_subset_ball hRδ.le hx
    have hn := (hδData x hxδ).2
    refine ⟨?_, hn.2.le⟩
    simpa only [hCenter] using hn.1.le
  have hKer : LocalKernel (Metric.ball c R) A' B' u :=
    local_kernel_of_cutoff hFlat hLocal
  let r := R / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  have hrR : r < R := by dsimp only [r]; linarith
  obtain ⟨v, hv, hvC, hvSupp, hvAE⟩ :=
    FourCoordinateLocalWeakDiracSmoothRepresentative.original_local_weak_dirac_kernel_smooth_representative
      c R hR A' B' (fun i => ⟨(hA' i).1, (hA' i).2.1⟩) hB' hBC
      (fun i => A i c) ellipticity (‖B' c‖ + 1) hEll
      (add_nonneg (norm_nonneg _) (by norm_num)) hSymbol
      (fun x hx => (hControl x hx).1) (fun x hx => (hControl x hx).2)
      u (fun K hK hKR => hu K hK (hKR.trans hRU)) hKer r hr hrR
  refine ⟨r, v, hr, (Metric.closedBall_subset_ball hrR).trans hRU, hv, hvC,
    hvSupp.trans hRU, hvAE, ?_⟩
  exact (withDensity_absolutelyContinuous (volume4.restrict (Metric.ball c r))
    (fun x : E4 => ENNReal.ofReal (w x))).ae_eq hvAE

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedWeakDiracKernelSmoothRepresentative
