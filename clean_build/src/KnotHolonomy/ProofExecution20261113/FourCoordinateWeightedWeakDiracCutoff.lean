import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakDiracCutoff
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactDiracCoefficientExtension
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedFormalAdjointTest
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Const

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedWeakDiracCutoff

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped Topology
open scoped MeasureTheory
open scoped ContDiff
open scoped ENNReal
open scoped BigOperators
open scoped InnerProductSpace

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev Matrix := Fiber →L[ℂ] Fiber
private abbrev volume4 : Measure E4 := volume

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B352:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev act (A : Fin 4 → E4 → Matrix) (B : E4 → Matrix)
    (φ : E4 → Fiber) (x : E4) : Fiber :=
  (∑ i : Fin 4, A i x (fderiv ℝ φ x (basis i))) + B x (φ x)

private abbrev adj (A : Fin 4 → E4 → Matrix) (B : E4 → Matrix)
    (φ : E4 → Fiber) (x : E4) : Fiber :=
  -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
    (B x).adjoint (φ x)

private theorem direction_zero {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : E4 → Y} {x : E4} (hx : x ∉ tsupport φ) (i : Fin 4) :
    fderiv ℝ φ x (basis i) = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y : E4 => fderiv ℝ φ y (basis i))
    (fun hy => hx ((tsupport_fderiv_apply_subset ℝ (basis i)) hy))

private theorem act_eq_on_supported_test {V : Set E4}
    {A A' : Fin 4 → E4 → Matrix} {B B' : E4 → Matrix}
    (hA : ∀ i : Fin 4, EqOn (A' i) (A i) V) (hB : EqOn B' B V)
    {φ : E4 → Fiber} (hφ : tsupport φ ⊆ V) :
    act A' B' φ = act A B φ := by
  funext x
  by_cases hx : x ∈ V
  · have hsum : (∑ i : Fin 4, A' i x (fderiv ℝ φ x (basis i))) =
        ∑ i : Fin 4, A i x (fderiv ℝ φ x (basis i)) :=
      Finset.sum_congr rfl (fun i _ => congrArg (fun D : Matrix => D (fderiv ℝ φ x (basis i))) (hA i hx))
    unfold act
    rw [hsum, hB hx]
  · have hOut : x ∉ tsupport φ := fun ht => hx (hφ ht)
    simp only [act, direction_zero hOut, image_eq_zero_of_notMem_tsupport hOut,
      map_zero, Finset.sum_const_zero, add_zero]

private theorem inner_real_left (r : ℝ) (v u : Fiber) :
    inner ℂ (r • v) u = r • inner ℂ v u := by
  rw [← algebraMap_smul ℂ r v]
  exact inner_smul_real_left (𝕜 := ℂ) v u r

run_cmd recordBoundary "ACTUAL_SUPPORTED_TEST_ACTIVITY_AND_REAL_PAIRING_END"

theorem original_weighted_weak_dirac_compact_cutoff :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let M := C →L[ℂ] C;
      let μ : Measure E4 := volume;
      let Act := fun (A : Fin 4 → E4 → M) (B : E4 → M) (ψ : E4 → C) (x : E4) =>
        (∑ i : Fin 4, A i x (fderiv ℝ ψ x (basis i))) + B x (ψ x);
      let Adj := fun (A : Fin 4 → E4 → M) (B : E4 → M) (φ : E4 → C) (x : E4) =>
        -(∑ i : Fin 4, fderiv ℝ (fun y : E4 => (A i y).adjoint (φ y)) x (basis i)) +
          (B x).adjoint (φ x);
      ∀ (U K : Set E4), IsOpen U → IsCompact K → K ⊆ U →
      ∀ (A Q : Fin 4 → E4 → M) (B N : E4 → M),
        (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) U ∧ ContDiffOn ℝ ∞ (Q i) U) →
        ContDiffOn ℝ ∞ B U → ContDiffOn ℝ ∞ N U →
      ∀ w : E4 → ℝ, ContDiff ℝ ∞ w → (∀ x : E4, 0 < w x) →
        (∀ ψ η : E4 → C, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
          (∫ x : E4, w x • inner ℂ (η x) (Act A B ψ x) ∂μ) =
            ∫ x : E4, w x • inner ℂ (Act Q N η x) (ψ x) ∂μ) →
        ∃ (V : Set E4) (A' : Fin 4 → E4 → M) (B' : E4 → M),
          IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
          (∀ i : Fin 4, ContDiff ℝ ∞ (A' i) ∧ HasCompactSupport (A' i) ∧
            tsupport (A' i) ⊆ U ∧ EqOn (A' i) (A i) V ∧
            ∀ x ∈ V, fderiv ℝ (A' i) x = fderiv ℝ (A i) x) ∧
          ContDiff ℝ ∞ B' ∧ HasCompactSupport B' ∧ tsupport B' ⊆ U ∧ EqOn B' B V ∧
          (∀ x ∈ V, fderiv ℝ B' x = fderiv ℝ B x) ∧
          ∀ u f : E4 → C,
            (∀ S : Set E4, IsCompact S → S ⊆ U →
              MemLp u 2 (μ.restrict S) ∧ MemLp f 2 (μ.restrict S)) →
            (∀ η : E4 → C, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
              Integrable (fun x : E4 => w x • inner ℂ (η x) (f x)) μ ∧
              Integrable (fun x : E4 => w x • inner ℂ (Act Q N η x) (u x)) μ ∧
              (∫ x : E4, w x • inner ℂ (η x) (f x) ∂μ) =
                ∫ x : E4, w x • inner ℂ (Act Q N η x) (u x) ∂μ) →
            ∀ χ : E4 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ V →
              let v := fun x : E4 => χ x • u x;
              let g := fun x : E4 => χ x • f x +
                ∑ i : Fin 4, (fderiv ℝ χ x (basis i)) • A i x (u x);
              MemLp v 2 μ ∧ MemLp g 2 μ ∧
              Function.support v ⊆ tsupport χ ∧ Function.support g ⊆ tsupport χ ∧
              (∀ φ : E4 → C, ContDiff ℝ ∞ φ → HasCompactSupport φ →
                Integrable (fun x : E4 => inner ℂ (φ x) (g x)) μ ∧
                Integrable (fun x : E4 => inner ℂ (Adj A' B' φ x) (v x)) μ ∧
                (∫ x : E4, inner ℂ (φ x) (g x) ∂μ) =
                  ∫ x : E4, inner ℂ (Adj A' B' φ x) (v x) ∂μ) := by
  intro C M μ Act Adj U K hU hK hKU A Q B N hAQ hBS hNS w hw hwPos hGreen
  obtain ⟨V, hV, hKV, hVU, hExtension⟩ :=
    FourCoordinateCompactDiracCoefficientExtension.original_local_dirac_coefficients_compact_extension
      U K hU hK hKU
  obtain ⟨A', B', hA', hB'S, hB'C, hB'Supp, hB'Eq, hB'D⟩ :=
    hExtension A B (fun i => (hAQ i).1) hBS
  obtain ⟨Q', N', hQ', hN'S, _, _, hN'Eq, _⟩ :=
    hExtension Q N (fun i => (hAQ i).2) hNS
  have hA'Eq (i : Fin 4) : EqOn (A' i) (A i) V := (hA' i).2.2.2.1
  have hQ'Eq (i : Fin 4) : EqOn (Q' i) (Q i) V := (hQ' i).2.2.2.1
  have hExtendedGreen :
      ∀ ψ η : E4 → Fiber, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
        ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
        (∫ x : E4, w x • inner ℂ (η x) (act A' B' ψ x) ∂volume4) =
          ∫ x : E4, w x • inner ℂ (act Q' N' η x) (ψ x) ∂volume4 := by
    intro ψ η hψS hψC hψV hηS hηC hηV
    rw [act_eq_on_supported_test hA'Eq hB'Eq hψV, act_eq_on_supported_test hQ'Eq hN'Eq hηV]
    exact hGreen ψ η hψS hψC (hψV.trans hVU) hηS hηC (hηV.trans hVU)
  have hPointwise :
      ∀ φ : E4 → Fiber, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        ∀ x : E4, adj A' B' φ x = w x • act Q' N' (fun y : E4 => (w y)⁻¹ • φ y) x :=
    FourCoordinateWeightedFormalAdjointTest.original_weighted_dirac_formal_adjoint_pointwise
      V A' Q' B' N' (fun i => ⟨(hA' i).1, (hQ' i).1⟩) hB'S hN'S w hw hwPos hExtendedGreen
  refine ⟨V, A', B', hV, hKV, hVU, hA', hB'S, hB'C, hB'Supp, hB'Eq, hB'D, ?_⟩
  intro u f hLocal hWeak
  have hUnweighted :
      ∀ φ : E4 → Fiber, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        Integrable (fun x : E4 => inner ℂ (φ x) (f x)) volume4 ∧
        Integrable (fun x : E4 => inner ℂ (adj A' B' φ x) (u x)) volume4 ∧
        (∫ x : E4, inner ℂ (φ x) (f x) ∂volume4) =
          ∫ x : E4, inner ℂ (adj A' B' φ x) (u x) ∂volume4 := by
    intro φ hφS hφC hφV
    let η (x : E4) : Fiber := (w x)⁻¹ • φ x
    have hηS : ContDiff ℝ ∞ η := (hw.inv (fun x => (hwPos x).ne')).smul hφS
    have hηSupp : tsupport η ⊆ tsupport φ := tsupport_smul_subset_right _ _
    have hηC : HasCompactSupport η := hφC.of_isClosed_subset (isClosed_tsupport η) hηSupp
    have hηV : tsupport η ⊆ V := hηSupp.trans hφV
    have hTest :
        Integrable (fun x : E4 => w x • inner ℂ (η x) (f x)) volume4 ∧
        Integrable (fun x : E4 => w x • inner ℂ (act Q N η x) (u x)) volume4 ∧
        (∫ x : E4, w x • inner ℂ (η x) (f x) ∂volume4) =
          ∫ x : E4, w x • inner ℂ (act Q N η x) (u x) ∂volume4 :=
      hWeak η hηS hηC (hηV.trans hVU)
    have hLeft : (fun x : E4 => w x • inner ℂ (η x) (f x)) =
        (fun x : E4 => inner ℂ (φ x) (f x)) := by
      funext x
      rw [← inner_real_left]
      change inner ℂ (w x • ((w x)⁻¹ • φ x)) (f x) = _
      rw [smul_smul, mul_inv_cancel₀ (hwPos x).ne', one_smul]
    have hAct : act Q' N' η = act Q N η := act_eq_on_supported_test hQ'Eq hN'Eq hηV
    have hRight : (fun x : E4 => w x • inner ℂ (act Q N η x) (u x)) =
        (fun x : E4 => inner ℂ (adj A' B' φ x) (u x)) := by
      funext x
      have hAdj : adj A' B' φ x = w x • act Q' N' η x := hPointwise φ hφS hφC hφV x
      rw [hAdj, inner_real_left, hAct]
    rwa [hLeft, hRight] at hTest

  intro χ hχS hχC hχV v g
  let gExtended (x : E4) : Fiber := χ x • f x +
    ∑ i : Fin 4, (fderiv ℝ χ x (basis i)) • A' i x (u x)
  have hVLocal (S : Set E4) (hSC : IsCompact S) (hSV : S ⊆ V) :
      MemLp u 2 (volume4.restrict S) ∧ MemLp f 2 (volume4.restrict S) :=
    hLocal S hSC (hSV.trans hVU)
  have hCut :
      MemLp v 2 volume4 ∧ MemLp gExtended 2 volume4 ∧
        ∀ φ : E4 → Fiber, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          Integrable (fun x : E4 => inner ℂ (φ x) (gExtended x)) volume4 ∧
          Integrable (fun x : E4 => inner ℂ (adj A' B' φ x) (v x)) volume4 ∧
          (∫ x : E4, inner ℂ (φ x) (gExtended x) ∂volume4) =
            ∫ x : E4, inner ℂ (adj A' B' φ x) (v x) ∂volume4 :=
    FourCoordinateWeakDiracCutoff.original_weak_first_order_cutoff
      V A' B' (fun i => (hA' i).1) hB'S u f hVLocal hUnweighted χ hχS hχC hχV
  have hG : gExtended = g := by
    funext x
    change χ x • f x + (∑ i : Fin 4, (fderiv ℝ χ x (basis i)) • A' i x (u x)) =
      χ x • f x + ∑ i : Fin 4, (fderiv ℝ χ x (basis i)) • A i x (u x)
    apply congrArg (fun z : Fiber => χ x • f x + z)
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ V
    · rw [hA'Eq i hx]
    · have hOut : x ∉ tsupport χ := fun ht => hx (hχV ht)
      simp only [direction_zero hOut i, zero_smul]
  rw [hG] at hCut
  have hVSupp : Function.support v ⊆ tsupport χ := by
    intro x hx
    by_contra hOut
    exact hx (by simp [v, image_eq_zero_of_notMem_tsupport hOut])
  have hGSupp : Function.support g ⊆ tsupport χ := by
    intro x hx
    by_contra hOut
    exact hx (by simp only [g, image_eq_zero_of_notMem_tsupport hOut, direction_zero hOut,
      zero_smul, Finset.sum_const_zero, add_zero])
  exact ⟨hCut.1, hCut.2.1, hVSupp, hGSupp, hCut.2.2⟩

run_cmd recordBoundary "ACTUAL_B315_LITERAL_ORIGINAL_COEFFICIENT_CUTOFF_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeightedWeakDiracCutoff
