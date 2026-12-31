import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactHolderSubsequence
import KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6MorreyCutoff

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6FiniteHolderExtraction

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory Set Filter
open scoped MeasureTheory Topology ContDiff ENNReal NNReal Pointwise BigOperators BoundedContinuousFunction InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B434:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_cad5a0dc7281_B434_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B434" then
    IO.FS.withFile "B434_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev holderControl {K : Set E4} (H : ℝ) (f : K →ᵇ ℝ) : Prop :=
  ∀ x y : K, ‖f x - f y‖ ≤ H * (dist x y) ^ (1 / 3 : ℝ)

private abbrev holderDifference {K : Set E4} (β ε : ℝ) (f q : K →ᵇ ℝ) : Prop :=
  ∀ x y : K, ‖(f x - q x) - (f y - q y)‖ ≤ ε * (dist x y) ^ β

private abbrev representsOn {K : Set E4} (f : K →ᵇ ℝ) (u : E4 → ℝ) : Prop :=
  ∀ᵐ x ∂((volume : Measure E4).restrict K), ∀ hx : x ∈ K, f ⟨x, hx⟩ = u x

private theorem finite_family_subsequence {K : Set E4} (hK : IsCompact K)
    {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) (m : ℕ) :
    ∀ v : ℕ → Fin m → (K →ᵇ ℝ),
      (∀ n j (x : K), ‖v n j x‖ ≤ B) →
      (∀ n j, holderControl H (v n j)) →
      ∃ (s : ℕ → ℕ) (l : Fin m → (K →ᵇ ℝ)),
        StrictMono s ∧
        (∀ j, Tendsto (fun n => v (s n) j) atTop (𝓝 (l j))) ∧
        (∀ j (x : K), ‖l j x‖ ≤ B) ∧
        (∀ j, holderControl H (l j)) ∧
        (∀ (β ε : ℝ), 0 < β → β < (1 / 3 : ℝ) → 0 < ε →
          ∀ᶠ n in atTop, ∀ j, holderDifference β ε (v (s n) j) (l j)) := by
  induction m with
  | zero =>
      intro v _ _
      refine ⟨id, Fin.elim0, strictMono_id, (fun j => Fin.elim0 j),
        (fun j => Fin.elim0 j), (fun j => Fin.elim0 j), ?_⟩
      intro β ε _ _ _
      exact Eventually.of_forall (fun _ j => Fin.elim0 j)
  | succ m ih =>
      intro v hvBound hvHolder
      obtain ⟨sTail, lTail, hsTail, hTailLimit, hTailBound, hTailHolder, hTailDiff⟩ :=
        ih (fun n j => v n j.succ) (fun n j => hvBound n j.succ)
          (fun n j => hvHolder n j.succ)
      obtain ⟨sHead, lHead, hsHead, hHeadLimit, hHeadBound, hHeadHolder, hHeadDiff⟩ :=
        FourCoordinateCompactHolderSubsequence.original_four_coordinate_compact_holder_subsequence
          K hK B H hB hH (fun n => v (sTail n) 0) (fun n => hvBound (sTail n) 0)
            (fun n => hvHolder (sTail n) 0)
      let s : ℕ → ℕ := sTail ∘ sHead
      let l : Fin (m + 1) → (K →ᵇ ℝ) := Fin.cons lHead lTail
      have hHeadCofinal : Tendsto sHead atTop atTop := hsHead.tendsto_atTop
      refine ⟨s, l, hsTail.comp hsHead, ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [s, l, Function.comp_apply, Fin.cons_zero] using hHeadLimit
        · simpa only [s, l, Function.comp_def, Fin.cons_succ] using
            (hTailLimit k).comp hHeadCofinal
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [l, Fin.cons_zero] using hHeadBound
        · simpa only [l, Fin.cons_succ] using hTailBound k
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [l, Fin.cons_zero] using hHeadHolder
        · simpa only [l, Fin.cons_succ] using hTailHolder k
      · intro β ε hβ hβThird hε
        have hTailNow : ∀ᶠ n in atTop, ∀ j : Fin m,
            holderDifference β ε (v (s n) j.succ) (lTail j) :=
          hHeadCofinal.eventually (hTailDiff β ε hβ hβThird hε)
        have hHeadNow := hHeadDiff β ε hβ hβThird hε
        filter_upwards [hHeadNow, hTailNow] with n hnHead hnTail
        intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [s, l, Function.comp_apply, Fin.cons_zero] using hnHead
        · simpa only [l, Fin.cons_succ] using hnTail k

run_cmd recordBoundary "ACTUAL_FINITE_COMMON_SUBSEQUENCE_AND_ALL_EVENTUAL_BOUNDS_READY"

theorem original_local_w16_finite_collection_common_holder_subsequence :
let μ : Measure E4 := volume;
  let LocWD := fun (O : Set E4) (i : Fin 4) (u v : E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x : E4 => v x * φ x) μ ∧
      Integrable (fun x : E4 => u x * fderiv ℝ φ x (basis i)) μ ∧
      (∫ x : E4, v x * φ x ∂μ) = -(∫ x : E4, u x * fderiv ℝ φ x (basis i) ∂μ);
  ∀ (O : Set E4), IsOpen O →
  ∀ (χ : E4 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
    ∃ Cχ : ℝ, 0 < Cχ ∧
    ∀ (K : Set E4), IsCompact K → (∀ x ∈ K, χ x = 1) →
    ∀ (m : ℕ) (u : ℕ → Fin m → E4 → ℝ) (g : ℕ → Fin m → Fin 4 → E4 → ℝ) (M : ℝ), 0 ≤ M →
      (∀ n j, MemLp (u n j) 6 (μ.restrict O)) →
      (∀ n j i, MemLp (g n j i) 6 (μ.restrict O) ∧ LocWD O i (u n j) (g n j i)) →
      (∀ n j, (eLpNorm (u n j) 6 (μ.restrict O)).toReal +
        ∑ i : Fin 4, (eLpNorm (g n j i) 6 (μ.restrict O)).toReal ≤ M) →
      ∃ (v : ℕ → Fin m → (K →ᵇ ℝ)) (s : ℕ → ℕ) (l : Fin m → (K →ᵇ ℝ)),
        StrictMono s ∧
        (∀ n j, ∀ᵐ x ∂(μ.restrict K), ∀ hx : x ∈ K, v n j ⟨x, hx⟩ = u n j x) ∧
        (∀ n j (x : K), ‖v n j x‖ ≤ Cχ * M) ∧
        (∀ n j (x y : K), ‖v n j x - v n j y‖ ≤ Cχ * M * (dist x y) ^ (1 / 3 : ℝ)) ∧
        (∀ j, Tendsto (fun n => v (s n) j) atTop (𝓝 (l j))) ∧
        (∀ j (x : K), ‖l j x‖ ≤ Cχ * M) ∧
        (∀ j (x y : K), ‖l j x - l j y‖ ≤ Cχ * M * (dist x y) ^ (1 / 3 : ℝ)) ∧
        (∀ (β ε : ℝ), 0 < β → β < (1 / 3 : ℝ) → 0 < ε →
          ∀ᶠ n in atTop, ∀ (j : Fin m) (x y : K),
            ‖(v (s n) j x - l j x) - (v (s n) j y - l j y)‖ ≤ ε * (dist x y) ^ β) := by
  dsimp only
  intro O hO χ hχ hχC hχO
  obtain ⟨Cχ, hCχ, hRepresentative⟩ :=
    FourCoordinateLocalWeakL6MorreyCutoff.original_local_weak_w16_cutoff_holder_representative
      O hO χ hχ hχC hχO
  refine ⟨Cχ, hCχ, ?_⟩
  intro K hK hPlateau m u g M hM hu hg hNorm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hData (n : ℕ) (j : Fin m) :
      ∃ f : K →ᵇ ℝ, representsOn f (u n j) ∧
        (∀ x : K, ‖f x‖ ≤ Cχ * M) ∧ holderControl (Cχ * M) f := by
    obtain ⟨w, hCont, _, _, _, hBound, hHolder, hLocal⟩ :=
      hRepresentative (u n j) (g n j) (hu n j) (hg n j)
    let f : K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x : K => w x, hCont.comp continuous_subtype_val⟩
    have hBoundM :
        Cχ * ((eLpNorm (u n j) 6 ((volume : Measure E4).restrict O)).toReal +
          ∑ i : Fin 4, (eLpNorm (g n j i) 6 ((volume : Measure E4).restrict O)).toReal)
          ≤ Cχ * M :=
      mul_le_mul_of_nonneg_left (hNorm n j) hCχ.le
    refine ⟨f, ?_, ?_, ?_⟩
    · have hAE : w =ᵐ[((volume : Measure E4).restrict K)] u n j :=
        hLocal K hK.isClosed.measurableSet hPlateau
      filter_upwards [hAE] with x hx
      intro hxK
      exact hx
    · intro x
      exact (hBound x).trans hBoundM
    · intro x y
      exact (hHolder x y).trans
        (mul_le_mul_of_nonneg_right hBoundM (Real.rpow_nonneg dist_nonneg _))
  choose v hAE hvBound hvHolder using hData
  have hCM : 0 ≤ Cχ * M := mul_nonneg hCχ.le hM
  obtain ⟨s, l, hs, hLimit, hlBound, hlHolder, hDiff⟩ :=
    finite_family_subsequence hK hCM hCM m v hvBound hvHolder
  exact ⟨v, s, l, hs, hAE, hvBound, hvHolder, hLimit, hlBound, hlHolder, hDiff⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateLocalWeakL6FiniteHolderExtraction
