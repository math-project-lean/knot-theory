import KnotHolonomy.ProofExecution20261113.S4SameCoordinateSpectralHeatKernel
import KnotHolonomy.ProofExecution20261113.S4OriginalRotationPreservesRoundMeasure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.ZMod.Basic

noncomputable section
open Filter MeasureTheory KnotHolonomy.ProofExecution20261113 Function
open scoped BigOperators InnerProductSpace Topology NNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000


open scoped _root_.Topology

private def b589Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B589:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_932d92ee1285_B589_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B589" then
    IO.FS.withFile "B589_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b589Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4SameCyclicSpectralDiagonalCharacter

-- The proof markers record which verification boundaries Lean has reached.
set_option linter.unusedTactic false in
theorem same_graded_cyclic_diagonal_integral_is_negative_kernel_character.{v,u} :
let S4 := S4StereographicMetric.S4;
∀ (n : ℕ),
  let V := EuclideanSpace ℂ (Fin n);
  ∀ (ι : Type v) [Countable ι] (ev : ι → ℝ) (C : ℝ), 0 ≤ C →
    (∀ N : ℕ, Set.Finite {i : ι | |ev i| ≤ (N : ℝ)} ∧
      ((Set.ncard {i : ι | |ev i| ≤ (N : ℝ)} : ℕ) : ℝ) ≤ C * ((N : ℝ) + 1) ^ 4) →
    ∀ (e : ι → S4 → V) (A : ℝ) (m : ℕ), 0 ≤ A →
      (∀ i, Continuous (e i)) →
      (∀ i x, ‖e i x‖ ≤ A * (1 + |ev i|) ^ m) →
      let w := fun (t : ℝ) (i : ι) => Real.exp (-t * (ev i) ^ 2);
      let k := fun (t : ℝ) (x y : S4) (i : ι) =>
        ((w t i : ℂ)) • (innerSL ℂ (e i y)).smulRight (e i x);
      let K := fun (t : ℝ) (x y : S4) => ∑' i, k t x y i;
      letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
      let μ := S4RoundVolume.roundVolume;
      letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (J : H →ₗᵢ[ℂ] Lp V 2 μ) (b : HilbertBasis ι ℂ H),
        (∀ i, (fun p : S4 => J (b i) p) =ᵐ[μ] e i) →
        ∀ (ν : ℕ), 0 < ν →
          let θ := 2 * Real.pi / (ν : ℝ);
          let R := RoundS4CyclicGeometry.sphereRotate θ;
          let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
          ∀ (U Γ : H ≃ₗᵢ[ℂ] H) (T : S4 → V →L[ℂ] V) (G : V →L[ℂ] V),
            Continuous T →
            (∀ x : H, (fun p : S4 => J (U x) p) =ᵐ[μ]
              fun p : S4 => T p (J x (Rinv p))) →
            (∀ x : H, (fun p : S4 => J (Γ x) p) =ᵐ[μ]
              fun p : S4 => G (J x p)) →
            ∀ (HT : ℝ≥0 → H →L[ℂ] H) (Vminus : Submodule ℂ H) [FiniteDimensional ℂ Vminus]
              (ρ : Representation ℂ (Multiplicative (ZMod (2 * ν))) Vminus),
              (∀ (t : ℝ≥0), 0 < t → ∀ i, HT t (b i) = (w (t : ℝ) i : ℂ) • b i) →
              (∀ (r : ℕ) (t : ℝ≥0), 0 < t →
                (∑' i, inner ℂ (b i) (Γ (((fun x : H => U x)^[r]) (HT t (b i))))) =
                  -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))))) →
              ∃ Tpow : ℕ → S4 → V →L[ℂ] V,
                (∀ p : S4, Tpow 0 p = ContinuousLinearMap.id ℂ V) ∧
                (∀ (r : ℕ) (p : S4), Tpow (r + 1) p = (T p).comp (Tpow r (Rinv p))) ∧
                (∀ r : ℕ, Continuous (Tpow r)) ∧
                (∀ (r : ℕ) (x : H),
                  (fun p : S4 => J (Γ (((fun z : H => U z)^[r]) x)) p) =ᵐ[μ]
                    fun p : S4 => G (Tpow r p (J x ((Rinv^[r]) p)))) ∧
                ∀ (r : ℕ) (t : ℝ≥0), 0 < t →
                  let tr := fun L : V →L[ℂ] V => LinearMap.trace ℂ V L.toLinearMap;
                  let twisted := fun p : S4 => G.comp (Tpow r p);
                  Integrable (fun p : S4 => tr ((twisted p).comp (K (t : ℝ) ((Rinv^[r]) p) p))) μ ∧
                  (∫ p : S4, tr ((twisted p).comp (K (t : ℝ) ((Rinv^[r]) p) p)) ∂μ) =
                    -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν)))) ∧
                  (∫ p : S4, tr ((K (t : ℝ) p ((R^[r]) p)).comp (twisted ((R^[r]) p))) ∂μ) =
                    -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν))))
 := by
  intro S4 n V ι instCount ev C hC hCount e A m hA hContE hBound w k K
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ
  let _ : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  intro H instNorm instInner instComplete J b hRead ν hν θ R Rinv U Γ T G hT hU hΓ HT Vminus instDim ρ hHT
    hCharacter
  let F : H → H := fun z => U z
  have hRCont : Continuous R := (RoundS4CyclicGeometry.sphereRotate_smooth θ).continuous
  have hRinvCont : Continuous Rinv := (RoundS4CyclicGeometry.sphereRotate_smooth (-θ)).continuous
  have hLeft : Function.LeftInverse Rinv R := by
    intro p
    change RoundS4CyclicGeometry.sphereRotate (-θ)
      (RoundS4CyclicGeometry.sphereRotate θ p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add, neg_add_cancel,
      RoundS4CyclicGeometry.sphereRotate_zero]
  obtain ⟨_, _, _, _, _, hRMeasure⟩ :=
    S4OriginalRotationPreservesRoundMeasure.original_sphere_rotation_preserves_exact_round_volume θ
  obtain ⟨_, _, _, _, _, hRinvMeasure⟩ :=
    S4OriginalRotationPreservesRoundMeasure.original_sphere_rotation_preserves_exact_round_volume (-θ)
  have hRPres : MeasurePreserving R μ μ := hRMeasure
  have hRinvPres : MeasurePreserving Rinv μ μ := hRinvMeasure
  run_tac do liftM (b589Boundary "ORIGINAL_ROTATION_AND_MEASURE")
  let Tpow : ℕ → S4 → V →L[ℂ] V :=
    Nat.rec (fun _ : S4 => ContinuousLinearMap.id ℂ V)
      (fun _ previous p => (T p).comp (previous (Rinv p)))
  have hZero (p : S4) : Tpow 0 p = ContinuousLinearMap.id ℂ V := rfl
  have hSucc (r : ℕ) (p : S4) : Tpow (r + 1) p = (T p).comp (Tpow r (Rinv p)) := rfl
  have hTpowCont : ∀ r : ℕ, Continuous (Tpow r) := by
    intro r
    induction r with
    | zero => exact continuous_const
    | succ r ih => exact hT.clm_comp (ih.comp hRinvCont)
  have hIter : ∀ (r : ℕ) (x : H),
      (fun p : S4 => J ((F^[r]) x) p) =ᵐ[μ]
        fun p : S4 => Tpow r p (J x ((Rinv^[r]) p)) := by
    intro r
    induction r with
    | zero =>
      intro x
      exact Filter.Eventually.of_forall (fun p => by rfl)
    | succ r ih =>
      intro x
      have hPrevious := hRinvPres.quasiMeasurePreserving.ae_eq_comp (ih x)
      filter_upwards [hU ((F^[r]) x), hPrevious] with p hStep hAtPrevious
      have hMoved : J ((F^[r]) x) (Rinv p) =
          Tpow r (Rinv p) (J x ((Rinv^[r]) (Rinv p))) := hAtPrevious
      change J ((F^[r.succ]) x) p = Tpow r.succ p (J x ((Rinv^[r.succ]) p))
      rw [Function.iterate_succ_apply' F, Function.iterate_succ_apply Rinv, hSucc]
      change J (U ((F^[r]) x)) p = T p (Tpow r (Rinv p) (J x ((Rinv^[r]) (Rinv p))))
      rw [hStep, hMoved]
  have hGraded (r : ℕ) (x : H) :
      (fun p : S4 => J (Γ ((F^[r]) x)) p) =ᵐ[μ]
        fun p : S4 => G (Tpow r p (J x ((Rinv^[r]) p))) := by
    filter_upwards [hΓ ((F^[r]) x), hIter r x] with p hg hr
    rw [hg, hr]
  run_tac do liftM (b589Boundary "ORIGINAL_GRADED_COORDINATE_POWERS")
  refine ⟨Tpow, hZero, hSucc, hTpowCont, hGraded, ?_⟩
  intro r t ht tr twisted
  let Uc : H →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  let Γc : H →L[ℂ] H := Γ.toLinearIsometry.toContinuousLinearMap
  let B : H →L[ℂ] H := Γc.comp (Uc ^ r)
  have hPower (x : H) : (Uc ^ r) x = (F^[r]) x :=
    congrFun (FunLike.coe_pow_eq_iterate Uc r) x
  have hNorm (i : ι) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hTwistedCont : Continuous twisted :=
    (continuous_const : Continuous (fun _ : S4 => G)).clm_comp (hTpowCont r)
  have hReadB (i : ι) :
      (fun p : S4 => J (B (b i)) p) =ᵐ[μ]
        fun p : S4 => twisted p (e i ((Rinv^[r]) p)) := by
    have hAtInverse := (hRinvPres.iterate r).quasiMeasurePreserving.ae_eq_comp (hRead i)
    filter_upwards [hGraded r (b i), hAtInverse] with p hGrade hBasis
    have hValue : J (b i) ((Rinv^[r]) p) = e i ((Rinv^[r]) p) := hBasis
    change J (Γ ((Uc ^ r) (b i))) p = G (Tpow r p (e i ((Rinv^[r]) p)))
    rw [hPower, hGrade, hValue]
  have htReal : 0 < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨_, hInt, hTrace, hSwap⟩ :=
    S4SameCoordinateSpectralHeatKernel.original_twisted_diagonal_integral_is_same_weighted_trace
      n ι ev C hC hCount e A m hA hContE hBound H J (fun i => b i) hNorm hRead
      (R^[r]) (Rinv^[r]) twisted B (hRCont.iterate r) (hRinvCont.iterate r)
      hTwistedCont (hLeft.iterate r) (hRPres.iterate r) hReadB (t : ℝ) htReal
  run_tac do liftM (b589Boundary "EXACT_B575_DIAGONAL_AND_SWAP")
  have hTerm (i : ι) :
      (w (t : ℝ) i : ℂ) * inner ℂ (b i) (B (b i)) =
        inner ℂ (b i) (Γ ((F^[r]) (HT t (b i)))) := by
    rw [← hPower (HT t (b i)), hHT t ht i]
    change _ = inner ℂ (b i) (Γc ((Uc ^ r) ((w (t : ℝ) i : ℂ) • b i)))
    simp only [B, ContinuousLinearMap.comp_apply, map_smul, inner_smul_right]
  have hTraceValue :
      (∫ p : S4, tr ((twisted p).comp (K (t : ℝ) ((Rinv^[r]) p) p)) ∂μ) =
        -LinearMap.trace ℂ Vminus (ρ (Multiplicative.ofAdd (r : ZMod (2 * ν)))) := by
    calc
      _ = ∑' i, (w (t : ℝ) i : ℂ) * inner ℂ (b i) (B (b i)) := hTrace
      _ = ∑' i, inner ℂ (b i) (Γ ((F^[r]) (HT t (b i)))) := tsum_congr hTerm
      _ = _ := hCharacter r t ht
  exact ⟨hInt, hTraceValue, hSwap.symm.trans hTraceValue⟩

run_cmd b589Boundary "DECLARATION_1"

run_cmd b589Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameCyclicSpectralDiagonalCharacter
