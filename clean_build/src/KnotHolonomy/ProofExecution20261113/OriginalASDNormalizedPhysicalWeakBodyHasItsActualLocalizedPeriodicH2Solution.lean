import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactPhysicalWeakJetsEnterTheSamePeriodicHaarProblem
import KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalVolumeAdjointTransfersToTheSameFlatChart
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 22000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPhysicalWeakBodyHasItsActualLocalizedPeriodicH2Solution

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1179:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5c859d1e554c_B1179_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev Tor4 := UnitAddTorus (Fin 4)

private def part {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (v : E4 → F) (x : E4) : F :=
  fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))

private theorem cut_jets_from_cell_germ {f g : E4 → ℝ} {x : E4}
    (h : f =ᶠ[𝓝 x] g) :
    f x = g x ∧ (∀ i, part i f x = part i g x) ∧
      ∀ i j, part i (part j f) x = part i (part j g) x := by
  have hPart (i : Fin 4) : part i f =ᶠ[𝓝 x] part i g :=
    h.fderiv.fun_comp (fun L : E4 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
  refine ⟨h.eq_of_nhds, (fun i => (hPart i).eq_of_nhds), ?_⟩
  intro i j
  have hDeriv : fderiv ℝ (part j f) x = fderiv ℝ (part j g) x := (hPart j).fderiv_eq
  exact congrArg (fun L : E4 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hDeriv

run_cmd recordBoundary "CLOSED_CELL_CUTOFF_TWO_JET_GERM"

set_option linter.unusedTactic false in
theorem same_actual_normalized_physical_weak_input_has_periodic_H2_value_and_forcing :
∀ r : ℕ,
  let A := EuclideanSpace ℝ (Fin r);
  let E := EuclideanSpace ℝ (Fin 4);
  let G := Matrix (Fin 4) (Fin 4) ℝ;
  let EndA := A →L[ℝ] A;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
  let closedBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi};
  let lattice := fun (n : Fin 4 → ℤ) => (WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ)) : E);
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let Tor := UnitAddTorus (Fin 4);
  let mu := (volume : Measure Tor);
  let H := Lp A 2 mu;
  let HC := Lp ℂ 2 mu;
  let F := (UnitAddTorus.mFourierBasis : HilbertBasis (Fin 4 → ℤ) ℂ HC);
  let coeff := fun i : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)).compLpL 2 mu;
  let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
  let physRead := fun z : Tor => (WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let delta := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (i : Fin 4) (u : E → F) x => fderiv ℝ u x (d i);
  let I := ContinuousLinearMap.id ℝ A;
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U → U ⊆ openBox →
    ∀ (g : E → G) (lower : Fin 4 → E → EndA) (zero : E → EndA),
      ContDiffOn ℝ ∞ g U → (∀ x ∈ U, (g x).PosDef) → g x₀ = 1 →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
        ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
          let principalError := fun (i j : Fin 4) (x : E) =>
            (if i = j then 1 else 0) - (g x)⁻¹ i j;
          (∀ i j x, x ∈ V → |principalError i j x| ≤ ε) ∧
          ∀ K : Set E, IsCompact K → K ⊆ V →
            ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ V ∧
              (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x | θ x = 1} ∧
              ∃ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndA) (c : E → EndA),
                (∀ i j, ContDiff ℝ ∞ (a i j)) ∧
                (∀ i, ContDiff ℝ ∞ (b i)) ∧ ContDiff ℝ ∞ c ∧
                (∀ (n : Fin 4 → ℤ) x,
                  (∀ i j, a i j (x + lattice n) = a i j x) ∧
                  (∀ i, b i (x + lattice n) = b i x) ∧ c (x + lattice n) = c x) ∧
                (∀ i j x, |a i j x| ≤ ε) ∧
                (∃ C : ℝ, 0 ≤ C ∧ (∀ i x, ‖b i x‖ ≤ C) ∧ (∀ x, ‖c x‖ ≤ C)) ∧
                (∀ x ∈ closedBox,
                  (∀ i j, a i j x = θ x * principalError i j x) ∧
                  (∀ i, b i x = θ x • lower i x) ∧ c x = θ x • zero x) ∧
                let bstar := fun (j : Fin 4) (x : E) =>
                  ((∑ i : Fin 4, (delta i (a i j) x + delta i (a j i) x)) • I) - (b j x).adjoint;
                let cstar := fun x =>
                  ((∑ i : Fin 4, ∑ j : Fin 4, delta i (delta j (a i j)) x) • I) -
                    (∑ i : Fin 4, (delta i (b i) x).adjoint) + (c x).adjoint;
                (∀ f : E → A, ∀ x ∈ K,
                  -(∑ i : Fin 4, delta i (delta i f) x) +
                    (∑ i : Fin 4, ∑ j : Fin 4, a i j x • delta i (delta j f) x) +
                    (∑ i : Fin 4, b i x (delta i f x)) + c x (f x) =
                  -(∑ i : Fin 4, ∑ j : Fin 4, (g x)⁻¹ i j • delta i (delta j f) x) +
                    (∑ i : Fin 4, lower i x (delta i f x)) + zero x (f x)) ∧
                ∃ (Au : Fin 4 → Fin 4 → H →L[ℝ] H)
                    (Bu Bs : Fin 4 → H →L[ℝ] H) (Cu Cs : H →L[ℝ] H),
                  (∀ i j, ‖Au i j‖ ≤ ε) ∧
                  (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[mu] fun z => a i j (physRead z) • f z) ∧
                  (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[mu] fun z => b i (physRead z) (f z)) ∧
                  (∀ (f : H) i, (fun z : Tor => Bs i f z) =ᵐ[mu] fun z => bstar i (physRead z) (f z)) ∧
                  (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[mu] fun z => c (physRead z) (f z)) ∧
                  (∀ f : H, (fun z : Tor => Cs f z) =ᵐ[mu] fun z => cstar (physRead z) (f z)) ∧
                  ∃ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H)
                      (T : Fin 4 → Fin 4 → H →L[ℝ] H),
                    (∀ (f : H) i k, F.repr (coeff i (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff i f) k) ∧
                    (∀ (f : H) i j k, F.repr (coeff i (D j f)) k =
                      (Complex.I * (k j : ℂ)) * F.repr (coeff i (J f)) k) ∧
                    (∀ (f : H) i j l k, F.repr (coeff i (T j l f)) k =
                      (Complex.I * (k j : ℂ)) * (Complex.I * (k l : ℂ)) * F.repr (coeff i (J f)) k) ∧
                    let P := -(∑ i : Fin 4, T i i) +
                      (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
                      (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J;
                    let Pphys := fun (f : E → A) (x : E) =>
                      -(∑ i : Fin 4, delta i (delta i f) x) +
                      (∑ i : Fin 4, ∑ j : Fin 4, a i j x • delta i (delta j f) x) +
                      (∑ i : Fin 4, b i x (delta i f x)) + c x (f x);
                    let muK := (volume : Measure E).restrict K;
                    let HK := Lp A 2 muK;
                    let Ktor := physRead ⁻¹' K;
                    ∀ (O : Set E) (chi : E → ℝ), IsOpen O → O ⊆ K →
                      ContDiff ℝ ∞ chi → HasCompactSupport chi → tsupport chi ⊆ O →
                      ∃ (ret : HK →L[ℝ] H) (Mchi K0 : H →L[ℝ] H)
                        (K1 : Fin 4 → H →L[ℝ] H)
                        (Solve : (HK × (HK × (Fin 4 → HK))) →L[ℝ] H),
                      (∀ f : HK, (fun z : Tor => ret f z) =ᵐ[mu]
                        Ktor.indicator (fun z => f (physRead z))) ∧
                      (∀ f : H, (fun z : Tor => Mchi f z) =ᵐ[mu] fun z => chi (physRead z) • f z) ∧
                      let m := fun i j x => a i j x - (if i = j then 1 else 0);
                      let c0 := fun x => ((∑ i : Fin 4, ∑ j : Fin 4, m i j x * delta i (delta j chi) x) • I) +
                          ∑ i : Fin 4, (delta i chi x) • b i x;
                      let c1 := fun (j : Fin 4) x => ∑ i : Fin 4, (m i j x + m j i x) * delta i chi x;
                      (∀ f : H, (fun z : Tor => K0 f z) =ᵐ[mu] fun z => c0 (physRead z) (f z)) ∧
                      (∀ (f : H) j, (fun z : Tor => K1 j f z) =ᵐ[mu] fun z => c1 j (physRead z) • f z) ∧
                      ∃ lambda : ℝ, 1 ≤ lambda ∧
                        let flat := (volume : Measure E).restrict O;
                        let Test := fun (v : E → A) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
                        ∀ (rho : E → ℝ), ContDiffOn ℝ ∞ rho O → (∀ x ∈ O, 0 < rho x) →
                        let phys := flat.withDensity (fun x => ENNReal.ofReal (rho x));
                        ∀ (Q : (E → A) → E → A),
                          (∀ v, Test v → ContinuousOn (Q v) O) →
                          (∀ f v, Test f → Test v →
                            (∫ x : E, inner ℝ (Pphys f x) (v x) ∂phys) =
                              ∫ x : E, inner ℝ (f x) (Q v x) ∂phys) →
                          ∀ (u g : HK) (du : Fin 4 → HK),
                            MemLp (fun x : E => u x) 2 phys →
                            MemLp (fun x : E => g x) 2 phys →
                            (∀ v, Test v →
                              (∫ x : E, inner ℝ (u x) (Q v x) ∂phys) =
                                ∫ x : E, inner ℝ (g x) (v x) ∂phys) →
                            (∀ i v, Test v →
                              (∫ x : E, inner ℝ (du i x) (v x) ∂flat) =
                                -(∫ x : E, inner ℝ (u x) (delta i v x) ∂flat)) →
                            let f := Solve (u,g,du);
                            let gu := Mchi (ret g) + K0 (ret u) + ∑ i : Fin 4, K1 i (ret (du i));
                            J f = Mchi (ret u) ∧ P f = gu ∧
                            ‖f‖ ≤ (2 / (1 - 16 * ε)) * (‖gu‖ + lambda * ‖Mchi (ret u)‖)

    := by
  classical
  intro r
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro U x₀ hU hx₀ hUbox g lower zero hg hpos hcenter hlower hzero ε hε hsmall
  let A := Color r
  let H := Lp A 2 (volume : Measure Tor4)
  let physRead (z : Tor4) : E4 := WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let lattice (n : Fin 4 → ℤ) : E4 := WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ))
  obtain ⟨V, hV, hxV, hVcomp, hVU, hError, hOnK⟩ :=
    OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers.actual_normalized_chart_supplies_the_same_periodic_primal_and_adjoint_multipliers
      r U x₀ hU hx₀ hUbox g lower zero hg hpos hcenter hlower hzero ε hε hsmall
  obtain ⟨J, D, T, _, _, _, hJ, hD, hT, _, hJT, _, _⟩ :=
    OriginalASDScalarBodyPeriodicInversePreservesActualRealCoefficientJets.periodic_scalar_H2_inverse_and_jets_act_on_the_same_real_coefficient_L2 r
  have hsmall' : 16 * ε < 1 := by linarith
  run_tac liftM (recordBoundary "SAME_NORMALIZED_CHART_AND_REAL_FOURIER_JETS")
  refine ⟨V, hV, hxV, hVcomp, hVU, hError, ?_⟩
  intro K hK hKV
  have hKbox := hKV.trans (subset_closure.trans (hVU.trans hUbox))
  obtain ⟨θ, hθ, hθc, hθV, hθ01, hθK, a, b, c, ha, hb, hc, hper, haε, hbc,
    hcell, hPphys, Au, Bu, Bs, Cu, Cs, hAu, hAuRead, hBuRead, hBsRead, hCuRead, hCsRead⟩ :=
    hOnK K hK hKV
  obtain ⟨lambda, Rp, Rs, hLambda, _, _, _, _, _, _, hCutSolve⟩ :=
    OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph.actual_periodic_weak_cutoff_enters_the_same_positive_shift_maximal_graph
      r J D T hJ hD hT hJT a b c ε hε.le hsmall' haε ha hb hc hper
      Au Bu Bs Cu Cs hAuRead hBuRead hBsRead hCuRead hCsRead
  obtain ⟨ret, hRetRead, hRetTests⟩ :=
    OriginalASDCompactPhysicalWeakJetsEnterTheSamePeriodicHaarProblem.compact_physical_Pstar_and_first_weak_jets_transfer_to_same_periodic_Haar
      r K hK hKbox
  run_tac liftM (recordBoundary "SAME_MULTIPLIERS_PERIODIC_SOLVER_AND_PHYSICAL_RETURN")
  refine ⟨θ, hθ, hθc, hθV, hθ01, hθK, a, b, c, ha, hb, hc, hper, haε, hbc,
    hcell, hPphys, Au, Bu, Bs, Cu, Cs, hAu, hAuRead, hBuRead, hBsRead, hCuRead, hCsRead,
    J, D, T, hJ, hD, hT, ?_⟩
  intro O chi hO hOK hChi hChiK hChiO
  let HK := Lp A 2 ((volume : Measure E4).restrict K)
  let W : Set E4 := {x | ∃ n : Fin 4 → ℤ, x + lattice n ∈ O}
  have hObox := hOK.trans hKbox
  obtain ⟨_, _, hInCell, hForward, _⟩ :=
    OriginalASDPhysicalCellTestsMatchTheActualPeriodicWeakTests.actual_compact_cell_and_periodic_tests_agree_near_the_same_physical_read
      ℝ O hO hObox
  obtain ⟨chiPer, hChiPer, hChiPeriodic, hChiW, O', hO', hInO', hEq⟩ :=
    hForward chi hChi hChiK hChiO
  have hJets (z : Tor4) := cut_jets_from_cell_germ
    (hEq.eventuallyEq_of_mem (hO'.mem_nhds (hInO' (hInCell z))))
  have hValue (z : Tor4) := (hJets z).1
  have hFirst (z : Tor4) := (hJets z).2.1
  simp only [part] at hFirst
  let m (i j : Fin 4) (x : E4) := a i j x - (if i = j then 1 else 0)
  let cutZero (v : E4 → ℝ) (x : E4) : A →L[ℝ] A :=
    ((∑ i : Fin 4, ∑ j : Fin 4, m i j x * part i (part j v) x) • ContinuousLinearMap.id ℝ A) +
      ∑ i : Fin 4, part i v x • b i x
  have hZeroRead (z : Tor4) : cutZero chiPer (physRead z) = cutZero chi (physRead z) := by
    let x := physRead z
    have hSecondSum :
        (∑ i : Fin 4, ∑ j : Fin 4, m i j x * part i (part j chiPer) x) =
          ∑ i : Fin 4, ∑ j : Fin 4, m i j x * part i (part j chi) x :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        congrArg (fun t : ℝ => m i j x * t) ((hJets z).2.2 i j)))
    have hFirstSum : (∑ i : Fin 4, part i chiPer x • b i x) =
        ∑ i : Fin 4, part i chi x • b i x :=
      Finset.sum_congr rfl (fun i _ =>
        congrArg (fun t : ℝ => t • b i x) ((hJets z).2.1 i))
    change cutZero chiPer x = cutZero chi x
    simp only [cutZero, hSecondSum, hFirstSum]
  obtain ⟨Mchi, K0, K1, SolvePer, hMchi, hK0, hK1, _, hSolvePer⟩ :=
    hCutSolve W chiPer hChiPer hChiPeriodic hChiW
  let retJet : (Fin 4 → HK) →L[ℝ] (Fin 4 → H) :=
    ContinuousLinearMap.pi fun i => ret.comp (ContinuousLinearMap.proj i)
  let Solve : (HK × (HK × (Fin 4 → HK))) →L[ℝ] H :=
    SolvePer.comp (ret.prodMap (ret.prodMap retJet))
  run_tac liftM (recordBoundary "SAME_COMPACT_CUTOFF_COMMITATOR_VALUES")
  refine ⟨ret, Mchi, K0, K1, Solve, hRetRead, ?_, ?_, ?_, lambda, hLambda, ?_⟩
  · intro f
    filter_upwards [hMchi f] with z hz
    rw [← hValue z]
    exact hz
  · intro f
    filter_upwards [hK0 f] with z hz
    change K0 f z = cutZero chi (physRead z) (f z)
    have hz' : K0 f z = cutZero chiPer (physRead z) (f z) := hz
    exact hz'.trans (congrArg (fun L : A →L[ℝ] A => L (f z)) (hZeroRead z))
  · intro f j
    filter_upwards [hK1 f j] with z hz
    simpa only [hFirst z] using hz
  · intro rho hRho hRhoPos Q hQcont hQtest u g₀ du hu hg₀ hPhys hFirstWeak
    obtain ⟨_, hWeakEquiv, _⟩ :=
      OriginalASDScalarPhysicalVolumeAdjointTransfersToTheSameFlatChart.the_same_positive_physical_volume_weak_test_is_the_actual_flat_adjoint_test
        r a b c ha hb hc hper O rho hO hObox hRho hRhoPos Q hQcont hQtest
    have hFlat := (hWeakEquiv (fun x => u x) (fun x => g₀ x) hu hg₀).mp hPhys
    obtain ⟨hHaarEq, hHaarFirst⟩ :=
      hRetTests O hO hOK a b c ha hb hc u g₀ du hFlat hFirstWeak
    exact hSolvePer (ret u) (ret g₀) (fun i => ret (du i))
      (fun v hv hp hs => hHaarEq v ⟨hv, hp, hs⟩)
      (fun i v hv hp hs => hHaarFirst i v ⟨hv, hp, hs⟩)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPhysicalWeakBodyHasItsActualLocalizedPeriodicH2Solution
