import KnotHolonomy.ProofExecution20261113.OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1172:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem diagonal_contraction {C : Type} [AddCommGroup C] [Module ℝ C]
    (a : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → Fin 4 → C) :
    (∑ i : Fin 4, ∑ j : Fin 4, (a i j - (if i = j then 1 else 0)) • w i j) =
      -(∑ i : Fin 4, w i i) + ∑ i : Fin 4, ∑ j : Fin 4, a i j • w i j := by
  classical
  have hd (i : Fin 4) : (∑ j : Fin 4, (if i = j then (1 : ℝ) else 0) • w i j) = w i i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [sub_smul, Finset.sum_sub_distrib, hd]
  abel

private theorem haar_inner_read {A C : Type} [MeasurableSpace A] (μ : Measure A)
    [NormedAddCommGroup C] [InnerProductSpace ℝ C] (u h : Lp C 2 μ) (v : A → C)
    (hv : (fun z => h z) =ᵐ[μ] v) :
    inner ℝ u h = ∫ z, inner ℝ (u z) (v z) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (hv.mono fun z hz => congrArg (inner ℝ (u z)) hz)

private def solveTriple {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Rp M K0 : H →L[ℝ] H) (K1 : Fin 4 → H →L[ℝ] H) (shift : ℝ) :
    (H × (H × (Fin 4 → H))) →L[ℝ] H :=
  let u := ContinuousLinearMap.fst ℝ H (H × (Fin 4 → H))
  let rest := ContinuousLinearMap.snd ℝ H (H × (Fin 4 → H))
  let g := (ContinuousLinearMap.fst ℝ H (Fin 4 → H)).comp rest
  let du := (ContinuousLinearMap.snd ℝ H (Fin 4 → H)).comp rest
  Rp.comp ((M.comp g + K0.comp u + ∑ j : Fin 4, (K1 j).comp ((ContinuousLinearMap.proj j).comp du)) +
    shift • M.comp u)

private theorem solveTriple_value {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Rp M K0 : H →L[ℝ] H) (K1 : Fin 4 → H →L[ℝ] H) (shift : ℝ)
    (u g : H) (du : Fin 4 → H) :
    solveTriple Rp M K0 K1 shift (u,g,du) = Rp ((M g + K0 u + ∑ j, K1 j (du j)) + shift • M u) := by
  simp only [solveTriple, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, add_apply, sum_apply, smul_apply]

run_cmd recordBoundary "ACTUAL_DIAGONAL_AND_HAAR_PAIRING_AND_TRIPLE_MAP"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem actual_periodic_weak_cutoff_enters_the_same_positive_shift_maximal_graph :
∀ r : ℕ,
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let A := UnitAddTorus (Fin 4);
  let μ := (volume : Measure A);
  let H := Lp C 2 μ;
  let LC := Lp ℂ 2 μ;
  let F : HilbertBasis (Fin 4 → ℤ) ℂ LC := UnitAddTorus.mFourierBasis;
  let coeff := fun s : Fin r =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) s)).compLpL 2 μ;
  let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let physRead := fun z : A => (WithLp.toLp 2
    (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : E);
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let EndC := C →L[ℝ] C;
  let IC := ContinuousLinearMap.id ℝ C;
  let IH := ContinuousLinearMap.id ℝ H;
  ∀ (J : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
    (∀ (f : H) s k, F.repr (coeff s (J f)) k = ((q k : ℂ)⁻¹) * F.repr (coeff s f) k) →
    (∀ (f : H) s i k,
      F.repr (coeff s (D i f)) k = (Complex.I * (k i : ℂ)) * F.repr (coeff s (J f)) k) →
    (∀ (f : H) s i j k, F.repr (coeff s (T i j f)) k =
      (Complex.I * (k i : ℂ)) * (Complex.I * (k j : ℂ)) * F.repr (coeff s (J f)) k) →
    J - (∑ i : Fin 4, T i i) = IH →
    ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndC) (c : E → EndC) (ε : ℝ),
      0 ≤ ε → 16 * ε < 1 → (∀ i j x, |a i j x| ≤ ε) →
      (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
      (∀ (n : Fin 4 → ℤ) x, (∀ i j, a i j (x+lattice n) = a i j x) ∧
        (∀ i, b i (x+lattice n) = b i x) ∧ c (x+lattice n) = c x) →
      let bstar := fun (j : Fin 4) (x : E) =>
        ((∑ i : Fin 4, (fderiv ℝ (a i j) x (dir i) + fderiv ℝ (a j i) x (dir i))) • IC) -
          (b j x).adjoint;
      let cstar := fun x : E =>
        ((∑ i : Fin 4, ∑ j : Fin 4, fderiv ℝ (fun y => fderiv ℝ (a i j) y (dir j)) x (dir i)) • IC) -
          (∑ i : Fin 4, (fderiv ℝ (b i) x (dir i)).adjoint) + (c x).adjoint;
      let Pphys := fun (B : Fin 4 → E → EndC) (Z : E → EndC) (u : E → C) (x : E) =>
        -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ u y (dir i)) x (dir i)) +
        (∑ i : Fin 4, ∑ j : Fin 4,
          (a i j x) • fderiv ℝ (fun y => fderiv ℝ u y (dir j)) x (dir i)) +
        (∑ i : Fin 4, B i x (fderiv ℝ u x (dir i))) + Z x (u x);
      ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu Bs : Fin 4 → H →L[ℝ] H) (Cu Cs : H →L[ℝ] H),
        (∀ (f : H) i j, (fun z : A => Au i j f z) =ᵐ[μ] fun z => a i j (physRead z) • f z) →
        (∀ (f : H) i, (fun z : A => Bu i f z) =ᵐ[μ] fun z => b i (physRead z) (f z)) →
        (∀ (f : H) i, (fun z : A => Bs i f z) =ᵐ[μ] fun z => bstar i (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cu f z) =ᵐ[μ] fun z => c (physRead z) (f z)) →
        (∀ f : H, (fun z : A => Cs f z) =ᵐ[μ] fun z => cstar (physRead z) (f z)) →
        let Pnorm := fun (B : Fin 4 → H →L[ℝ] H) (Z : H →L[ℝ] H) =>
          (-(∑ i : Fin 4, T i i)) + (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
          (∑ i : Fin 4, (B i).comp (D i)) + Z.comp J;
        let P := Pnorm Bu Cu;
        let Ps := Pnorm Bs Cs;
        ∃ (lambda : ℝ) (Rp Rs : H →L[ℝ] H),
          1 ≤ lambda ∧ let Pp := P + lambda • J; let Psp := Ps + lambda • J;
          Rp.comp Pp = IH ∧ Pp.comp Rp = IH ∧ Rs.comp Psp = IH ∧ Psp.comp Rs = IH ∧
          ‖Rp‖ ≤ 2 / (1 - 16 * ε) ∧ ‖Rs‖ ≤ 2 / (1 - 16 * ε) ∧
          let delta := fun {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
            (i : Fin 4) (v : E → F₀) x => fderiv ℝ v x (dir i);
          let m := fun i j x => a i j x - (if i = j then 1 else 0);
          ∀ (W : Set E) (chi : E → ℝ), ContDiff ℝ ∞ chi →
            (∀ (n : Fin 4 → ℤ) x, chi (x+lattice n) = chi x) → tsupport chi ⊆ W →
            let c0 := fun x => ((∑ i : Fin 4, ∑ j : Fin 4, m i j x * delta i (delta j chi) x) • IC) +
              ∑ i : Fin 4, (delta i chi x) • b i x;
            let c1 := fun (j : Fin 4) x => ∑ i : Fin 4, (m i j x + m j i x) * delta i chi x;
            ∃ (Mchi K0 : H →L[ℝ] H) (K1 : Fin 4 → H →L[ℝ] H)
                (Solve : (H × (H × (Fin 4 → H))) →L[ℝ] H),
              (∀ f : H, (fun z : A => Mchi f z) =ᵐ[μ] fun z => chi (physRead z) • f z) ∧
              (∀ f : H, (fun z : A => K0 f z) =ᵐ[μ] fun z => c0 (physRead z) (f z)) ∧
              (∀ (f : H) j, (fun z : A => K1 j f z) =ᵐ[μ] fun z => c1 j (physRead z) • f z) ∧
              let source := fun (u g : H) (du : Fin 4 → H) => Mchi g + K0 u + ∑ j : Fin 4, K1 j (du j);
              (∀ (u g : H) (du : Fin 4 → H),
                Solve (u,g,du) = Rp (source u g du + lambda • Mchi u)) ∧
              ∀ (u g : H) (du : Fin 4 → H),
                (∀ v : E → C, ContDiff ℝ ∞ v →
                  (∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x) → tsupport v ⊆ W →
                  (∫ z : A, inner ℝ (u z) (Pphys bstar cstar v (physRead z)) ∂μ) =
                    ∫ z : A, inner ℝ (g z) (v (physRead z)) ∂μ) →
                (∀ (j : Fin 4) (v : E → C), ContDiff ℝ ∞ v →
                  (∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x) → tsupport v ⊆ W →
                  (∫ z : A, inner ℝ (du j z) (v (physRead z)) ∂μ) =
                    -(∫ z : A, inner ℝ (u z) (delta j v (physRead z)) ∂μ)) →
                let f := Solve (u,g,du);
                let gu := source u g du;
                J f = Mchi u ∧ P f = gu ∧
                ‖f‖ ≤ (2 / (1 - 16 * ε)) * (‖gu‖ + lambda * ‖Mchi u‖) := by
  intro r E C A μ H LC F coeff q period lattice physRead dir EndC IC IH J D T hJ hD hT hFlat
    a b c ε hε hSmall hAbound ha hb hc hPeriodic bstar cstar Pphys Au Bu Bs Cu Cs
    hAu hBu hBs hCu hCs Pnorm P Ps
  obtain ⟨shift, Rp, Rs, hshift, hRpP, hPRp, hRsP, hPRs, hRp, hRs, hMax⟩ :=
    OriginalASDScalarActualPeriodicAdjointTestsIdentifyItsMaximalH2Graph.the_actual_periodic_weak_adjoint_graph_is_the_same_strong_H2_graph
      r J D T hJ hD hT hFlat a b c ε hε hSmall hAbound ha hb hc hPeriodic
      Au Bu Bs Cu Cs hAu hBu hBs hCu hCs
  refine ⟨shift, Rp, Rs, hshift, ?_⟩
  intro Pp Psp
  refine ⟨hRpP, hPRp, hRsP, hPRs, hRp, hRs, ?_⟩
  run_tac liftM (recordBoundary "SAME_POSITIVE_SHIFT_AND_PERIODIC_GRAPH_INVERSES")
  intro delta m W chi hChi hChiPer hSupp c0 c1
  obtain ⟨Mchi, K0, K1, hMchi, hK0, hK1, hCut⟩ :=
    OriginalASDScalarPhysicalWeakCutoffHasItsActualFirstJetCommutator.the_same_local_scalar_weak_graph_cutoff_has_its_exact_physical_value_and_source
      r a b c ha hb hc hPeriodic W chi hChi hChiPer hSupp
  let adjTest (v : E → C) (x : E) : C :=
    (∑ i : Fin 4, ∑ j : Fin 4, m i j x • delta i (delta j v) x) +
    (∑ i : Fin 4, bstar i x (delta i v x)) + cstar x (v x)
  have hAdjTest (v : E → C) (x : E) : adjTest v x = Pphys bstar cstar v x := by
    have hprincipal := diagonal_contraction (fun i j => a i j x) (fun i j => delta i (delta j v) x)
    change (∑ i : Fin 4, ∑ j : Fin 4, (a i j x - (if i = j then 1 else 0)) • delta i (delta j v) x) +
        (∑ i : Fin 4, bstar i x (delta i v x)) + cstar x (v x) =
      (-(∑ i : Fin 4, delta i (delta i v) x) +
        (∑ i : Fin 4, ∑ j : Fin 4, a i j x • delta i (delta j v) x)) +
        (∑ i : Fin 4, bstar i x (delta i v x)) + cstar x (v x)
    rw [hprincipal]
  run_tac liftM (recordBoundary "SAME_PHYSICAL_FORMAL_ADJOINT_AND_CUTOFF_SOURCE")
  let Solve := solveTriple Rp Mchi K0 K1 shift
  refine ⟨Mchi, K0, K1, Solve, hMchi, hK0, hK1, ?_⟩
  intro source
  have hSolve (u g : H) (du : Fin 4 → H) : Solve (u,g,du) = Rp (source u g du + shift • Mchi u) :=
    solveTriple_value Rp Mchi K0 K1 shift u g du
  refine ⟨hSolve, ?_⟩
  intro u g du hLocal hDer f gu
  have hLocalAdj (v : E → C) (hv : ContDiff ℝ ∞ v)
      (hvPer : ∀ (n : Fin 4 → ℤ) x, v (x+lattice n) = v x) (hvSupp : tsupport v ⊆ W) :
      (∫ z : A, inner ℝ (u z) (adjTest v (physRead z)) ∂μ) =
        ∫ z : A, inner ℝ (g z) (v (physRead z)) ∂μ := by
    simpa only [hAdjTest] using hLocal v hv hvPer hvSupp
  have hGlobal := hCut u g du hLocalAdj hDer
  have hWeak : ∀ phi : E → C, ContDiff ℝ ∞ phi →
      (∀ (n : Fin 4 → ℤ) x, phi (x+lattice n) = phi x) → ∀ v h : H,
        (fun z : A => v z) =ᵐ[μ] (fun z => phi (physRead z)) →
        (fun z : A => h z) =ᵐ[μ] (fun z => Pphys bstar cstar phi (physRead z)) →
        inner ℝ (Mchi u) h = inner ℝ gu v := by
    intro phi hphi hphiPer v h hv hh
    rw [haar_inner_read μ (Mchi u) h _ hh, haar_inner_read μ gu v _ hv]
    have hPhysical : (∫ z : A, inner ℝ (Mchi u z) (adjTest phi (physRead z)) ∂μ) =
        ∫ z : A, inner ℝ (gu z) (phi (physRead z)) ∂μ := hGlobal phi hphi hphiPer
    simpa only [hAdjTest] using hPhysical
  have hValue : f = Rp (gu + shift • Mchi u) := hSolve u g du
  rw [hValue]
  exact (hMax (Mchi u) gu).mp hWeak

run_cmd recordBoundary "SAME_LOCALIZED_WEAK_SOURCE_ENTERS_PERIODIC_GRAPH"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameLocalizedWeakSourceEntersThePeriodicStrongGraph
