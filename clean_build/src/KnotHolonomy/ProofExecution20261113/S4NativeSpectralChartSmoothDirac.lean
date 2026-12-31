import KnotHolonomy.ProofExecution20261113.S4SameNativeSpectralWeightedChartEquations
import KnotHolonomy.ProofExecution20261113.S4NativePairedWeightedSpectralCoordinateNorm
import KnotHolonomy.ProofExecution20261113.S4NativeChartSpectralRepresentativeExactReadback
import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedChartDirac

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal


private def b625Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B625:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_84da3d6061d3_B625_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B625" then
    IO.FS.withFile "B625_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b625Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4NativeSpectralChartSmoothDirac
universe u

open scoped FourierTransform

private abbrev ChartFiber := EuclideanSpace ℂ (Fin 2 × Fin 2)

private abbrev weight (x : E4) : ℝ := conformalFactor x ^ 4

private theorem weight_positive (x : E4) : 0 < weight x :=
  pow_pos (conformalFactor_positive x) 4

private theorem weight_smooth : ContDiff ℝ ∞ weight := by
  have hDenom : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hCF : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hDenom (fun x => (denominator_positive x).ne')
  exact hCF.pow 4

private theorem chart_fderiv_eq_on {U : Set E4} (hU : IsOpen U)
    {f g : E4 → ChartFiber} (h : EqOn f g U) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) U := by
  intro x hx
  have heq : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact h hy
  exact heq.fderiv_eq

private abbrev chartAct (P : Fin 4 → E4 → ChartFiber →L[ℂ] ChartFiber)
    (L : E4 → ChartFiber →L[ℂ] ChartFiber) (f : E4 → ChartFiber) (x : E4) : ChartFiber :=
  (∑ i : Fin 4, P i x (fderiv ℝ f x (basis i))) + L x (f x)

private theorem chart_act_eq_on
    (P : Fin 4 → E4 → ChartFiber →L[ℂ] ChartFiber)
    (L : E4 → ChartFiber →L[ℂ] ChartFiber)
    {U : Set E4} (hU : IsOpen U) {f g : E4 → ChartFiber} (h : EqOn f g U) :
    EqOn (chartAct P L f) (chartAct P L g) U := by
  intro x hx
  change (∑ i : Fin 4, P i x (fderiv ℝ f x (basis i))) + L x (f x) =
    (∑ i : Fin 4, P i x (fderiv ℝ g x (basis i))) + L x (g x)
  rw [chart_fderiv_eq_on hU h hx, h hx]

private theorem chart_words_eq_on {U : Set E4} (hU : IsOpen U)
    {f g : E4 → ChartFiber} (h : EqOn f g U) (word : List (Fin 4)) :
    EqOn (word.foldr (fun i v x => fderiv ℝ v x (basis i)) f)
      (word.foldr (fun i v x => fderiv ℝ v x (basis i)) g) U := by
  induction word with
  | nil => exact h
  | cons i word ih =>
    intro x hx
    exact congrArg (fun T : E4 →L[ℝ] ChartFiber => T (basis i))
      (chart_fderiv_eq_on hU ih hx)

run_cmd b625Boundary "ACTUAL_OPEN_SET_CLASSICAL_WORD_AND_ACTION_CONGRUENCE"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem same_global_smooth_dirac_eigenvectors_have_original_chart_spatial_bounds_and_ordered_square :
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
  ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
    A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
(∀ (s t : (q : S4) → E.Fiber q),
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
    (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
  ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
    mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
      inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
∀ (a b : S4) (c : Bool),
  let Uplus := S4LocalTwistedCharts.plusBase E a b;
  let Uminus := S4LocalTwistedCharts.minusBase E a b;
  let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
  let B := Fin 2 × Fin 2;
  let C := EuclideanSpace ℂ B;
  let p := sphereMap c;
  let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
  let q := fun x : E4 => (conformalFactor x ^ 2)⁻¹;
  let cp := fun (j : B) (y : S4) =>
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
  let cm := fun (j : B) (y : S4) =>
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
  let coordP := fun (y : S4) (z : TwistedPlus E y) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (cp j y) z) : C);
  let coordM := fun (y : S4) (z : TwistedMinus E y) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (cm j y) z) : C);
  let Dplus := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let Dminus := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let γP := fun (i : Fin 4) (j : B) (x : E4) => coordP (p x) (Dplus (cp j) (p x) (Y i x));
  let γM := fun (i : Fin 4) (j : B) (x : E4) => coordM (p x) (Dminus (cm j) (p x) (Y i x));
  ∀ x₀ : E4, x₀ ∈ O →
  ∃ (P Q : Fin 4 → E4 → C →L[ℂ] C) (L N : E4 → C →L[ℂ] C),
    (∀ (i : Fin 4) (x : E4) (v : C),
      P i x v = ∑ j : B, v j • coordM (p x)
        (S4TwistedClifford.twistedCliffordPlus E (p x) (q x • Y i x) (cp j (p x)))) ∧
    (∀ (i : Fin 4) (x : E4) (v : C),
      Q i x v = ∑ j : B, v j • coordP (p x)
        (S4TwistedClifford.twistedCliffordMinus E (p x) (q x • Y i x) (cm j (p x)))) ∧
    (∀ (x : E4) (v : C), L x v = ∑ i : Fin 4, P i x (∑ j : B, v j • γP i j x)) ∧
    (∀ (x : E4) (v : C), N x v = ∑ i : Fin 4, Q i x (∑ j : B, v j • γM i j x)) ∧
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall x₀ r ⊆ O ∧
      let F := fun (ψ : E4 → C) (x : E4) =>
        (∑ i : Fin 4, P i x (fderiv ℝ ψ x (basis i))) + L x (ψ x);
      let R := fun (η : E4 → C) (x : E4) =>
        (∑ i : Fin 4, Q i x (fderiv ℝ η x (basis i))) + N x (η x);
      let W := fun (a : List (Fin 4)) (f : E4 → C) =>
        a.foldr (fun i g x => fderiv ℝ g x (basis i)) f;
      let ν := S4RoundVolume.roundVolume;
      let VP := TwistedPlus E;
      let VM := TwistedMinus E;
      let RP := RoundL2Raw VP;
      let RM := RoundL2Raw VM;
      let sP := roundL2SectionSetoid VP;
      let sM := roundL2SectionSetoid VM;
      let SP := Quotient sP;
      let SM := Quotient sM;
      let qp := Quotient.mk sP;
      let qm := Quotient.mk sM;
      let WeakP := fun (s : RP) (t : RM) =>
        ∀ η : (y : S4) → VM y,
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (η y)) →
          Integrable (fun y : S4 => inner ℂ (η y) (t.1 y)) ν ∧
          Integrable (fun y : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η y) (s.1 y)) ν ∧
          (∫ y : S4, inner ℂ (η y) (t.1 y) ∂ν) =
            ∫ y : S4, inner ℂ (S4TwistedDirac.diracMinus E A η y) (s.1 y) ∂ν;
      let WeakM := fun (s : RM) (t : RP) =>
        ∀ η : (y : S4) → VP y,
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun y : S4 => Bundle.TotalSpace.mk' TensorModel y (η y)) →
          Integrable (fun y : S4 => inner ℂ (η y) (t.1 y)) ν ∧
          Integrable (fun y : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η y) (s.1 y)) ν ∧
          (∫ y : S4, inner ℂ (η y) (t.1 y) ∂ν) =
            ∫ y : S4, inner ℂ (S4TwistedDirac.diracPlus E A η y) (s.1 y) ∂ν;
      let MaxP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM), x = (qp s,qm t) ∧ WeakP s t};
      let MaxM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP), x = (qm s,qp t) ∧ WeakM s t};
      ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
        letI : NormedAddCommGroup SP := gSP;
        letI : NormedAddCommGroup SM := gSM;
        letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
        letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
        ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
          letI : InnerProductSpace ℂ SP := iSP;
          letI : InnerProductSpace ℂ SM := iSM;
          let H := WithLp 2 (SP × SM);
          ∀ (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP) (D : H →ₗ.[ℂ] H),
            MaxP = (TP.graph : Set (SP × SM)) →
            MaxM = (TM.graph : Set (SM × SP)) →
            (∀ x y : H, (x,y) ∈ D.graph ↔
              ((WithLp.ofLp x).1,(WithLp.ofLp y).2) ∈ TP.graph ∧
              ((WithLp.ofLp x).2,(WithLp.ofLp y).1) ∈ TM.graph) →
            (∀ (a : ℂ) (s : RP), ∃ r : RP, qp r = a • qp s ∧ ∀ᵐ y ∂ν, r.1 y = a • s.1 y) →
            (∀ (a : ℂ) (s : RM), ∃ r : RM, qm r = a • qm s ∧ ∀ᵐ y ∂ν, r.1 y = a • s.1 y) →
            (∀ s : RP, ‖qp s‖ ^ 2 = ∫ y : S4, ‖s.1 y‖ ^ 2 ∂ν) →
            (∀ t : RM, ‖qm t‖ ^ 2 = ∫ y : S4, ‖t.1 y‖ ^ 2 ∂ν) →

            ∀ k : ℕ, ∃ (C₀ : ℝ) (m : ℕ), 0 ≤ C₀ ∧
              ∀ (lam : ℝ) (s : RP) (t : RM),
                let v : H := WithLp.toLp 2 (qp s,qm t);
                (v,(lam : ℂ) • v) ∈ D.graph →
                ∀ (σP : (y : S4) → VP y) (σM : (y : S4) → VM y),
                  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                    (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σP y)) →
                  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                    (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σM y)) →
                  (∀ᵐ y ∂ν, σP y = s.1 y) → (∀ᵐ y ∂ν, σM y = t.1 y) →
                  let xp := fun x : E4 => coordP (p x) (σP (p x));
                  let xm := fun x : E4 => coordM (p x) (σM (p x));
                  let U := Metric.ball x₀ r;
                  ContDiffOn ℝ ∞ xp U ∧ ContDiffOn ℝ ∞ xm U ∧
                  (∀ x ∈ U, F xp x = (lam : ℂ) • xm x ∧ R xm x = (lam : ℂ) • xp x) ∧
                  (∀ x ∈ U, R (F xp) x = ((lam ^ 2 : ℝ) : ℂ) • xp x ∧
                    F (R xm) x = ((lam ^ 2 : ℝ) : ℂ) • xm x) ∧
                  ∀ (word : List (Fin 4)), word.length ≤ k → ∀ x ∈ U,
                    ‖W word xp x‖ ≤ (C₀ * (1 + |lam|) ^ m) * ‖v‖ ∧
                    ‖W word xm x‖ ≤ (C₀ * (1 + |lam|) ^ m) * ‖v‖
 := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian a b c Uplus Uminus O B C p Y q cp cm coordP coordM
    Dplus Dminus γP γM x₀ hx₀
  obtain ⟨P, Q, L, N, hP, hQ, hL, hN, hPrincipal, hLower, hSymbol, hChartP, hChartM, hGreen,
      hSpec⟩ :=
    S4SameNativeSpectralWeightedChartEquations.same_native_closed_dirac_eigen_graph_gives_both_weighted_chart_equations
      E A hA hC hHermitian a b c
  run_tac do liftM (b625Boundary "ACTUAL_ORIGINAL_NATIVE_WEAK_CHART")
  have hOpenP : IsOpen Uplus :=
    (S4LocalTwistedCharts.plusChart a).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E b).open_baseSet
  have hOpenM : IsOpen Uminus :=
    (S4LocalTwistedCharts.minusChart a).open_baseSet.inter
      (S4LocalTwistedCharts.fundamentalChart E b).open_baseSet
  have hO : IsOpen O := (hOpenP.inter hOpenM).preimage (sphereMap_smooth c 0).continuous
  let principal (ch : Bool) : Fin 4 → E4 → C →L[ℂ] C := if ch then Q else P
  let lower (ch : Bool) : E4 → C →L[ℂ] C := if ch then N else L
  have hPairedPrincipal (ch : Bool) (i : Fin 4) : ContDiffOn ℝ ∞ (principal ch i) O := by
    cases ch
    · exact (hPrincipal i).1
    · exact (hPrincipal i).2
  have hPairedLower (ch : Bool) : ContDiffOn ℝ ∞ (lower ch) O := by
    cases ch
    · exact hLower.1
    · exact hLower.2
  let ell := q x₀
  have hEll : 0 < ell := inv_pos.mpr (pow_pos (conformalFactor_positive x₀) 2)
  have hElliptic (ch : Bool) (ξ : E4) (z : C) :
      ell * (∑ i : Fin 4, (ξ i) ^ 2) * ‖z‖ ^ 2 ≤
        ‖∑ i : Fin 4, ξ i • principal ch i x₀ z‖ ^ 2 := by
    cases ch
    · exact (hSymbol x₀ hx₀ ξ z).1.ge
    · exact (hSymbol x₀ hx₀ ξ z).2.ge
  obtain ⟨r, chi, hr, hBall, _, _, hChiSupport, _, hOrders⟩ :=
    FourCoordinatePairedWeightedChartDirac.original_paired_weighted_spectral_representatives_have_all_order_bounds_and_satisfy_the_chart_dirac_square
      O x₀ hO hx₀ principal lower hPairedPrincipal hPairedLower ell hEll hElliptic
      weight weight_smooth weight_positive
      (fun ψ η hψ hη => hGreen ψ η hψ.1 hψ.2.1 hψ.2.2 hη.1 hη.2.1 hη.2.2)
  run_tac do liftM (b625Boundary "ACTUAL_SAME_CUTOFF_BEFORE_ALL_ORDERS_AND_FIELDS")
  have hBallO : Metric.ball x₀ r ⊆ O := Metric.ball_subset_closedBall.trans hBall
  have hSubsetP : O ⊆ p ⁻¹' Uplus := fun _ hx => hx.1
  have hSubsetM : O ⊆ p ⁻¹' Uminus := fun _ hx => hx.2
  refine ⟨P, Q, L, N, hP, hQ, hL, hN, r, hr, hBall, ?_⟩
  intro F R W ν VP VM RP RM sP sM SP SM qp qm WeakP WeakM MaxP MaxM gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H TP TM D hMaxP hMaxM hSplit hScalarP hScalarM hNormP hNormM k
  obtain ⟨m, C₀, hC₀, hPair⟩ := hOrders k
  refine ⟨C₀, m, hC₀, ?_⟩
  intro lam s t v hv
  obtain ⟨hLocal, hWeakP, hWeakM⟩ :=
    hSpec gSP gSM iSP iSM TP TM D hMaxP hMaxM hSplit hScalarP hScalarM lam s t hv
  let up : E4 → C := fun x => coordP (p x) (s.1 (p x))
  let um : E4 → C := fun x => coordM (p x) (t.1 (p x))
  let fields (ch : Bool) : E4 → C := if ch then um else up
  let μw := (volume : Measure E4).withDensity (fun x : E4 => ENNReal.ofReal (weight x))
  have hMeasured (ch : Bool) : ∃ h : MemLp (fields ch) 2 (μw.restrict O),
      ‖h.toLp (fields ch)‖ ≤ ‖v‖ := by
    cases ch
    · obtain ⟨h, hSq⟩ :=
        (S4NativePairedWeightedSpectralCoordinateNorm.native_plus_weighted_chart_coordinate_norm_le_original_round_norm
          E s a b c).2
      have hle : ‖h.toLp up‖ ≤ ‖qp s‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hSq.trans_eq (hNormP s).symm)
      exact ⟨h, hle.trans (WithLp.norm_fst_le SP v)⟩
    · obtain ⟨h, hSq⟩ :=
        (S4NativePairedWeightedSpectralCoordinateNorm.native_minus_weighted_chart_coordinate_norm_le_original_round_norm
          E t a b c).2
      have hle : ‖h.toLp um‖ ≤ ‖qm t‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hSq.trans_eq (hNormM t).symm)
      exact ⟨h, hle.trans (WithLp.norm_snd_le SP v)⟩
  have hRepresentatives :=
    hPair lam ‖v‖ fields (norm_nonneg _) (by
      intro ch K hK hKO
      cases ch
      · exact (hLocal K hK hKO).1
      · exact (hLocal K hK hKO).2) hMeasured (by
      intro ch η hη
      cases ch
      · exact hWeakP η hη.1 hη.2.1 hη.2.2
      · exact hWeakM η hη.1 hη.2.1 hη.2.2)
  obtain ⟨hSmoothP, hCompactP, hSupportP, hAeP, hFirstP, hSquareP, hBoundP⟩ :=
    hRepresentatives false
  obtain ⟨hSmoothM, hCompactM, hSupportM, hAeM, hFirstM, hSquareM, hBoundM⟩ :=
    hRepresentatives true
  let fv (ch : Bool) : E4 → C := 𝓕⁻ (𝓕 (fun x : E4 => chi x • fields ch x))
  obtain ⟨_, hReadP⟩ :=
    S4NativeChartSpectralRepresentativeExactReadback.twistedPlus_same_spectral_chart_representative_glues_and_reads_back
      E a b c s x₀ r (fv false) hr (hBallO.trans hSubsetP) hSmoothP hCompactP
      (hSupportP.trans (hChiSupport.trans hSubsetP)) hAeP
  obtain ⟨_, hReadM⟩ :=
    S4NativeChartSpectralRepresentativeExactReadback.twistedMinus_same_spectral_chart_representative_glues_and_reads_back
      E a b c t x₀ r (fv true) hr (hBallO.trans hSubsetM) hSmoothM hCompactM
      (hSupportM.trans (hChiSupport.trans hSubsetM)) hAeM
  run_tac do liftM (b625Boundary "ACTUAL_B598_SAME_SMOOTH_SECTION_COORDINATE_READBACK")
  intro σP σM hσP hσM hσAeP hσAeM xp xm U
  have hEqP : EqOn xp (fv false) U := fun x hx => (hReadP σP hσP hσAeP x hx).1
  have hEqM : EqOn xm (fv true) U := fun x hx => (hReadM σM hσM hσAeM x hx).1
  have hOpenU : IsOpen U := Metric.isOpen_ball
  have hFp : EqOn (F xp) (F (fv false)) U := chart_act_eq_on P L hOpenU hEqP
  have hRm : EqOn (R xm) (R (fv true)) U := chart_act_eq_on Q N hOpenU hEqM
  have hRFp : EqOn (R (F xp)) (R (F (fv false))) U := chart_act_eq_on Q N hOpenU hFp
  have hFRm : EqOn (F (R xm)) (F (R (fv true))) U := chart_act_eq_on P L hOpenU hRm
  refine ⟨(hChartP σP hσP.contMDiffOn).1.mono hBallO,
    (hChartM σM hσM.contMDiffOn).1.mono hBallO, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · calc
        F xp x = F (fv false) x := hFp hx
        _ = (lam : ℂ) • fv true x := hFirstP x hx
        _ = (lam : ℂ) • xm x := congrArg (fun z : C => (lam : ℂ) • z) (hEqM hx).symm
    · calc
        R xm x = R (fv true) x := hRm hx
        _ = (lam : ℂ) • fv false x := hFirstM x hx
        _ = (lam : ℂ) • xp x := congrArg (fun z : C => (lam : ℂ) • z) (hEqP hx).symm
  · intro x hx
    refine ⟨?_, ?_⟩
    · calc
        R (F xp) x = R (F (fv false)) x := hRFp hx
        _ = ((lam ^ 2 : ℝ) : ℂ) • fv false x := hSquareP x hx
        _ = ((lam ^ 2 : ℝ) : ℂ) • xp x :=
          congrArg (fun z : C => ((lam ^ 2 : ℝ) : ℂ) • z) (hEqP hx).symm
    · calc
        F (R xm) x = F (R (fv true)) x := hFRm hx
        _ = ((lam ^ 2 : ℝ) : ℂ) • fv true x := hSquareM x hx
        _ = ((lam ^ 2 : ℝ) : ℂ) • xm x :=
          congrArg (fun z : C => ((lam ^ 2 : ℝ) : ℂ) • z) (hEqM hx).symm
  · intro word hword x hx
    have hWp : W word xp x = W word (fv false) x := chart_words_eq_on hOpenU hEqP word hx
    have hWm : W word xm x = W word (fv true) x := chart_words_eq_on hOpenU hEqM word hx
    rw [hWp, hWm]
    exact ⟨hBoundP word hword x, hBoundM word hword x⟩

run_cmd b625Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSpectralChartSmoothDirac
