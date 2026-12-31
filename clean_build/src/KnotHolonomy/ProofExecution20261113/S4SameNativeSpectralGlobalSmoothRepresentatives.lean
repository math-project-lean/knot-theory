import KnotHolonomy.ProofExecution20261113.S4SameNativeSpectralWeightedChartEquations
import KnotHolonomy.ProofExecution20261113.S4NativeTwistedSmoothRepresentativeGluing
import KnotHolonomy.ProofExecution20261113.S4SquaredPartitionInNativeCoordinateFrames
import KnotHolonomy.ProofExecution20261113.S4NativePairedWeightedSpectralCoordinateNorm
import KnotHolonomy.ProofExecution20261113.FourCoordinatePairedWeightedSpectralSmoothEstimate
import KnotHolonomy.ProofExecution20261113.S4NativeChartSpectralRepresentativeExactReadback
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 70000
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeSpectralGlobalSmoothRepresentatives
universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B599:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_783178931f6d_B599_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B599" then
    IO.FS.withFile "B599_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def originalChart (c : Bool) :
    OpenPartialHomeomorph S4StereographicMetric.S4 S4StereographicMetric.E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem chart_target (c : Bool) : (originalChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem chart_inverse (c : Bool) (x : E4) :
    (originalChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem sphereMap_open (c : Bool) : IsOpenMap (sphereMap c) := by
  intro V hV
  have hSymm : (originalChart c).symm = sphereMap c := funext (chart_inverse c)
  rw [← hSymm]
  apply (originalChart c).isOpen_image_symm_of_subset_target hV
  rw [chart_target]
  exact Set.subset_univ _

private theorem covered_native_coordinate
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (y : S4StereographicMetric.S4) :
    ∃ (a : S4StereographicMetric.S4) (c : Bool) (x : E4),
      sphereMap c x = y ∧
      x ∈ sphereMap c ⁻¹' (S4LocalTwistedCharts.plusBase E a a ∩
        S4LocalTwistedCharts.minusBase E a a) := by
  classical
  obtain ⟨n, a, ψ, _, hSupp, _, hSum, _⟩ :=
    S4SquaredPartitionInNativeCoordinateFrames.exists_native_coordinate_and_unitary_squared_partition E
  obtain ⟨k, hk⟩ : ∃ k : Fin n × Bool, ψ k y ≠ 0 := by
    by_contra h
    push Not at h
    have hz : (∑ k : Fin n × Bool, (ψ k y) ^ 2) = 0 := by simp [h]
    exact one_ne_zero ((hSum y).symm.trans hz)
  have hy : y ∈ tsupport (ψ k) := subset_closure hk
  have hFrame := (hSupp k).1 hy
  obtain ⟨x, hx⟩ := hFrame.2
  refine ⟨a k.1, k.2, x, hx, ?_⟩
  change sphereMap k.2 x ∈
    S4LocalTwistedCharts.plusBase E (a k.1) (a k.1) ∩
      S4LocalTwistedCharts.minusBase E (a k.1) (a k.1)
  rw [hx]
  exact hFrame.1

private abbrev weight (x : E4) : ℝ := conformalFactor x ^ 4

private theorem weight_positive (x : E4) : 0 < weight x :=
  pow_pos (conformalFactor_positive x) 4

private theorem weight_smooth : ContDiff ℝ ∞ weight := by
  have hDenom : ContDiff ℝ ∞ denominator := contDiff_const.add (contDiff_norm_sq ℝ)
  have hCF : ContDiff ℝ ∞ conformalFactor :=
    contDiff_const.div hDenom (fun x => (denominator_positive x).ne')
  exact hCF.pow 4

run_cmd recordBoundary "ORIGINAL_NATIVE_CHART_GEOMETRY_READY"

set_option linter.unusedTactic false in
theorem same_native_closed_dirac_eigen_graph_has_global_smooth_representatives_with_polynomial_norm :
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
      ∃ (C₀ : ℝ) (m : ℕ), 0 ≤ C₀ ∧
        ∀ (lam : ℝ) (s : RP) (t : RM),
          let v : H := WithLp.toLp 2 (qp s,qm t);
          (v,(lam : ℂ) • v) ∈ D.graph →
          ∃ (σP : (y : S4) → VP y) (σM : (y : S4) → VM y),
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σP y)) ∧
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σM y)) ∧
            (∀ᵐ y ∂ν, σP y = s.1 y) ∧ (∀ᵐ y ∂ν, σM y = t.1 y) ∧
            ∀ y : S4,
              ‖σP y‖ ≤ (C₀ * (1 + |lam|) ^ m) * ‖v‖ ∧
              ‖σM y‖ ≤ (C₀ * (1 + |lam|) ^ m) * ‖v‖ := by
  intro S4 E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hHermitian ν VP VM RP RM sP sM SP SM qp qm WeakP WeakM MaxP MaxM gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H TP TM D hMaxP hMaxM hSplit hScalarP hScalarM hNormP hNormM
  classical
  let SmoothP (σ : (y : S4) → VP y) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σ y))
  let SmoothM (σ : (y : S4) → VM y) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σ y))
  let LocalP (s : RP) (V : Set S4) : Prop :=
    ∃ τ : (y : S4) → VP y, SmoothP τ ∧ (∀ᵐ y ∂(ν.restrict V), τ y = s.1 y)
  let LocalM (t : RM) (V : Set S4) : Prop :=
    ∃ τ : (y : S4) → VM y, SmoothM τ ∧ (∀ᵐ y ∂(ν.restrict V), τ y = t.1 y)
  let BoundP (s : RP) (V : Set S4) (R : ℝ) : Prop :=
    ∀ σ : (y : S4) → VP y, SmoothP σ → (∀ᵐ y ∂ν, σ y = s.1 y) →
      ∀ y ∈ V, ‖σ y‖ ≤ R
  let BoundM (t : RM) (V : Set S4) (R : ℝ) : Prop :=
    ∀ σ : (y : S4) → VM y, SmoothM σ → (∀ᵐ y ∂ν, σ y = t.1 y) →
      ∀ y ∈ V, ‖σ y‖ ≤ R
  have hAt (y : S4) :
      ∃ (V : Set S4) (C₀ : ℝ) (m : ℕ), IsOpen V ∧ y ∈ V ∧ 0 ≤ C₀ ∧
        ∀ (lam : ℝ) (s : RP) (t : RM),
          let v : H := WithLp.toLp 2 (qp s, qm t);
          (v, (lam : ℂ) • v) ∈ D.graph →
          LocalP s V ∧ LocalM t V ∧
          BoundP s V ((C₀ * (1 + |lam|) ^ m) * ‖v‖) ∧
          BoundM t V ((C₀ * (1 + |lam|) ^ m) * ‖v‖) := by
    obtain ⟨a, c, x₀, hCenter, hx₀⟩ := covered_native_coordinate E y
    let p := sphereMap c
    let Uplus := S4LocalTwistedCharts.plusBase E a a
    let Uminus := S4LocalTwistedCharts.minusBase E a a
    let O := p ⁻¹' (Uplus ∩ Uminus)
    have hOₚ : IsOpen Uplus :=
      (S4LocalTwistedCharts.plusChart a).open_baseSet.inter
        (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet
    have hOₘ : IsOpen Uminus :=
      (S4LocalTwistedCharts.minusChart a).open_baseSet.inter
        (S4LocalTwistedCharts.fundamentalChart E a).open_baseSet
    have hO : IsOpen O := (hOₚ.inter hOₘ).preimage (sphereMap_smooth c 0).continuous
    obtain ⟨P, Q, L, N, _, _, _, _, hPrincipal, hLower, hSymbol, _, _, hGreen, hSpec⟩ :=
      S4SameNativeSpectralWeightedChartEquations.same_native_closed_dirac_eigen_graph_gives_both_weighted_chart_equations
        E A hA hC hHermitian a a c
    let Coeffs := EuclideanSpace ℂ (Fin 2 × Fin 2)
    let principal (ch : Bool) : Fin 4 → E4 → Coeffs →L[ℂ] Coeffs := if ch then Q else P
    let lower (ch : Bool) : E4 → Coeffs →L[ℂ] Coeffs := if ch then N else L
    have hPairedPrincipal (ch : Bool) (i : Fin 4) : ContDiffOn ℝ ∞ (principal ch i) O := by
      cases ch
      · exact (hPrincipal i).1
      · exact (hPrincipal i).2
    have hPairedLower (ch : Bool) : ContDiffOn ℝ ∞ (lower ch) O := by
      cases ch
      · exact hLower.1
      · exact hLower.2
    let ell : ℝ := (conformalFactor x₀ ^ 2)⁻¹
    have hEll : 0 < ell := inv_pos.mpr (pow_pos (conformalFactor_positive x₀) 2)
    have hFrozenSymbol (ch : Bool) (ξ : E4) (z : Coeffs) :
        ell * (∑ i : Fin 4, (ξ i) ^ 2) * ‖z‖ ^ 2 ≤
          ‖∑ i : Fin 4, ξ i • principal ch i x₀ z‖ ^ 2 := by
      cases ch
      · exact (hSymbol x₀ hx₀ ξ z).1.ge
      · exact (hSymbol x₀ hx₀ ξ z).2.ge
    obtain ⟨r, chi, degree, C₀, hr, hBall, _, _, hChiSupport, _, hC₀, hPair⟩ :=
      FourCoordinatePairedWeightedSpectralSmoothEstimate.original_paired_weighted_spectral_equations_have_quantitative_smooth_chart_representatives
        O x₀ hO hx₀ principal lower hPairedPrincipal hPairedLower ell hEll hFrozenSymbol
        weight weight_smooth weight_positive
        (fun ψ η hψ hη => hGreen ψ η hψ.1 hψ.2.1 hψ.2.2 hη.1 hη.2.1 hη.2.2)
    let V := p '' Metric.ball x₀ r
    have hOpenV : IsOpen V := sphereMap_open c _ Metric.isOpen_ball
    have hyV : y ∈ V := ⟨x₀, Metric.mem_ball_self hr, hCenter⟩
    have hBallO : Metric.ball x₀ r ⊆ O := Metric.ball_subset_closedBall.trans hBall
    refine ⟨V, C₀, degree, hOpenV, hyV, hC₀, ?_⟩
    intro lam s t v hv
    obtain ⟨hLocal, hWeakP, hWeakM⟩ :=
      hSpec gSP gSM iSP iSM TP TM D hMaxP hMaxM hSplit hScalarP hScalarM lam s t hv
    let columnP (j : Fin 2 × Fin 2) (z : S4) : VP z :=
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ z (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E a j.2 z)
    let columnM (j : Fin 2 × Fin 2) (z : S4) : VM z :=
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ z (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E a j.2 z)
    let up (x : E4) : Coeffs := WithLp.toLp 2 (fun j => inner ℂ (columnP j (p x)) (s.1 (p x)))
    let um (x : E4) : Coeffs := WithLp.toLp 2 (fun j => inner ℂ (columnM j (p x)) (t.1 (p x)))
    let fields (ch : Bool) : E4 → Coeffs := if ch then um else up
    let μw := (volume : Measure E4).withDensity (fun x : E4 => ENNReal.ofReal (weight x))
    have hMeasured (ch : Bool) : ∃ h : MemLp (fields ch) 2 (μw.restrict O),
        ‖h.toLp (fields ch)‖ ≤ ‖v‖ := by
      cases ch
      · obtain ⟨h, hSq⟩ :=
          (S4NativePairedWeightedSpectralCoordinateNorm.native_plus_weighted_chart_coordinate_norm_le_original_round_norm
            E s a a c).2
        have hle : ‖h.toLp up‖ ≤ ‖qp s‖ :=
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hSq.trans_eq (hNormP s).symm)
        exact ⟨h, hle.trans (WithLp.norm_fst_le SP v)⟩
      · obtain ⟨h, hSq⟩ :=
          (S4NativePairedWeightedSpectralCoordinateNorm.native_minus_weighted_chart_coordinate_norm_le_original_round_norm
            E t a a c).2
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
    obtain ⟨hSmoothP, hCompactP, hSupportP, hAeP, hBoundP⟩ := hRepresentatives false
    obtain ⟨hSmoothM, hCompactM, hSupportM, hAeM, hBoundM⟩ := hRepresentatives true
    have hSubsetP : O ⊆ p ⁻¹' Uplus := fun _ hx => hx.1
    have hSubsetM : O ⊆ p ⁻¹' Uminus := fun _ hx => hx.2
    obtain ⟨⟨τP, _, _, hτP, hτPAe⟩, hReadP⟩ :=
      S4NativeChartSpectralRepresentativeExactReadback.twistedPlus_same_spectral_chart_representative_glues_and_reads_back
        E a a c s x₀ r _ hr (hBallO.trans hSubsetP) hSmoothP hCompactP
        (hSupportP.trans (hChiSupport.trans hSubsetP)) hAeP
    obtain ⟨⟨τM, _, _, hτM, hτMAe⟩, hReadM⟩ :=
      S4NativeChartSpectralRepresentativeExactReadback.twistedMinus_same_spectral_chart_representative_glues_and_reads_back
        E a a c t x₀ r _ hr (hBallO.trans hSubsetM) hSmoothM hCompactM
        (hSupportM.trans (hChiSupport.trans hSubsetM)) hAeM
    refine ⟨⟨τP, hτP, hτPAe⟩, ⟨τM, hτM, hτMAe⟩, ?_, ?_⟩
    · intro σ hσ hAe z hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [(hReadP σ hσ hAe x hx).2]
      exact hBoundP x
    · intro σ hσ hAe z hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [(hReadM σ hσ hAe x hx).2]
      exact hBoundM x
  run_tac do
    liftM (recordBoundary "SAME_PAIR_FIXED_LOCAL_SPECTRAL_COVER_READY")
  choose V C₁ degree hOpen hPoint hC₁ hChart using hAt
  have hCompact : IsCompact (Set.univ : Set S4) := by
    letI : CompactSpace S4 :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E5) 1)
    exact isCompact_univ
  have hCover : (Set.univ : Set S4) ⊆ ⋃ y, V y :=
    fun y _ => Set.mem_iUnion.2 ⟨y, hPoint y⟩
  obtain ⟨cover, hFiniteCover⟩ := hCompact.elim_finite_subcover V hOpen hCover
  let C₀ := ∑ j ∈ cover, C₁ j
  let m := cover.sup degree
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ => hC₁ j
  run_tac do
    liftM (recordBoundary "FINITE_UNIFORM_CHART_SUBCOVER_READY")
  refine ⟨C₀, m, hC₀, ?_⟩
  intro lam s t v hv
  have hLocalP (y : S4) : ∃ (W : Set S4) (τ : (z : S4) → VP z),
      IsOpen W ∧ y ∈ W ∧ SmoothP τ ∧ (∀ᵐ z ∂(ν.restrict W), τ z = s.1 z) := by
    obtain ⟨τ, hSmooth, hAe⟩ := (hChart y lam s t hv).1
    exact ⟨V y, τ, hOpen y, hPoint y, hSmooth, hAe⟩
  have hLocalM (y : S4) : ∃ (W : Set S4) (τ : (z : S4) → VM z),
      IsOpen W ∧ y ∈ W ∧ SmoothM τ ∧ (∀ᵐ z ∂(ν.restrict W), τ z = t.1 z) := by
    obtain ⟨τ, hSmooth, hAe⟩ := (hChart y lam s t hv).2.1
    exact ⟨V y, τ, hOpen y, hPoint y, hSmooth, hAe⟩
  obtain ⟨σP, hSmoothP, hAeP, _⟩ :=
    S4NativeTwistedSmoothRepresentativeGluing.twistedPlus_original_local_representatives_glue E s hLocalP
  obtain ⟨σM, hSmoothM, hAeM, _⟩ :=
    S4NativeTwistedSmoothRepresentativeGluing.twistedMinus_original_local_representatives_glue E t hLocalM
  refine ⟨σP, σM, hSmoothP, hSmoothM, hAeP, hAeM, ?_⟩
  intro y
  have hy : y ∈ ⋃ j ∈ cover, V j := hFiniteCover (Set.mem_univ y)
  obtain ⟨j, hj'⟩ := Set.mem_iUnion.1 hy
  obtain ⟨hj, hyj⟩ := Set.mem_iUnion.1 hj'
  have hCoeff : C₁ j ≤ C₀ :=
    Finset.single_le_sum (fun k _ => hC₁ k) hj
  have hDegree : degree j ≤ m := Finset.le_sup hj
  have hBase : 1 ≤ 1 + |lam| := le_add_of_nonneg_right (abs_nonneg lam)
  have hPow : (1 + |lam|) ^ degree j ≤ (1 + |lam|) ^ m :=
    pow_le_pow_right₀ hBase hDegree
  have hPoly : (C₁ j * (1 + |lam|) ^ degree j) * ‖v‖ ≤
      (C₀ * (1 + |lam|) ^ m) * ‖v‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hCoeff hPow (pow_nonneg (zero_le_one.trans hBase) _) hC₀) (norm_nonneg _)
  have hBounds := (hChart j lam s t hv).2.2
  exact ⟨(hBounds.1 σP hSmoothP hAeP y hyj).trans hPoly,
    (hBounds.2 σM hSmoothM hAeM y hyj).trans hPoly⟩

run_cmd recordBoundary "SAME_GLOBAL_REPRESENTATIVES_AND_NORMS_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeSpectralGlobalSmoothRepresentatives
