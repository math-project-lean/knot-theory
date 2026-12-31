import KnotHolonomy.ProofExecution20261113.S4SameNativeSpectralGlobalSmoothRepresentatives
import KnotHolonomy.ProofExecution20261113.S4SameNativeChiralSpectralOrthogonalReadout
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open Set Function Filter Bundle Manifold Module Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory KnotHolonomy.ProofExecution20261113.S4RoundVolume _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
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

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeHilbertBasisPointwiseSpectralReadout
universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B604:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_33d65775871d_B604_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B604" then
    IO.FS.withFile "B604_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev BaseSphere := S4StereographicMetric.S4
private abbrev Half (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev Joined (n : ℕ) := EuclideanSpace ℂ (Fin (n + n))

private theorem smooth_paired_readout (n : ℕ)
    (Xi : WithLp 2 (Half n × Half n) ≃ₗᵢ[ℂ] Joined n)
    (f g : BaseSphere → Half n)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, Half n) ∞ f)
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, Half n) ∞ g) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Joined n) ∞ (fun y => Xi (WithLp.toLp 2 (f y, g y))) := by
  let merge : (Half n × Half n) →L[ℝ] WithLp 2 (Half n × Half n) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Half n) (Half n)).symm.toContinuousLinearMap
  let reindex : WithLp 2 (Half n × Half n) →L[ℝ] Joined n :=
    Xi.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact reindex.contMDiff.comp (merge.contMDiff.comp (hf.prodMk_space hg))

private theorem paired_readout_norm_le (n : ℕ)
    (Xi : WithLp 2 (Half n × Half n) ≃ₗᵢ[ℂ] Joined n) (x y : Half n) :
    ‖Xi (WithLp.toLp 2 (x, y))‖ ≤ ‖x‖ + ‖y‖ := by
  have hSplit : (WithLp.toLp 2 (x, y) : WithLp 2 (Half n × Half n)) =
      WithLp.toLp 2 (x, 0) + WithLp.toLp 2 (0, y) := by
    apply WithLp.ofLp_injective 2
    change (x, y) = (x + 0, 0 + y)
    rw [add_zero, zero_add]
  calc
    ‖Xi (WithLp.toLp 2 (x, y))‖ = ‖(WithLp.toLp 2 (x, y) : WithLp 2 (Half n × Half n))‖ :=
      Xi.norm_map _
    _ = ‖WithLp.toLp 2 (x, 0) + WithLp.toLp 2 (0, y)‖ := congrArg norm hSplit
    _ ≤ ‖WithLp.toLp 2 (x, (0 : Half n))‖ + ‖WithLp.toLp 2 ((0 : Half n), y)‖ :=
      norm_add_le _ _
    _ = ‖x‖ + ‖y‖ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

run_cmd recordBoundary "ORIGINAL_FINITE_PAIR_SMOOTH_AND_NORM_READY"

theorem same_native_dirac_hilbert_basis_has_orthogonal_pointwise_spectral_readout :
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
        (∀ s : RP, ‖qp s‖ ^ 2 = ∫ y : S4, ‖s.1 y‖ ^ 2 ∂ν) →
        (∀ t : RM, ‖qm t‖ ^ 2 = ∫ y : S4, ‖t.1 y‖ ^ 2 ∂ν) →
        (∀ s t : RP, inner ℂ (qp s) (qp t) = ∫ y : S4, inner ℂ (s.1 y) (t.1 y) ∂ν) →
        (∀ s t : RM, inner ℂ (qm s) (qm t) = ∫ y : S4, inner ℂ (s.1 y) (t.1 y) ∂ν) →
        ∀ (hComplete : CompleteSpace H),
          letI : CompleteSpace H := hComplete;
          ∀ (ι : Type v) (b : HilbertBasis ι ℂ H) (ev : ι → ℝ),
            (∀ j, (b j,(ev j : ℂ) • b j) ∈ D.graph) →
            ∃ n : ℕ,
              let C := EuclideanSpace ℂ (Fin n);
              let F := EuclideanSpace ℂ (Fin (n+n));
              ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
                (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
                (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
                (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
                (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
                let QP := roundL2FieldOperator n PP cP bP;
                let QM := roundL2FieldOperator n PM cM bM;
                let UP := LinearMap.range QP.toLinearMap;
                let UM := LinearMap.range QM.toLinearMap;
                ∃ (eP : SP ≃ UP) (eM : SM ≃ UM),
                  let encP : SP → Lp C 2 ν := fun s => (eP s).1;
                  let encM : SM → Lp C 2 ν := fun s => (eM s).1;
                  ∃ (LP : SP →ₗᵢ[ℂ] Lp C 2 ν) (LM : SM →ₗᵢ[ℂ] Lp C 2 ν)
                    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] Lp F 2 ν)
                    (P : S4 → F →L[ℂ] F),
                    (∀ p (z : VP p), JP p (IP p z) = z) ∧
                    (∀ p (z : VM p), JM p (IM p z) = z) ∧
                    (∀ p y, PP p y = IP p (JP p y)) ∧
                    (∀ p y, PM p y = IM p (JM p y)) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                      (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                      (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) ∧
                    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) ∧
                    (∀ s : RP, (fun p : S4 => encP (qp s) p) =ᵐ[ν] fun p : S4 => IP p (s.1 p)) ∧
                    (∀ s : RM, (fun p : S4 => encM (qm s) p) =ᵐ[ν] fun p : S4 => IM p (s.1 p)) ∧
                    (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z))) ∧
                    (∀ p (y z : F), inner ℂ (P p y) z = inner ℂ y (P p z)) ∧
                    (∀ p (y : F), P p (P p y) = P p y) ∧
                    (∀ p (s : VP p) (t : VM p),
                      P p (Xi (WithLp.toLp 2 (IP p s,IM p t))) = Xi (WithLp.toLp 2 (IP p s,IM p t))) ∧
                    (∀ x, LP x = encP x) ∧ (∀ x, LM x = encM x) ∧
                    (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.castAdd n i) = x i) ∧
                    (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.natAdd n i) = y i) ∧
                    (∀ x : H, (fun p : S4 => J x p) =ᵐ[ν]
                      fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p, LM (WithLp.ofLp x).2 p))) ∧
                    (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qp s, qm t) : H) p) =ᵐ[ν]
                      fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) ∧
                    (∀ s t : RP, ∃ r : RP, qp r = qp s + qp t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                    (∀ (a : ℂ) (s : RP), ∃ r : RP, qp r = a • qp s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                    (∀ s t : RM, ∃ r : RM, qm r = qm s + qm t ∧ ∀ᵐ p ∂ν, r.1 p = s.1 p + t.1 p) ∧
                    (∀ (a : ℂ) (s : RM), ∃ r : RM, qm r = a • qm s ∧ ∀ᵐ p ∂ν, r.1 p = a • s.1 p) ∧
                    ∃ (σP : ι → (y : S4) → VP y) (σM : ι → (y : S4) → VM y)
                      (C₀ : ℝ) (m : ℕ),
                      let e : ι → S4 → F := fun j y =>
                        Xi (WithLp.toLp 2 (IP y (σP j y),IM y (σM j y)));
                      0 ≤ C₀ ∧
                      (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σP j y))) ∧
                      (∀ j, ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                        (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σM j y))) ∧
                      (∀ j, ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (e j)) ∧
                      (∀ j, Continuous (e j)) ∧
                      (∀ j, (fun y : S4 => J (b j) y) =ᵐ[ν] e j) ∧
                      (∀ j y, ‖e j y‖ ≤ C₀ * (1 + |ev j|) ^ m) ∧
                      (∀ j y, P y (e j y) = e j y)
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
  intro hA hC hHermitian ν VP VM RP RM sP sM SP SM qp qm WeakP WeakM MaxP MaxM gSP gSM
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro H TP TM D hMaxP hMaxM hSplit hNormP hNormM hInnerP hInnerM hComplete
  letI : CompleteSpace H := hComplete
  intro ι b ev hGraph
  classical
  obtain ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P,
    hJP, hJM, hPP, hPM, hIP, hIM, hSmoothJP, hSmoothJM,
    hEncP, hEncM, hBlock, hSelf, hIdem, hFixed, hLP, hLM, hXiP, hXiM,
    hJ, hJRaw, hAddP, hScalarP, hAddM, hScalarM⟩ :=
    S4SameNativeChiralSpectralOrthogonalReadout.same_native_chiral_quotients_have_orthogonal_pointwise_spectral_readout
      E gSP gSM iSP iSM hInnerP hInnerM
  run_tac do liftM (recordBoundary "ACTUAL_B603_SAME_COORDINATES_READY")
  obtain ⟨C₀, m, hC₀, hRegular⟩ :=
    S4SameNativeSpectralGlobalSmoothRepresentatives.same_native_closed_dirac_eigen_graph_has_global_smooth_representatives_with_polynomial_norm
      E A hA hC hHermitian gSP gSM iSP iSM TP TM D hMaxP hMaxM hSplit
      hScalarP hScalarM hNormP hNormM
  run_tac do liftM (recordBoundary "ACTUAL_B599_SAME_GRAPH_READY")
  let SmoothP (σ : (y : S4) → VP y) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VP) y (σ y))
  let SmoothM (σ : (y : S4) → VM y) : Prop :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 => Bundle.TotalSpace.mk' TensorModel (E := VM) y (σ y))
  let evaluate (σ : (y : S4) → VP y) (τ : (y : S4) → VM y) (y : S4) : Joined n :=
    Xi (WithLp.toLp 2 (IP y (σ y), IM y (τ y)))
  have hRepresented (j : ι) : ∃ (σ : (y : S4) → VP y) (τ : (y : S4) → VM y),
      SmoothP σ ∧ SmoothM τ ∧
      (fun y : S4 => J (b j) y) =ᵐ[ν] evaluate σ τ ∧
      (∀ y : S4, ‖σ y‖ ≤ C₀ * (1 + |ev j|) ^ m ∧ ‖τ y‖ ≤ C₀ * (1 + |ev j|) ^ m) := by
    have hRepP : ∃ s : RP, qp s = (WithLp.ofLp (b j)).1 :=
      Quotient.exists_rep (WithLp.ofLp (b j)).1
    have hRepM : ∃ t : RM, qm t = (WithLp.ofLp (b j)).2 :=
      Quotient.exists_rep (WithLp.ofLp (b j)).2
    obtain ⟨s, hs⟩ := hRepP
    obtain ⟨t, ht⟩ := hRepM
    have hVector : (WithLp.toLp 2 (qp s, qm t) : H) = b j := by
      calc
        (WithLp.toLp 2 (qp s, qm t) : H) =
            WithLp.toLp 2 ((WithLp.ofLp (b j)).1, (WithLp.ofLp (b j)).2) := by rw [hs, ht]
        _ = b j := WithLp.toLp_ofLp 2 (b j)
    have hRawGraph :
        ((WithLp.toLp 2 (qp s, qm t) : H),
          (ev j : ℂ) • (WithLp.toLp 2 (qp s, qm t) : H)) ∈ D.graph := by
      simpa only [hVector] using hGraph j
    obtain ⟨σ, τ, hσ, hτ, hσAE, hτAE, hBounds⟩ := hRegular (ev j) s t hRawGraph
    have hRead : (fun y : S4 => J (b j) y) =ᵐ[ν] evaluate σ τ := by
      have hEncoded := hJRaw s t
      rw [hVector] at hEncoded
      filter_upwards [hEncoded, hσAE, hτAE] with y hY hp hm
      exact hY.trans (by simp only [evaluate, hp, hm])
    refine ⟨σ, τ, hσ, hτ, hRead, ?_⟩
    intro y
    have hVectorNorm : ‖(WithLp.toLp 2 (qp s, qm t) : H)‖ = 1 :=
      (congrArg (fun z : H => ‖z‖) hVector).trans (b.orthonormal.norm_eq_one j)
    have hEstimate := hBounds y
    change ‖σ y‖ ≤ (C₀ * (1 + |ev j|) ^ m) * ‖(WithLp.toLp 2 (qp s, qm t) : H)‖ ∧
      ‖τ y‖ ≤ (C₀ * (1 + |ev j|) ^ m) * ‖(WithLp.toLp 2 (qp s, qm t) : H)‖ at hEstimate
    rw [hVectorNorm, mul_one] at hEstimate
    exact hEstimate
  choose σP σM hσP hσM hAE hBounds using hRepresented
  run_tac do liftM (recordBoundary "ACTUAL_BASIS_SMOOTH_REPRESENTATIVES_AND_AE_READY")
  have hSmooth (j : ι) : ContMDiff (𝓡 4) 𝓘(ℝ, Joined n) ∞ (evaluate (σP j) (σM j)) :=
    smooth_paired_readout n Xi (fun y => IP y (σP j y)) (fun y => IM y (σM j y))
      (hIP.comp (hσP j)) (hIM.comp (hσM j))
  have hBound (j : ι) (y : S4) :
      ‖evaluate (σP j) (σM j) y‖ ≤ (C₀ + C₀) * (1 + |ev j|) ^ m := by
    calc
      _ ≤ ‖IP y (σP j y)‖ + ‖IM y (σM j y)‖ :=
        paired_readout_norm_le n Xi (IP y (σP j y)) (IM y (σM j y))
      _ = ‖σP j y‖ + ‖σM j y‖ := by rw [(IP y).norm_map, (IM y).norm_map]
      _ ≤ C₀ * (1 + |ev j|) ^ m + C₀ * (1 + |ev j|) ^ m :=
        add_le_add (hBounds j y).1 (hBounds j y).2
      _ = _ := (add_mul C₀ C₀ ((1 + |ev j|) ^ m)).symm
  refine ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P,
    hJP, hJM, hPP, hPM, hIP, hIM, hSmoothJP, hSmoothJM, hEncP, hEncM, hBlock, hSelf,
    hIdem, hFixed, hLP, hLM, hXiP, hXiM, hJ, hJRaw, hAddP, hScalarP, hAddM, hScalarM,
    σP, σM, C₀ + C₀, m, add_nonneg hC₀ hC₀, hσP, hσM, hSmooth,
    (fun j => (hSmooth j).continuous), hAE, hBound, ?_⟩
  intro j y
  exact hFixed y (σP j y) (σM j y)

run_cmd recordBoundary "ORIGINAL_SINGLE_READOUT_AND_ALL_BASIS_VECTORS_READY"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeHilbertBasisPointwiseSpectralReadout
