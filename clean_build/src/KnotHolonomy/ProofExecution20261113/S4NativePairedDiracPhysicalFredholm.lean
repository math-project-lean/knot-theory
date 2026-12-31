import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction
import KnotHolonomy.ProofExecution20261113.ComplexPairedClosedDiracFredholm
import KnotHolonomy.ProofExecution20261113.S4NativePairedDiracWithCompactInclusion
import Mathlib.Analysis.InnerProductSpace.LinearPMap

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.ambiguousOpen false
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

open Set Bundle Manifold Module Function MeasureTheory Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4NativeRoundL2Quotient S4NativeMeasuredJetQuotient
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal
open scoped _root_.Topology Bundle Filter
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

namespace KnotHolonomy.ProofExecution20261113.S4NativePairedDiracPhysicalFredholm

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B406:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "NATIVE_SMOOTH_CORE_ADJOINT_START"

private abbrev volumeS : Measure S4 := S4RoundVolume.roundVolume

section NativeTests

variable {V W : S4 → Type u}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedAddCommGroup (W p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel W)]

private abbrev Sec (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)] :=
  Quotient (roundL2SectionSetoid V)

private abbrev sectionClass (s : RoundL2Raw V) : Sec V :=
  Quotient.mk (roundL2SectionSetoid V) s

private theorem integrable_raw_pair [∀ p, InnerProductSpace ℂ (V p)] {N : ℕ}
    (I : (p : S4) → V p →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    (encode : Sec V → Lp (EuclideanSpace ℂ (Fin N)) 2 volumeS)
    (hEncode : ∀ s : RoundL2Raw V,
      (fun p : S4 => encode (sectionClass s) p) =ᵐ[volumeS] fun p : S4 => I p (s.1 p))
    (s t : RoundL2Raw V) :
    Integrable (fun p : S4 => inner ℂ (s.1 p) (t.1 p)) volumeS := by
  apply (L2.integrable_inner (𝕜 := ℂ) (encode (sectionClass s))
    (encode (sectionClass t))).congr
  filter_upwards [hEncode s, hEncode t] with p hp hq
  change inner ℂ (encode (sectionClass s) p) (encode (sectionClass t) p) = _
  rw [hp, hq]
  exact (I p).inner_map_map _ _

variable [FiberBundle TensorModel V]

private abbrev SmoothSection (σ : (p : S4) → V p) : Prop :=
  ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p))

private def smoothDiracGraph
    (D : ((p : S4) → V p) → (p : S4) → W p) : Set (Sec V × Sec W) :=
  {x | ∃ (r : RoundL2Raw V) (t : RoundL2Raw W), SmoothSection r.1 ∧
    (∀ᵐ p ∂volumeS, t.1 p = D r.1 p) ∧ x = (sectionClass r, sectionClass t)}

variable [∀ p, InnerProductSpace ℂ (V p)] [∀ p, InnerProductSpace ℂ (W p)]

private def oppositeMaximalGraph
    (D : ((p : S4) → V p) → (p : S4) → W p) : Set (Sec W × Sec V) :=
  {x | ∃ (s : RoundL2Raw W) (t : RoundL2Raw V), x = (sectionClass s, sectionClass t) ∧
    ∀ η : (p : S4) → V p, SmoothSection η →
      Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) volumeS ∧
      Integrable (fun p : S4 => inner ℂ (D η p) (s.1 p)) volumeS ∧
      (∫ p : S4, inner ℂ (η p) (t.1 p) ∂volumeS) =
        ∫ p : S4, inner ℂ (D η p) (s.1 p) ∂volumeS}

variable [gV : NormedAddCommGroup (Sec V)] [gW : NormedAddCommGroup (Sec W)]
  [InnerProductSpace ℂ (Sec V)] [InnerProductSpace ℂ (Sec W)] [CompleteSpace (Sec V)]

private theorem adjoint_eq_opposite
    (T : Sec V →ₗ.[ℂ] Sec W) (U : Sec W →ₗ.[ℂ] Sec V)
    (D : ((p : S4) → V p) → (p : S4) → W p) :
    letI : TopologicalSpace (Sec V) := gV.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace (Sec W) := gW.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (hDense : Dense (T.domain : Set (Sec V)))
      (hCore : closure (smoothDiracGraph D) = (T.graph : Set (Sec V × Sec W)))
      (hMax : oppositeMaximalGraph D = (U.graph : Set (Sec W × Sec V)))
      (hSmooth : ∀ (σ : (p : S4) → V p), SmoothSection σ →
        ∃ (r : RoundL2Raw V) (q : RoundL2Raw W),
          (∀ p : S4, r.1 p = σ p) ∧
          (sectionClass r, sectionClass q) ∈ T.graph ∧ ∀ᵐ p ∂volumeS, q.1 p = D σ p)
      (hIntV : ∀ r t : RoundL2Raw V, Integrable (fun p : S4 => inner ℂ (r.1 p) (t.1 p)) volumeS)
      (hIntW : ∀ r s : RoundL2Raw W, Integrable (fun p : S4 => inner ℂ (r.1 p) (s.1 p)) volumeS)
      (hInnerV : ∀ r t : RoundL2Raw V, inner ℂ (sectionClass r) (sectionClass t) =
        ∫ p : S4, inner ℂ (r.1 p) (t.1 p) ∂volumeS)
      (hInnerW : ∀ r s : RoundL2Raw W, inner ℂ (sectionClass r) (sectionClass s) =
        ∫ p : S4, inner ℂ (r.1 p) (s.1 p) ∂volumeS),
      T.adjoint = U := by
  letI : TopologicalSpace (Sec V) := gV.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (Sec W) := gW.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro hDense hCore hMax hSmooth hIntV hIntW hInnerV hInnerW
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (T := T) hDense]
  ext x
  constructor
  · intro hx
    have hTest := (Submodule.mem_adjoint_iff T.graph x).mp hx
    have hWeak : x ∈ oppositeMaximalGraph D := by
      obtain ⟨s, hs⟩ := Quotient.exists_rep x.1
      obtain ⟨t, ht⟩ := Quotient.exists_rep x.2
      change sectionClass s = x.1 at hs
      change sectionClass t = x.2 at ht
      refine ⟨s, t, Prod.ext hs.symm ht.symm, ?_⟩
      intro σ hσ
      obtain ⟨r, q, hValue, hGraph, hD⟩ := hSmooth σ hσ
      have hσEq : r.1 = σ := funext hValue
      have hPair : (fun p : S4 => inner ℂ (q.1 p) (s.1 p)) =ᵐ[volumeS]
          (fun p : S4 => inner ℂ (D σ p) (s.1 p)) := by
        filter_upwards [hD] with p hp
        rw [hp]
      have h := sub_eq_zero.mp (hTest _ _ hGraph)
      change inner ℂ (sectionClass q) x.1 = inner ℂ (sectionClass r) x.2 at h
      rw [← hs, ← ht, hInnerW, hInnerV] at h
      refine ⟨?_, (hIntW q s).congr hPair, ?_⟩
      · simpa only [hσEq] using hIntV r t
      · calc
          _ = ∫ p : S4, inner ℂ (r.1 p) (t.1 p) ∂volumeS := by rw [hσEq]
          _ = ∫ p : S4, inner ℂ (q.1 p) (s.1 p) ∂volumeS := h.symm
          _ = _ := integral_congr_ae hPair
    rw [hMax] at hWeak
    exact hWeak
  · intro hx
    have hWeak : x ∈ oppositeMaximalGraph D := by
      rw [hMax]
      exact hx
    obtain ⟨s, t, rfl, hTest⟩ := hWeak
    let equalitySet : Set (Sec V × Sec W) :=
      {y | inner ℂ y.2 (sectionClass s) = inner ℂ y.1 (sectionClass t)}
    have hClosed : IsClosed equalitySet :=
      isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
    have hSubset : smoothDiracGraph D ⊆ equalitySet := by
      rintro _ ⟨r, q, hr, hq, rfl⟩
      change inner ℂ (sectionClass q) (sectionClass s) =
        inner ℂ (sectionClass r) (sectionClass t)
      rw [hInnerW, hInnerV]
      have hPair : (fun p : S4 => inner ℂ (q.1 p) (s.1 p)) =ᵐ[volumeS]
          (fun p : S4 => inner ℂ (D r.1 p) (s.1 p)) := by
        filter_upwards [hq] with p hp
        rw [hp]
      exact (integral_congr_ae hPair).trans (hTest r.1 hr).2.2.symm
    apply (Submodule.mem_adjoint_iff T.graph _).2
    intro a b hab
    have hClosure : (a, b) ∈ closure (smoothDiracGraph D) := by
      rw [hCore]
      exact hab
    exact sub_eq_zero.mpr (closure_minimal hSubset hClosed hClosure)

end NativeTests

run_cmd recordBoundary "NATIVE_FREDHOLM_ASSEMBLY_START"

private def recordProofBoundary (stage : String) : IO Unit := do
  let message := s!"B406:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if (cwd.parent.bind fun p => p.fileName) == some "B406" then
    IO.FS.withFile "B406_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

private def PhysicalFredholmResult
    (HP HM SP SM : Type u)
    [NormedAddCommGroup HP] [InnerProductSpace ℂ HP]
    [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
    [NormedAddCommGroup SP] [InnerProductSpace ℂ SP]
    [NormedAddCommGroup SM] [InnerProductSpace ℂ SM]
    (iP : HP →L[ℂ] SP) (iM : HM →L[ℂ] SM)
    (FP : HP →L[ℂ] SM) (FM : HM →L[ℂ] SP) : Prop :=
    let WP := FP.ker.map iP.toLinearMap;
    let WM := FM.ker.map iM.toLinearMap;
    let NP := WPᗮ.comap iP.toLinearMap;
    let NM := WMᗮ.comap iM.toLinearMap;
    FiniteDimensional ℂ FP.ker ∧ FiniteDimensional ℂ FM.ker ∧
    FiniteDimensional ℂ WP ∧ FiniteDimensional ℂ WM ∧
    IsClosed (WP : Set SP) ∧ IsClosed (WM : Set SM) ∧
    IsClosed (NP : Set HP) ∧ IsClosed (NM : Set HM) ∧
    IsClosed (FP.range : Set SM) ∧ IsClosed (FM.range : Set SP) ∧
    FP.rangeᗮ = WM ∧ FM.rangeᗮ = WP ∧
    FP.range = WMᗮ ∧ FM.range = WPᗮ ∧
    (∃ e : FP.ker ≃L[ℂ] WP, ∀ x : FP.ker, (e x : SP) = iP x) ∧
    (∃ e : FM.ker ≃L[ℂ] WM, ∀ x : FM.ker, (e x : SM) = iM x) ∧
    (∃ (P : HP →L[ℂ] HP) (R : FP.range →L[ℂ] HP) (B : ℝ), 0 < B ∧
      (∀ x : HP, P x ∈ FP.ker ∧ x - P x ∈ NP) ∧
      (∀ x : HP, x ∈ FP.ker → P x = x) ∧
      (∀ x : HP, P x = 0 ↔ x ∈ NP) ∧
      (∀ x : HP, x ∈ NP → ‖x‖ ≤ B * ‖FP x‖) ∧
      (∀ y : FP.range, R y ∈ NP ∧ FP (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
      (∀ x : HP, ∀ h : FP x ∈ FP.range, R ⟨FP x, h⟩ = x - P x)) ∧
    (∃ (P : HM →L[ℂ] HM) (R : FM.range →L[ℂ] HM) (B : ℝ), 0 < B ∧
      (∀ x : HM, P x ∈ FM.ker ∧ x - P x ∈ NM) ∧
      (∀ x : HM, x ∈ FM.ker → P x = x) ∧
      (∀ x : HM, P x = 0 ↔ x ∈ NM) ∧
      (∀ x : HM, x ∈ NM → ‖x‖ ≤ B * ‖FM x‖) ∧
      (∀ y : FM.range, R y ∈ NM ∧ FM (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
      (∀ x : HM, ∀ h : FM x ∈ FM.range, R ⟨FM x, h⟩ = x - P x))

private theorem physical_ranges_for_product_submodules
    {SP SM JP JM : Type u}
    [gSP : NormedAddCommGroup SP] [iSP : InnerProductSpace ℂ SP] [cSP : CompleteSpace SP]
    [gSM : NormedAddCommGroup SM] [iSM : InnerProductSpace ℂ SM] [cSM : CompleteSpace SM]
    [NormedAddCommGroup JP] [InnerProductSpace ℂ JP]
    [NormedAddCommGroup JM] [InnerProductSpace ℂ JM]
    {graphP : Submodule ℂ (WithLp 2 (SP × JP))}
    {graphM : Submodule ℂ (WithLp 2 (SM × JM))}
    (cHP : CompleteSpace ↥graphP) (cHM : CompleteSpace ↥graphM)
    (iP : ↥graphP →L[ℂ] SP) (iM : ↥graphM →L[ℂ] SM)
    (FP : ↥graphP →L[ℂ] SM) (FM : ↥graphM →L[ℂ] SP)
    (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP)
    (hiP : Function.Injective iP) (hiM : Function.Injective iM)
    (hdP : Dense (TP.domain : Set SP)) (hdM : Dense (TM.domain : Set SM))
    (hcP : IsClosed (TP.graph : Set (SP × SM))) (hcM : IsClosed (TM.graph : Set (SM × SP)))
    (haP : TP.adjoint = TM) (haM : TM.adjoint = TP)
    (hgP : ∀ s t, (s, t) ∈ TP.graph ↔ ∃ x : ↥graphP, iP x = s ∧ FP x = t)
    (hgM : ∀ s t, (s, t) ∈ TM.graph ↔ ∃ x : ↥graphM, iM x = s ∧ FM x = t)
    (hkP : ∀ x : ℕ → ↥graphP, (∀ n, ‖x n‖ ≤ 1) →
      ∃ (y : SP) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => iP (x (φ n))) atTop (𝓝 y))
    (hkM : ∀ x : ℕ → ↥graphM, (∀ n, ‖x n‖ ≤ 1) →
      ∃ (y : SM) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) :
    PhysicalFredholmResult ↥graphP ↥graphM SP SM iP iM FP FM := by
  unfold PhysicalFredholmResult
  exact @ComplexPairedClosedDiracFredholm.physical_fredholm_from_actual_closed_adjoint_graph_pair
    ↥graphP ↥graphM SP SM
    (Submodule.normedAddCommGroup graphP) (Submodule.innerProductSpace graphP) cHP
    (Submodule.normedAddCommGroup graphM) (Submodule.innerProductSpace graphM) cHM
    gSP iSP cSP gSM iSM cSM iP iM FP FM TP TM hiP hiM hdP hdM hcP hcM haP haM hgP hgM hkP hkM

run_cmd recordBoundary "TYPED_PRODUCT_SUBMODULE_FREDHOLM_READY"

private theorem native_graphs_with_physical_range :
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
let VP := TwistedPlus E;
let VM := TwistedMinus E;
let SP := Quotient (roundL2SectionSetoid VP);
let SM := Quotient (roundL2SectionSetoid VM);
let JP := Quotient (roundJetSetoid VP TensorModel);
let JM := Quotient (roundJetSetoid VM TensorModel);
let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let μ := S4RoundVolume.roundVolume;
let X := fun (p : S4) (i : Fin 5) =>
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
∃ n : ℕ,
  let C := EuclideanSpace ℂ (Fin n);
  ∃ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM)
    (gJP : NormedAddCommGroup JP) (gJM : NormedAddCommGroup JM),
  letI : NormedAddCommGroup SP := gSP;
  letI : NormedAddCommGroup SM := gSM;
  letI : NormedAddCommGroup JP := gJP;
  letI : NormedAddCommGroup JM := gJM;
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace;
  ∃ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM)
    (iJP : InnerProductSpace ℂ JP) (iJM : InnerProductSpace ℂ JM),
  letI : InnerProductSpace ℂ SP := iSP;
  letI : InnerProductSpace ℂ SM := iSM;
  letI : InnerProductSpace ℂ JP := iJP;
  letI : InnerProductSpace ℂ JM := iJM;
  CompleteSpace SP ∧ CompleteSpace SM ∧ CompleteSpace JP ∧ CompleteSpace JM ∧
  ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
    (encP : SP → Lp C 2 μ) (encM : SM → Lp C 2 μ)
    (evP : Fin 5 → JP →L[ℂ] SP) (evM : Fin 5 → JM →L[ℂ] SM),
    let GP := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VP DP evP;
    let GM := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VM DM evM;
    let HP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VP DP evP;
    let HM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VM DM evM;
    let qsP := Quotient.mk (roundL2SectionSetoid VP);
    let qsM := Quotient.mk (roundL2SectionSetoid VM);
    let qjP := Quotient.mk (roundJetSetoid VP TensorModel);
    let qjM := Quotient.mk (roundJetSetoid VM TensorModel);
    (∀ s : RoundL2Raw VP,
      (fun p : S4 => encP (qsP s) p) =ᵐ[μ] fun p : S4 => IP p (s.1 p)) ∧
    (∀ s t : RoundL2Raw VP, inner ℂ (qsP s) (qsP t) =
      ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
    (∀ s : RoundL2Raw VP, ‖qsP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
    (∀ j k : RoundJetRaw VP TensorModel, inner ℂ (qjP j) (qjP k) =
      ∫ p : S4, ∑ i : Fin 5, inner ℂ (j.1 p (X p i)) (k.1 p (X p i)) ∂μ) ∧
    (∀ j : RoundJetRaw VP TensorModel, ‖qjP j‖ ^ 2 =
      ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ∧
    (∀ (i : Fin 5) (j : RoundJetRaw VP TensorModel), ∃ r : RoundL2Raw VP,
      evP i (qjP j) = qsP r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) ∧
    IsClosed (GP : Set (SP × JP)) ∧ CompleteSpace HP ∧
    (∀ x : HP, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) ∧
    (∀ s : RoundL2Raw VM,
      (fun p : S4 => encM (qsM s) p) =ᵐ[μ] fun p : S4 => IM p (s.1 p)) ∧
    (∀ s t : RoundL2Raw VM, inner ℂ (qsM s) (qsM t) =
      ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
    (∀ s : RoundL2Raw VM, ‖qsM s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
    (∀ j k : RoundJetRaw VM TensorModel, inner ℂ (qjM j) (qjM k) =
      ∫ p : S4, ∑ i : Fin 5, inner ℂ (j.1 p (X p i)) (k.1 p (X p i)) ∂μ) ∧
    (∀ j : RoundJetRaw VM TensorModel, ‖qjM j‖ ^ 2 =
      ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ∧
    (∀ (i : Fin 5) (j : RoundJetRaw VM TensorModel), ∃ r : RoundL2Raw VM,
      evM i (qjM j) = qsM r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) ∧
    IsClosed (GM : Set (SM × JM)) ∧ CompleteSpace HM ∧
    (∀ x : HM, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) ∧
    ∃ (CP : JP →L[ℂ] SM) (CM : JM →L[ℂ] SP),
      (∀ j : JP, ‖CP j‖ ≤ 2 * ‖j‖) ∧
      (∀ j : RoundJetRaw VP TensorModel, ∃ r : RoundL2Raw VM,
        CP (qjP j) = qsM r ∧
        ∀ᵐ p ∂μ, r.1 p = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p)) ∧
      (∀ j : JM, ‖CM j‖ ≤ 2 * ‖j‖) ∧
      (∀ j : RoundJetRaw VM TensorModel, ∃ r : RoundL2Raw VP,
        CM (qjM j) = qsP r ∧
        ∀ᵐ p ∂μ, r.1 p = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p)) ∧
      ∃ (FP : HP →L[ℂ] SM) (FM : HM →L[ℂ] SP) (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP),
        (∀ x : HP, FP x = CP (WithLp.ofLp x.1).2) ∧
        (∀ x : HP, ‖FP x‖ ≤ 2 * ‖x‖) ∧
        TP.domain = GP.map (LinearMap.fst ℂ SP JP) ∧ Dense (TP.domain : Set SP) ∧
        (∀ (s : SP) (t : SM), (s, t) ∈ TP.graph ↔
          ∃ j : JP, (s, j) ∈ GP ∧ CP j = t) ∧
        (∀ (σ : (p : S4) → VP p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
          ∃ (r : RoundL2Raw VP) (t : RoundL2Raw VM),
            (∀ p : S4, r.1 p = σ p) ∧
            (qsP r, qsM t) ∈ TP.graph ∧
            ∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A σ p) ∧
        (∀ x : HM, FM x = CM (WithLp.ofLp x.1).2) ∧
        (∀ x : HM, ‖FM x‖ ≤ 2 * ‖x‖) ∧
        TM.domain = GM.map (LinearMap.fst ℂ SM JM) ∧ Dense (TM.domain : Set SM) ∧
        (∀ (s : SM) (t : SP), (s, t) ∈ TM.graph ↔
          ∃ j : JM, (s, j) ∈ GM ∧ CM j = t) ∧
        (∀ (σ : (p : S4) → VM p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
          ∃ (r : RoundL2Raw VM) (t : RoundL2Raw VP),
            (∀ p : S4, r.1 p = σ p) ∧
            (qsM r, qsP t) ∈ TM.graph ∧
            ∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A σ p) ∧
        (
    let smoothDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)};
    let maximalDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
      x = (qsP s, qsM t) ∧
      ∀ η : (p : S4) → VM p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μ ∧
        Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p)) μ ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μ) =
          ∫ p : S4, inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p) ∂μ};
    IsClosed (TP.graph : Set (SP × SM)) ∧
    closure smoothDiracP = (TP.graph : Set (SP × SM)) ∧
    maximalDiracP = (TP.graph : Set (SP × SM))
        ) ∧
        (
    let smoothDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qsM s, qsP t)};
    let maximalDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
      x = (qsM s, qsP t) ∧
      ∀ η : (p : S4) → VP p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μ ∧
        Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p)) μ ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μ) =
          ∫ p : S4, inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p) ∂μ};
    IsClosed (TM.graph : Set (SM × SP)) ∧
    closure smoothDiracM = (TM.graph : Set (SM × SP)) ∧
    maximalDiracM = (TM.graph : Set (SM × SP))
        ) ∧
        ∃ (iP : HP →L[ℂ] SP) (iM : HM →L[ℂ] SM),
          (∀ x : HP, iP x = (WithLp.ofLp x.1).1) ∧
          (∀ x : HM, iM x = (WithLp.ofLp x.1).1) ∧
          Function.Injective iP ∧ Function.Injective iM ∧
          DenseRange iP ∧ DenseRange iM ∧
          (∀ s t, (s, t) ∈ TP.graph ↔ ∃ x : HP, iP x = s ∧ FP x = t) ∧
          (∀ s t, (s, t) ∈ TM.graph ↔ ∃ x : HM, iM x = s ∧ FM x = t) ∧
          (∀ x : ℕ → HP, (∀ n, ‖x n‖ ≤ 1) →
            ∃ (y : SP) (φ : ℕ → ℕ), StrictMono φ ∧
              Tendsto (fun n => iP (x (φ n))) atTop (𝓝 y)) ∧
          (∀ x : ℕ → HM, (∀ n, ‖x n‖ ≤ 1) →
            ∃ (y : SM) (φ : ℕ → ℕ), StrictMono φ ∧
              Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) ∧
          ∃ (completeP : CompleteSpace SP) (completeM : CompleteSpace SM),
            letI : CompleteSpace SP := completeP;
            letI : CompleteSpace SM := completeM;
            TP.adjoint = TM ∧ TM.adjoint = TP ∧
            PhysicalFredholmResult HP HM SP SM iP iM FP FM := by
  run_tac do
    liftM (recordProofBoundary "PROOF_ENTERED")
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hComplex hMetric VP VM SP SM JP JM DP DM μ X
  run_tac do
    liftM (recordProofBoundary "ORIGINAL_HYPOTHESES")
  obtain ⟨n, gSP, gSM, gJP, gJM, iSP, iSM, iJP, iJM,
    cSP, cSM, cJP, cJM, hNative⟩ :=
    S4NativePairedDiracWithCompactInclusion.exists_actual_paired_closed_native_dirac_with_compact_inclusions
      E A hA hComplex hMetric
  run_tac do
    liftM (recordProofBoundary "ORIGINAL_B405_WITNESSES")
  refine ⟨n, gSP, gSM, gJP, gJM, iSP, iSM, iJP, iJM, ?_⟩
  refine ⟨cSP, cSM, cJP, cJM, ?_⟩
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : NormedAddCommGroup JP := gJP
  letI : NormedAddCommGroup JM := gJM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  letI : InnerProductSpace ℂ JP := iJP
  letI : InnerProductSpace ℂ JM := iJM
  letI : CompleteSpace SP := cSP
  letI : CompleteSpace SM := cSM
  obtain ⟨IP, IM, encP, encM, evP, evM,
    hEncP, hInnerP, hNormP, hJetInnerP, hJetNormP, hEvalP, hGClosedP, hHCompleteP, hHNormP,
    hEncM, hInnerM, hNormM, hJetInnerM, hJetNormM, hEvalM, hGClosedM, hHCompleteM, hHNormM,
    CP, CM, hCPBound, hCP, hCMBound, hCM, FP, FM, TP, TM,
    hFP, hFPBound, hDomP, hDenseP, hGraphP, hSmoothP,
    hFM, hFMBound, hDomM, hDenseM, hGraphM, hSmoothM, hP, hM, hInclusions⟩ := hNative
  run_tac do
    liftM (recordProofBoundary "SAME_SECTION_JET_GRAPH_DATA")
  refine ⟨IP, IM, encP, encM, evP, evM, ?_⟩
  refine ⟨hEncP, hInnerP, hNormP, hJetInnerP, hJetNormP, hEvalP, hGClosedP, hHCompleteP, hHNormP,
    hEncM, hInnerM, hNormM, hJetInnerM, hJetNormM, hEvalM, hGClosedM, hHCompleteM, hHNormM, ?_⟩
  refine ⟨CP, CM, hCPBound, hCP, hCMBound, hCM, FP, FM, TP, TM,
    hFP, hFPBound, hDomP, hDenseP, hGraphP, hSmoothP,
    hFM, hFMBound, hDomM, hDenseM, hGraphM, hSmoothM, hP, hM, ?_⟩
  have hIntP := integrable_raw_pair IP encP hEncP
  have hIntM := integrable_raw_pair IM encM hEncM
  have hAdjP : TP.adjoint = TM :=
    adjoint_eq_opposite (V := VP) (W := VM) TP TM (S4TwistedDirac.diracPlus E A)
      hDenseP hP.2.1 hM.2.2 hSmoothP hIntP hIntM hInnerP hInnerM
  have hAdjM : TM.adjoint = TP :=
    adjoint_eq_opposite (V := VM) (W := VP) TM TP (S4TwistedDirac.diracMinus E A)
      hDenseM hM.2.1 hP.2.2 hSmoothM hIntM hIntP hInnerM hInnerP
  run_tac do
    liftM (recordProofBoundary "ACTUAL_BOTH_ADJOINTS")
  obtain ⟨iP, iM, hiP, hiM, hInjectiveP, hInjectiveM, hDenseRangeP, hDenseRangeM,
    hProjectionGraphP, hProjectionGraphM, hCompactP, hCompactM⟩ := hInclusions
  refine ⟨iP, iM, hiP, hiM, hInjectiveP, hInjectiveM, hDenseRangeP, hDenseRangeM,
    hProjectionGraphP, hProjectionGraphM, hCompactP, hCompactM,
    cSP, cSM, hAdjP, hAdjM, ?_⟩
  run_tac do
    liftM (recordProofBoundary "FINAL_SAME_PHYSICAL_RANGE_GOAL")
  exact @physical_ranges_for_product_submodules SP SM JP JM
    gSP iSP cSP gSM iSM cSM gJP iJP gJM iJM _ _ hHCompleteP hHCompleteM
    iP iM FP FM TP TM hInjectiveP hInjectiveM hDenseP hDenseM hP.1 hM.1
    hAdjP hAdjM hProjectionGraphP hProjectionGraphM hCompactP hCompactM

run_cmd recordBoundary "SAME_PACKAGE_PROOF_READY"

theorem exists_actual_native_dirac_with_physical_fredholm_ranges :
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
let VP := TwistedPlus E;
let VM := TwistedMinus E;
let SP := Quotient (roundL2SectionSetoid VP);
let SM := Quotient (roundL2SectionSetoid VM);
let JP := Quotient (roundJetSetoid VP TensorModel);
let JM := Quotient (roundJetSetoid VM TensorModel);
let DP := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
let DM := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
let μ := S4RoundVolume.roundVolume;
let X := fun (p : S4) (i : Fin 5) =>
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
∃ n : ℕ,
  let C := EuclideanSpace ℂ (Fin n);
  ∃ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM)
    (gJP : NormedAddCommGroup JP) (gJM : NormedAddCommGroup JM),
  letI : NormedAddCommGroup SP := gSP;
  letI : NormedAddCommGroup SM := gSM;
  letI : NormedAddCommGroup JP := gJP;
  letI : NormedAddCommGroup JM := gJM;
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace JP := gJP.toMetricSpace.toUniformSpace.toTopologicalSpace;
  letI : TopologicalSpace JM := gJM.toMetricSpace.toUniformSpace.toTopologicalSpace;
  ∃ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM)
    (iJP : InnerProductSpace ℂ JP) (iJM : InnerProductSpace ℂ JM),
  letI : InnerProductSpace ℂ SP := iSP;
  letI : InnerProductSpace ℂ SM := iSM;
  letI : InnerProductSpace ℂ JP := iJP;
  letI : InnerProductSpace ℂ JM := iJM;
  CompleteSpace SP ∧ CompleteSpace SM ∧ CompleteSpace JP ∧ CompleteSpace JM ∧
  ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
    (encP : SP → Lp C 2 μ) (encM : SM → Lp C 2 μ)
    (evP : Fin 5 → JP →L[ℂ] SP) (evM : Fin 5 → JM →L[ℂ] SM),
    let GP := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VP DP evP;
    let GM := S4NativeWeakCovariantGraph.roundWeakCovariantGraph VM DM evM;
    let HP := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VP DP evP;
    let HM := S4NativeSobolevGraphHilbert.roundWeakCovariantHilbertGraph VM DM evM;
    let qsP := Quotient.mk (roundL2SectionSetoid VP);
    let qsM := Quotient.mk (roundL2SectionSetoid VM);
    let qjP := Quotient.mk (roundJetSetoid VP TensorModel);
    let qjM := Quotient.mk (roundJetSetoid VM TensorModel);
    (∀ s : RoundL2Raw VP,
      (fun p : S4 => encP (qsP s) p) =ᵐ[μ] fun p : S4 => IP p (s.1 p)) ∧
    (∀ s t : RoundL2Raw VP, inner ℂ (qsP s) (qsP t) =
      ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
    (∀ s : RoundL2Raw VP, ‖qsP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
    (∀ j k : RoundJetRaw VP TensorModel, inner ℂ (qjP j) (qjP k) =
      ∫ p : S4, ∑ i : Fin 5, inner ℂ (j.1 p (X p i)) (k.1 p (X p i)) ∂μ) ∧
    (∀ j : RoundJetRaw VP TensorModel, ‖qjP j‖ ^ 2 =
      ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ∧
    (∀ (i : Fin 5) (j : RoundJetRaw VP TensorModel), ∃ r : RoundL2Raw VP,
      evP i (qjP j) = qsP r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) ∧
    IsClosed (GP : Set (SP × JP)) ∧ CompleteSpace HP ∧
    (∀ x : HP, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) ∧
    (∀ s : RoundL2Raw VM,
      (fun p : S4 => encM (qsM s) p) =ᵐ[μ] fun p : S4 => IM p (s.1 p)) ∧
    (∀ s t : RoundL2Raw VM, inner ℂ (qsM s) (qsM t) =
      ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
    (∀ s : RoundL2Raw VM, ‖qsM s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) ∧
    (∀ j k : RoundJetRaw VM TensorModel, inner ℂ (qjM j) (qjM k) =
      ∫ p : S4, ∑ i : Fin 5, inner ℂ (j.1 p (X p i)) (k.1 p (X p i)) ∂μ) ∧
    (∀ j : RoundJetRaw VM TensorModel, ‖qjM j‖ ^ 2 =
      ∫ p : S4, ∑ i : Fin 5, ‖j.1 p (X p i)‖ ^ 2 ∂μ) ∧
    (∀ (i : Fin 5) (j : RoundJetRaw VM TensorModel), ∃ r : RoundL2Raw VM,
      evM i (qjM j) = qsM r ∧ ∀ᵐ p ∂μ, r.1 p = j.1 p (X p i)) ∧
    IsClosed (GM : Set (SM × JM)) ∧ CompleteSpace HM ∧
    (∀ x : HM, ‖x‖ ^ 2 = ‖(WithLp.ofLp x.1).1‖ ^ 2 + ‖(WithLp.ofLp x.1).2‖ ^ 2) ∧
    ∃ (CP : JP →L[ℂ] SM) (CM : JM →L[ℂ] SP),
      (∀ j : JP, ‖CP j‖ ≤ 2 * ‖j‖) ∧
      (∀ j : RoundJetRaw VP TensorModel, ∃ r : RoundL2Raw VM,
        CP (qjP j) = qsM r ∧
        ∀ᵐ p ∂μ, r.1 p = S4TwistedDiracContraction.cliffordContractPlus E p (j.1 p)) ∧
      (∀ j : JM, ‖CM j‖ ≤ 2 * ‖j‖) ∧
      (∀ j : RoundJetRaw VM TensorModel, ∃ r : RoundL2Raw VP,
        CM (qjM j) = qsP r ∧
        ∀ᵐ p ∂μ, r.1 p = S4TwistedDiracContraction.cliffordContractMinus E p (j.1 p)) ∧
      ∃ (FP : HP →L[ℂ] SM) (FM : HM →L[ℂ] SP) (TP : SP →ₗ.[ℂ] SM) (TM : SM →ₗ.[ℂ] SP),
        (∀ x : HP, FP x = CP (WithLp.ofLp x.1).2) ∧
        (∀ x : HP, ‖FP x‖ ≤ 2 * ‖x‖) ∧
        TP.domain = GP.map (LinearMap.fst ℂ SP JP) ∧ Dense (TP.domain : Set SP) ∧
        (∀ (s : SP) (t : SM), (s, t) ∈ TP.graph ↔
          ∃ j : JP, (s, j) ∈ GP ∧ CP j = t) ∧
        (∀ (σ : (p : S4) → VP p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
          ∃ (r : RoundL2Raw VP) (t : RoundL2Raw VM),
            (∀ p : S4, r.1 p = σ p) ∧
            (qsP r, qsM t) ∈ TP.graph ∧
            ∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A σ p) ∧
        (∀ x : HM, FM x = CM (WithLp.ofLp x.1).2) ∧
        (∀ x : HM, ‖FM x‖ ≤ 2 * ‖x‖) ∧
        TM.domain = GM.map (LinearMap.fst ℂ SM JM) ∧ Dense (TM.domain : Set SM) ∧
        (∀ (s : SM) (t : SP), (s, t) ∈ TM.graph ↔
          ∃ j : JM, (s, j) ∈ GM ∧ CM j = t) ∧
        (∀ (σ : (p : S4) → VM p),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
          ∃ (r : RoundL2Raw VM) (t : RoundL2Raw VP),
            (∀ p : S4, r.1 p = σ p) ∧
            (qsM r, qsP t) ∈ TM.graph ∧
            ∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A σ p) ∧
        (
    let smoothDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)};
    let maximalDiracP : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
      x = (qsP s, qsM t) ∧
      ∀ η : (p : S4) → VM p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μ ∧
        Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p)) μ ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μ) =
          ∫ p : S4, inner ℂ (S4TwistedDirac.diracMinus E A η p) (s.1 p) ∂μ};
    IsClosed (TP.graph : Set (SP × SM)) ∧
    closure smoothDiracP = (TP.graph : Set (SP × SM)) ∧
    maximalDiracP = (TP.graph : Set (SP × SM))
        ) ∧
        (
    let smoothDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qsM s, qsP t)};
    let maximalDiracM : Set (SM × SP) := {x | ∃ (s : RoundL2Raw VM) (t : RoundL2Raw VP),
      x = (qsM s, qsP t) ∧
      ∀ η : (p : S4) → VP p,
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (η p)) →
        Integrable (fun p : S4 => inner ℂ (η p) (t.1 p)) μ ∧
        Integrable (fun p : S4 => inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p)) μ ∧
        (∫ p : S4, inner ℂ (η p) (t.1 p) ∂μ) =
          ∫ p : S4, inner ℂ (S4TwistedDirac.diracPlus E A η p) (s.1 p) ∂μ};
    IsClosed (TM.graph : Set (SM × SP)) ∧
    closure smoothDiracM = (TM.graph : Set (SM × SP)) ∧
    maximalDiracM = (TM.graph : Set (SM × SP))
        ) ∧
        ∃ (iP : HP →L[ℂ] SP) (iM : HM →L[ℂ] SM),
          (∀ x : HP, iP x = (WithLp.ofLp x.1).1) ∧
          (∀ x : HM, iM x = (WithLp.ofLp x.1).1) ∧
          Function.Injective iP ∧ Function.Injective iM ∧
          DenseRange iP ∧ DenseRange iM ∧
          (∀ s t, (s, t) ∈ TP.graph ↔ ∃ x : HP, iP x = s ∧ FP x = t) ∧
          (∀ s t, (s, t) ∈ TM.graph ↔ ∃ x : HM, iM x = s ∧ FM x = t) ∧
          (∀ x : ℕ → HP, (∀ n, ‖x n‖ ≤ 1) →
            ∃ (y : SP) (φ : ℕ → ℕ), StrictMono φ ∧
              Tendsto (fun n => iP (x (φ n))) atTop (𝓝 y)) ∧
          (∀ x : ℕ → HM, (∀ n, ‖x n‖ ≤ 1) →
            ∃ (y : SM) (φ : ℕ → ℕ), StrictMono φ ∧
              Tendsto (fun n => iM (x (φ n))) atTop (𝓝 y)) ∧
          ∃ (completeP : CompleteSpace SP) (completeM : CompleteSpace SM),
            letI : CompleteSpace SP := completeP;
            letI : CompleteSpace SM := completeM;
            TP.adjoint = TM ∧ TM.adjoint = TP ∧
            (
  let WP := FP.ker.map iP.toLinearMap;
  let WM := FM.ker.map iM.toLinearMap;
  let NP := WPᗮ.comap iP.toLinearMap;
  let NM := WMᗮ.comap iM.toLinearMap;
  FiniteDimensional ℂ FP.ker ∧ FiniteDimensional ℂ FM.ker ∧
  FiniteDimensional ℂ WP ∧ FiniteDimensional ℂ WM ∧
  IsClosed (WP : Set SP) ∧ IsClosed (WM : Set SM) ∧
  IsClosed (NP : Set HP) ∧ IsClosed (NM : Set HM) ∧
  IsClosed (FP.range : Set SM) ∧ IsClosed (FM.range : Set SP) ∧
  FP.rangeᗮ = WM ∧ FM.rangeᗮ = WP ∧
  FP.range = WMᗮ ∧ FM.range = WPᗮ ∧
  (∃ e : FP.ker ≃L[ℂ] WP, ∀ x : FP.ker, (e x : SP) = iP x) ∧
  (∃ e : FM.ker ≃L[ℂ] WM, ∀ x : FM.ker, (e x : SM) = iM x) ∧
  (∃ (P : HP →L[ℂ] HP) (R : FP.range →L[ℂ] HP) (B : ℝ), 0 < B ∧
    (∀ x : HP, P x ∈ FP.ker ∧ x - P x ∈ NP) ∧
    (∀ x : HP, x ∈ FP.ker → P x = x) ∧
    (∀ x : HP, P x = 0 ↔ x ∈ NP) ∧
    (∀ x : HP, x ∈ NP → ‖x‖ ≤ B * ‖FP x‖) ∧
    (∀ y : FP.range, R y ∈ NP ∧ FP (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
    (∀ x : HP, ∀ h : FP x ∈ FP.range, R ⟨FP x, h⟩ = x - P x)) ∧
  (∃ (P : HM →L[ℂ] HM) (R : FM.range →L[ℂ] HM) (B : ℝ), 0 < B ∧
    (∀ x : HM, P x ∈ FM.ker ∧ x - P x ∈ NM) ∧
    (∀ x : HM, x ∈ FM.ker → P x = x) ∧
    (∀ x : HM, P x = 0 ↔ x ∈ NM) ∧
    (∀ x : HM, x ∈ NM → ‖x‖ ≤ B * ‖FM x‖) ∧
    (∀ y : FM.range, R y ∈ NM ∧ FM (R y) = y ∧ ‖R y‖ ≤ B * ‖y‖) ∧
    (∀ x : HM, ∀ h : FM x ∈ FM.range, R ⟨FM x, h⟩ = x - P x))
            ) := by
  exact native_graphs_with_physical_range

run_cmd recordBoundary "EXACT_NATIVE_PAIRED_FREDHOLM_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativePairedDiracPhysicalFredholm
