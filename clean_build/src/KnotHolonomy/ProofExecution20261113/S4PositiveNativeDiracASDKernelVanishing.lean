import KnotHolonomy.ProofExecution20261113.S4PositiveDiracSmoothCoercivity
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import Mathlib.LinearAlgebra.LinearPMap

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open _root_.Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate KnotHolonomy.ProofExecution20261113.S4RoundVolume MeasureTheory ENNReal Bundle

namespace KnotHolonomy.ProofExecution20261113.S4PositiveNativeDiracASDKernelVanishing

universe u

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B424:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c517a5fdb71e_B424_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B424" then
    IO.FS.withFile "B424_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"


private theorem closure_coercive {P N : Type u}
    [NormedAddCommGroup P] [NormedAddCommGroup N] [InnerProductSpace ℂ P]
    [InnerProductSpace ℂ N] (T : P →ₗ.[ℂ] N) (S : Set (P × N))
    (hGraph : closure S = (T.graph : Set (P × N)))
    (hSmooth : ∀ x ∈ S, (3 : ℝ) * ‖x.1‖ ^ 2 ≤ ‖x.2‖ ^ 2) :
    (∀ (s : P) (t : N), (s, t) ∈ T.graph → (3 : ℝ) * ‖s‖ ^ 2 ≤ ‖t‖ ^ 2) ∧
      (∀ s : P, (s, (0 : N)) ∈ T.graph ↔ s = 0) := by
  let coercive : Set (P × N) := {x | (3 : ℝ) * ‖x.1‖ ^ 2 ≤ ‖x.2‖ ^ 2}
  have hc : IsClosed coercive :=
    isClosed_le (continuous_const.mul (continuous_fst.norm.pow 2)) (continuous_snd.norm.pow 2)
  have hcl : closure S ⊆ coercive := closure_minimal (fun x hx => hSmooth x hx) hc
  have hbound (s : P) (t : N) (ht : (s, t) ∈ T.graph) : (3 : ℝ) * ‖s‖ ^ 2 ≤ ‖t‖ ^ 2 := by
    have hPoint : (s, t) ∈ closure S := by
      rw [hGraph]
      exact ht
    exact hcl hPoint
  refine ⟨hbound, fun s => ?_⟩
  constructor
  · intro hs
    have hsq : (3 : ℝ) * ‖s‖ ^ 2 ≤ 0 := by simpa using hbound s 0 hs
    by_contra hne
    exact (not_lt_of_ge hsq) (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hne) 2))
  · rintro rfl
    exact T.graph.zero_mem

run_cmd recordBoundary "CLOSED_GRAPH_AND_ZERO_KERNEL_READY"

theorem original_positive_native_closed_dirac_asd_vanishing :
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
  ∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
    (hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
        A (fun q => f q • t q) p v =
          f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p),
  (∀ (s t : (q : S4) → E.Fiber q),
   ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
   ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q=>Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
   ∀ (p:S4)(u:TangentSpace (𝓡 4) p),
   mvfderiv (𝓡 4) (fun q:S4=>inner ℂ (s q) (t q)) p u =
   inner ℂ (A s p u) (t p) + inner ℂ (s p) (A t p u)) →
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet),
    S4PositiveDiracSquareRoundASD.nativeRoundGaugeSelfDualAt E A hA hC a p hp = 0) →
  let VP := TwistedPlus E;
    let VM := TwistedMinus E;
    let SP := Quotient (roundL2SectionSetoid VP);
    let SM := Quotient (roundL2SectionSetoid VM);
    let μ := S4RoundVolume.roundVolume;
    let qsP := Quotient.mk (roundL2SectionSetoid VP);
    let qsM := Quotient.mk (roundL2SectionSetoid VM);
    ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
      letI : NormedAddCommGroup SP := gSP;
      letI : NormedAddCommGroup SM := gSM;
      letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
      letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
      letI : InnerProductSpace ℂ SP := iSP;
      letI : InnerProductSpace ℂ SM := iSM;
    ∀ TP : SP →ₗ.[ℂ] SM,
      (∀ s : RoundL2Raw VP, ‖qsP s‖ ^ 2 = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) →
      (∀ t : RoundL2Raw VM, ‖qsM t‖ ^ 2 = ∫ p : S4, ‖t.1 p‖ ^ 2 ∂μ) →
      let smoothDiracP := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
        ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)};
      closure smoothDiracP = (TP.graph : Set (SP × SM)) →
      (∀ (s : SP) (t : SM), (s, t) ∈ TP.graph → (3 : ℝ) * ‖s‖ ^ 2 ≤ ‖t‖ ^ 2) ∧
      (∀ s : SP, (s, (0 : SM)) ∈ TP.graph ↔ s = 0) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  dsimp only
  intro hA hC hUnitary hASD gSP gSM
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let SP := Quotient (roundL2SectionSetoid VP)
  let SM := Quotient (roundL2SectionSetoid VM)
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro TP hNormP hNormM hGraph
  let μ := S4RoundVolume.roundVolume
  let qsP := Quotient.mk (roundL2SectionSetoid VP)
  let qsM := Quotient.mk (roundL2SectionSetoid VM)
  let smoothGraph : Set (SP × SM) := {x | ∃ (s : RoundL2Raw VP) (t : RoundL2Raw VM),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) ∧
      (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qsP s, qsM t)}
  change closure smoothGraph = (TP.graph : Set (SP × SM)) at hGraph
  have hSmooth (x : SP × SM) (hx : x ∈ smoothGraph) :
      (3 : ℝ) * ‖x.1‖ ^ 2 ≤ ‖x.2‖ ^ 2 := by
    obtain ⟨s, t, hs, ht, rfl⟩ := hx
    change (3 : ℝ) * ‖qsP s‖ ^ 2 ≤ ‖qsM t‖ ^ 2
    rw [hNormP s, hNormM t]
    have hIntegral :
        (∫ p : S4, ‖t.1 p‖ ^ 2 ∂μ) =
          ∫ p : S4, ‖S4TwistedDirac.diracPlus E A s.1 p‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ht] with p hp
      rw [hp]
    rw [hIntegral]
    exact (S4PositiveDiracSmoothCoercivity.twistedPlus_smooth_energy_and_coercive_of_roundASD
      E A hA hC hUnitary hASD s.1 hs).2.2.2
  exact closure_coercive TP smoothGraph hGraph hSmooth

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4PositiveNativeDiracASDKernelVanishing
