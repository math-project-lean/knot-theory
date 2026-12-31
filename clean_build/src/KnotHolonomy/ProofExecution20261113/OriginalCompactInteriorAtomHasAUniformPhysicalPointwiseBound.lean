import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorAtomHasAUniformPhysicalPointwiseBound

universe u

private theorem boundedCompactRead
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDClosedGraph.TwoForm S.bundle) (L : Set (P S)),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (fun q => (T q).toContinuousMultilinearMap) →
      IsCompact L → (∀ q ∉ L, T q = 0) →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ q, ‖readOriginalFullCurvature S T q‖ ≤ D := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.completion.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro T L hT hL hOff
  let B := fun q => (T q).toContinuousMultilinearMap
  have hZero (q : P S) (hq : q ∉ L) : B q = 0 := by simp [B, hOff q hq]
  have hRead : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) B 0 =
      readOriginalFullCurvature S T := by
    funext q
    apply WithLp.ofLp_injective 2
    funext ix
    simp only [readOriginalFullCurvature, CovariantSobolev.weightedJet,
      CovariantWeakSobolev.weightedTensor, CovariantSobolev.jetAt,
      CovariantSobolev.iteratedCovariantJet, FiberBundle.extend_apply_self, B]
    rfl
  have hc := actual_original_native_smooth_jet_norm_continuous S.bundle S.adjoint
    S.metricData.metric S.reference.val.val S.nativeAdjoint ASDDomains.coefficientBasis B hT 0
  rw [hRead] at hc
  obtain ⟨D, hD⟩ := hL.bddAbove_image hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro q
  by_cases hq : q ∈ L
  · exact (hD ⟨q, hq, rfl⟩).trans (le_max_left _ _)
  · rw [← hRead, actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      B L hL.isClosed hZero 0 q hq, norm_zero]
    exact le_max_right _ _

theorem the_same_actual_compact_interior_atom_is_bounded_pointwise_before_the_connection_is_chosen :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
    ∀ X : Atom S, ∃ C : ℝ≥0, ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (T : ASDClosedGraph.TwoForm S.bundle),
      fixedPhysicalAtomRead S X A T →
      ∀ q, ‖readOriginalFullCurvature S T q‖ ≤ (C : ℝ) := by
  classical
  intro Knot disk ν omega S hG hFrames X
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨_, _, _, _, _, _, _, _, g₀, hg₀, _⟩ :=
    the_same_actual_compact_interior_holonomy_atom_has_its_original_native_energy
      S hG hFrames X S.reference
  let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
  let j₁ (q : P S) := (U q).symm actualUnitAdjointModel
  let Ω₁ := localBodyAtom S X.ζ X.η j₁
  have hNativej₁ (q : P S) (hq : q ∈ tsupport X.ζ) :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,V)) ∞
        (fun p => (⟨p,j₁ p⟩ : TotalSpace V (ASDAdjoint.Fiber S.bundle))) q :=
    normalizedActualAdjoint_inverse_smoothAt S.bundle S.adjoint
      X.frameChart q (X.actualOutput_in_normalizing_chart hq)
      (fun _ => actualUnitAdjointModel) contMDiffAt_const
  have hOff (q : P S) (hq : q ∉ tsupport X.ζ) : Ω₁ q = 0 := by
    have hz : X.ζ q = 0 := Function.notMem_support.mp fun ht => hq (subset_closure ht)
    exact actualInChartAtom_zero S X.ζ X.η j₁ q hz
  obtain ⟨D, hD, hbound⟩ := boundedCompactRead S Ω₁ (tsupport X.ζ)
    (sameNativeBodyAtom_smooth_from_actual_local_scalar_and_adjoint S X j₁ hNativej₁)
    X.compactζ.isCompact hOff
  refine ⟨⟨‖X.Φ g₀‖ * D, mul_nonneg (norm_nonneg _) hD⟩, ?_⟩
  intro A T hT q
  obtain ⟨χ, ψ, hLie, hA, _, _, _, _, ht⟩ := hT
  let c := extChartAt (𝓡 4) X.baseChart
  let H := fun (p : P S) i => curveHolonomy (𝓡 4) (plateauMatrix S.bundle X.frameChart χ ψ A)
    hLie hA (fun t => X.Q i (c p,t)) (X.smoothSlices i (c p))
  let j (p : P S) := (U p).symm (X.Φ (H p))
  have hEq : T = localBodyAtom S X.ζ X.η j := ht
  rw [hEq]
  have hmaj := actualInnerAtom_pointwise_majorized_by_same_scalar_form S X.ζ X.η j j₁
    ‖X.Φ g₀‖ (norm_nonneg _)
    (fun p => (LinearIsometryEquiv.norm_map _ _).trans_le (hg₀ (H p)))
    (fun p => (LinearIsometryEquiv.norm_map _ _).trans actualUnitAdjointModel_norm) q
  exact hmaj.trans (mul_le_mul_of_nonneg_left (hbound q) (norm_nonneg _))

end KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorAtomHasAUniformPhysicalPointwiseBound
