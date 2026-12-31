import KnotHolonomy.ProofExecution20261113.OriginalSameNormalVectorGivesMatchingCorrectedPotentials

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport
open CompletionOrientedNormalFrame OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open OriginalNormalFrameTransitionReadsItsSourceAngle
open OriginalSameNormalVectorGivesMatchingCorrectedPotentials

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalNormalAgreementSurvivesComplexMultiplication

theorem the_physical_normal_agreement_survives_complex_multiplication :
∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d)
    (p : PuncturedSource d), p ∈ goodCorePatch d a → p ∈ goodCorePatch d b →
    let M := frameTransition d a b (Completion.surfaceCore d p)
    let g := (⟨M 0 0, M 1 0⟩ : ℂ)
    let V := fun (c : Completion.Surface d) (z : ℂ) =>
      normalVector d c (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr z)
    ‖g‖ = 1 ∧
    (∀ z₁ z₂ : ℂ, V a z₁ = V b z₂ ↔ z₁ = g * z₂) ∧
    (∀ z₁ z₂ w : ℂ, V a z₁ = V b z₂ → V a (z₁ * w) = V b (z₂ * w)) ∧
    (∀ z₁ z₂ w : ℂ, w ≠ 0 → (V a (z₁ / w) = V b (z₂ / w) ↔ V a z₁ = V b z₂)) ∧
    ∀ z₁ z₂ w : ℂ, w ≠ 0 → V a z₁ = V b (z₂ / w) → V a (z₁ * w) = V b z₂ := by
  intro K d a b p ha hb M g V
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let W := goodCorePatch d a ∩ goodCorePatch d b
  have hp : p ∈ W := ⟨ha,hb⟩
  obtain ⟨ho,_,hunit,_⟩ := the_normal_frame_transition_reads_its_source_angle d a b
  have hn : ‖g‖ = 1 := hunit p hp
  have hg : g ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hrot (z : ℂ) : V b z = V a (g * z) := by
    by_cases hz : z = 0
    · simp [V,hz]
    have h := the_same_normal_vector_gives_matching_corrected_potentials d a b W
      (fun _ => g * z) (fun _ => z) ho (Set.Subset.refl W)
      contMDiffOn_const (fun _ _ => mul_ne_zero hg hz) contMDiffOn_const (fun _ _ => hz)
    exact ((h.1 p hp).mpr rfl).symm
  have hloc : Completion.surfaceCore d p ∈ (surfaceChart d a).target := ha
  rw [(surfaceChart_spec d a).1] at hloc
  have hi : Injective (normalVector d a (Completion.surfaceCore d p)) :=
    Function.LeftInverse.injective (g := normalCoordinates d a (Completion.surfaceCore d p))
      (normalCoordinates_spec d a (Completion.surfaceCore d p) hloc).1
  have hinj : Injective (V a) := fun _ _ he => Complex.orthonormalBasisOneI.repr.injective (hi he)
  have hiff (z₁ z₂ : ℂ) : V a z₁ = V b z₂ ↔ z₁ = g * z₂ := by
    rw [hrot z₂, hinj.eq_iff]
  have hmul (z₁ z₂ w : ℂ) (h : V a z₁ = V b z₂) : V a (z₁ * w) = V b (z₂ * w) := by
    apply (hiff _ _).mpr
    rw [(hiff _ _).mp h, mul_assoc]
  refine ⟨hn, hiff, hmul, ?_, ?_⟩
  · intro z₁ z₂ w hw
    constructor
    · intro h
      simpa only [div_mul_cancel₀ _ hw] using hmul _ _ w h
    · intro h
      simpa only [div_eq_mul_inv] using hmul _ _ w⁻¹ h
  · intro z₁ z₂ w hw h
    simpa only [div_mul_cancel₀ _ hw] using hmul _ _ w h

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d)
    (p : PuncturedSource d), p ∈ goodCorePatch d a → p ∈ goodCorePatch d b →
    let M := frameTransition d a b (Completion.surfaceCore d p)
    let g := (⟨M 0 0, M 1 0⟩ : ℂ)
    let V := fun (c : Completion.Surface d) (z : ℂ) =>
      normalVector d c (Completion.surfaceCore d p) (Complex.orthonormalBasisOneI.repr z)
    ‖g‖ = 1 ∧
    (∀ z₁ z₂ : ℂ, V a z₁ = V b z₂ ↔ z₁ = g * z₂) ∧
    (∀ z₁ z₂ w : ℂ, V a z₁ = V b z₂ → V a (z₁ * w) = V b (z₂ * w)) ∧
    (∀ z₁ z₂ w : ℂ, w ≠ 0 → (V a (z₁ / w) = V b (z₂ / w) ↔ V a z₁ = V b z₂)) ∧
    ∀ z₁ z₂ w : ℂ, w ≠ 0 → V a z₁ = V b (z₂ / w) → V a (z₁ * w) = V b z₂ := the_physical_normal_agreement_survives_complex_multiplication

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalNormalAgreementSurvivesComplexMultiplication
