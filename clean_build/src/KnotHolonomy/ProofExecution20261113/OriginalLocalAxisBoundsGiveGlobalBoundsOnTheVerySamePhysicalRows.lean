import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
set_option maxHeartbeats 9500000
open KnotHolonomy.Family.KnotComplement

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows

theorem the_same_continuous_smooth_physical_difference_is_bounded_and_square_integrable_from_local_axis_control :
  ∀ (K : Representative) (ν : ℕ), 0 < (ν : ℝ) →
    ∀ (A B : SmoothConnection K),
    let μ := patchedConeMeasure K (ν : ℝ)
    let a := fun p => formRows ν A p - formRows ν B p
    Continuous a ∧
    ((∀ z : UnitS3, z ∈ Set.range K →
      ∃ (O : Set UnitS3) (C : ℝ), IsOpen O ∧ z ∈ O ∧ 0 ≤ C ∧
        ∀ p : Complement K, p.val ∈ O → ‖a p‖ ≤ C) →
      ∃ M : ℝ, 0 ≤ M ∧ (∀ p, ‖a p‖ ≤ M) ∧ MemLp a 2 μ ∧ MemLp a ⊤ μ) := by
  intro K ν hν A B μ a
  have hrows (Z : SmoothConnection K) : Continuous (formRows ν Z) := by
    have hc (i : Fin 3) : Continuous (fun p => Z.val p (patchedConeFrame K (ν : ℝ) 1 p i)) :=
      (Z.property.2.comp (patchedConeFrame_contMDiff K hν.ne' 1 i)).continuous
    unfold formRows traceRows
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 2 × Fin 2 => ℂ)).comp ?_
    apply continuous_pi
    intro j
    exact ((hc j.1).matrix_elem j.2.1 j.2.2).const_smul ((Real.sqrt 2)⁻¹)
  have ha : Continuous a := (hrows A).sub (hrows B)
  refine ⟨ha, ?_⟩
  intro haxis
  have hv : Topology.IsOpenEmbedding (Subtype.val : Complement K → UnitS3) :=
    (complement_isOpen K).isOpenEmbedding_subtypeVal
  have hl (z : UnitS3) : ∃ (O : Set UnitS3) (C : ℝ), IsOpen O ∧ z ∈ O ∧ 0 ≤ C ∧
      ∀ p : Complement K, p.val ∈ O → ‖a p‖ ≤ C := by
    by_cases hz : z ∈ Set.range K
    · exact haxis z hz
    let p : Complement K := ⟨z, hz⟩
    let V := {y : Complement K | ‖a y‖ < ‖a p‖ + 1}
    have hV : IsOpen V := isOpen_lt ha.norm continuous_const
    refine ⟨Subtype.val '' V, ‖a p‖ + 1, hv.isOpenMap _ hV, ⟨p, lt_add_one ‖a p‖, rfl⟩,
      add_nonneg (norm_nonneg _) zero_le_one, ?_⟩
    rintro q ⟨w, hw, he⟩
    have heq : w = q := Subtype.ext he
    rw [← heq]
    exact le_of_lt hw
  have hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Complement K, p.val ∈ (Set.univ : Set UnitS3) →
      ‖a p‖ ≤ M := by
    refine (isCompact_univ : IsCompact (Set.univ : Set UnitS3)).induction_on
      (p := fun S => ∃ M : ℝ, 0 ≤ M ∧ ∀ p : Complement K, p.val ∈ S → ‖a p‖ ≤ M) ?_ ?_ ?_ ?_
    · exact ⟨0, le_rfl, fun _ hp => False.elim hp⟩
    · rintro S T hST ⟨M, hM, hm⟩
      exact ⟨M, hM, fun p hp => hm p (hST hp)⟩
    · rintro S T ⟨M, hM, hm⟩ ⟨N, _, hn⟩
      refine ⟨max M N, hM.trans (le_max_left _ _), ?_⟩
      intro p hp
      rcases hp with h | h
      · exact (hm p h).trans (le_max_left _ _)
      · exact (hn p h).trans (le_max_right _ _)
    · intro z _
      obtain ⟨O, C, hO, hz, hC, hbound⟩ := hl z
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz), C, hC, hbound⟩
  obtain ⟨M, hM, hm⟩ := hb
  have h (p : Complement K) : ‖a p‖ ≤ M := hm p (Set.mem_univ _)
  let _ : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  exact ⟨M, hM, h, MemLp.of_bound ha.aestronglyMeasurable M (Eventually.of_forall h),
    memLp_top_of_bound ha.aestronglyMeasurable M (Eventually.of_forall h)⟩

end KnotHolonomy.ProofExecution20261113.OriginalLocalAxisBoundsGiveGlobalBoundsOnTheVerySamePhysicalRows
