import KnotHolonomy.ProofExecution20261113.OriginalOneSummableSequenceOfCoefficientsRepresentsBothActualEndsForTheEntirePhysicalAtlas
import KnotHolonomy.ProofExecution20261113.OriginalEveryCompactObservationMeetsOnlyTimeSlicesInOnePriorCompactBothEndCover

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open private endSlice sliceParameter slice_off_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDFiniteEndLiftVanishesNearItsActualSurface
open OriginalASDPerturbationHasItsActualSignedEndLift
open OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
open OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open private closedEndCarrier_isClosed closedEndCarrier_disjoint_surface from
  KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option maxHeartbeats 760000000
set_option maxRecDepth 157000
set_option synthInstance.maxHeartbeats 5710000
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalBothTimedEndsHaveACommonActualParameterAndClosedSpatialSupportsForAllSingleGenerators
open private openEndEmbedding from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open scoped Classical
set_option maxHeartbeats 816000000
set_option maxRecDepth 165000
open OriginalOneSummableSequenceOfCoefficientsRepresentsBothActualEndsForTheEntirePhysicalAtlas OriginalEveryCompactObservationMeetsOnlyTimeSlicesInOnePriorCompactBothEndCover
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open scoped NNReal
set_option synthInstance.maxHeartbeats 6900000
set_option maxHeartbeats 953000000
set_option maxRecDepth 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalBothTrueWeightedEndRowsHaveOneCommonSummableMajorantAtEachPhysicalObservation

universe u

theorem the_same_closed_singleton_lifts_represent_the_full_time_row_for_every_actual_observation :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < (ν : ℝ) →
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let M := Completion.Ambient disk
    let Z := fun e => Complement (ASDGeometry.endKnot (K := Knot) e)
    let loc := fun e => endSlice S.completion e
    ∀ P₀ : FamilyAt Knot,
    ∃ (time : M → Bool × ℝ) (H : ℕ → Set M),
      (∀ e r, ∀ y : Z e, time (loc e r y).val = (e, r.val)) ∧
      (∀ i, IsClosed (H i) ∧ Disjoint (H i) (range (Completion.surfaceMap disk)) ∧
        ∀ p ∈ H i, ∃ (e : Bool) (r : Completion.PositiveTime) (y : Z e),
          1 ≤ r.val ∧ p = (loc e r y).val) ∧
      (∀ K : Set M, IsCompact K →
        ∃ C : Set M, IsCompact C ∧ K ⊆ C ∧
          ∀ (e : Bool) (r : Completion.PositiveTime) (y : Z e),
          1 ≤ r.val → (loc e r y).val ∈ K →
          ∀ᶠ t in 𝓝 r, ∀ y' : Z e, (loc e t y').val ∈ C) ∧
    ∀ (old : ∀ e : Bool, IntrinsicGenerator (ASDGeometry.endKnot (K := Knot) e) → ℝ)
      (VP : ∀ e, SmoothGradientOutput ν (P₀ e))
      (cost : ℕ → ℕ → ℝ≥0),
      ∃ (Q : FamilyAt Knot) (T₀ : Bool → Perturbation →L[ℝ] Perturbation)
        (VQ : ∀ e, SmoothGradientOutput ν (Q e)),
      (∀ e : Bool, let P := P₀ e
        let R := Q e
        let T := T₀ e
        R.generator = P.generator ∧
        (∀ i, P.weight i ≤ R.weight i ∧ old e (R.generator i) ≤ R.weight i) ∧
        ‖T‖ ≤ 1 ∧
        (∀ p i, coefficient P (T p) i = coefficient R p i) ∧
        (∀ p A, seriesValue P (T p) A = seriesValue R p A) ∧
        (∀ p A, (VQ e).gradient p A = (VP e).gradient (T p) A) ∧
        (∀ (i : ℕ) (A : SmoothConnection (ASDGeometry.endKnot (K := Knot) e)),
          (VQ e).gradient (lp.single 1 i (R.weight i)) A =
            (VP e).gradient (lp.single 1 i (P.weight i)) A) ∧
        ∀ i j, j ≤ i → (cost i j : ℝ) ≤ R.weight i) ∧
      ∀ (p q : Bool → Perturbation) (cut bump : Bool → ℝ → ℝ),
      ∃ (c : ℕ → ℝ) (u v : Bool → ℕ → ℝ),
        (∀ i, 0 ≤ c i) ∧
        (∀ j, Summable (fun i => ‖c i‖ * (cost i j : ℝ))) ∧
        (∀ e : Bool,
          (∀ i, |u e i| ≤ 1 ∧ |v e i| ≤ 1 ∧
            c i * u e i = coefficient (Q e) (p e) i ∧ c i * v e i = coefficient (Q e) (q e) i)) ∧
        let path := fun e t => cut e t • p e + bump e t • q e
        ∀ (A : ℕ → E.NativeConnection) (R : ∀ m, EndRestrictionOutput S (A m)),
        ∃ Y : ℕ → ℕ → ASDClosedGraph.TwoForm E,
          (∀ m i,
            actualTimedLift S Q VQ (fun e _ => lp.single 1 i ((Q e).weight i)) (A m) (R m) (Y m i) ∧
            ∀ p : ASDGeometry.Complement S.completion, p.val ∉ H i → Y m i p = 0) ∧
          ∀ (W : ℕ → ASDClosedGraph.TwoForm E),
          (∀ m, actualTimedLift S Q VQ path (A m) (R m) (W m)) →
          ∀ (x : M) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
            (read : ℕ → ASDClosedGraph.TwoForm E → F),
            ((∀ m, read m (W m) = 0 ∧ ∀ i, read m (Y m i) = 0) ∨
              ∃ (e : Bool) (r : Completion.PositiveTime) (y : Z e)
                (hr : 1 < r.val) (g : ℕ → SU2) (J : Matrix2 →L[ℝ] F) (b : Fin 3 → ℝ),
                x = (loc e r y).val ∧
                ∀ m (π₀ : Bool → ℝ → Perturbation) (L : ASDClosedGraph.TwoForm E),
                  actualTimedLift S Q VQ π₀ (A m) (R m) L →
                  let K := ASDGeometry.endKnot (K := Knot) e
                  let G := (VQ e).gradient (π₀ e r.val) ((R m).connection e r hr)
                  let h := (g m : Matrix2)
                  read m L = J (∑ k : Fin 3, b k • (h *
                    G.val y (patchedConeFrame K (ν : ℝ) 1 y k) * star h))) →
            let e := (time x).1
            let t := (time x).2
            let row := fun m i => (cut e t * u e i + bump e t * v e i) • read m (Y m i)
            (∃ d : ℕ → ℝ, Summable d ∧ ∀ m i, ‖c i • row m i‖ ≤ d i) ∧
            ∀ m, HasSum (fun i => c i • row m i) (read m (W m)) := by
  intro Knot disk ν omega S hν E M Z loc P₀
  obtain ⟨time, H, htime, hH, hcover, hlifts⟩ :=
    one_prior_closed_support_for_each_true_atom_and_one_compact_cover_for_all_relevant_time_slices
      S hν.ne' P₀
  refine ⟨time, H, htime, hH, hcover, ?_⟩
  intro old VP cost
  obtain ⟨Q, T₀, VQ, hQ, hprofiles⟩ :=
    one_common_cost_and_one_sequence_of_coefficients_suffice_on_both_ends_for_all_approximants
      Knot ν hν old P₀ VP cost
  refine ⟨Q, T₀, VQ, hQ, ?_⟩
  intro p q cut bump
  obtain ⟨c, u, v, hc, hcost, hboth⟩ := hprofiles p q
  refine ⟨c, u, v, hc, hcost, fun e => (hboth e).1, ?_⟩
  intro path A R
  choose Y hY using fun m => hlifts Q (fun e => (hQ e).1) VQ (A m) (R m)
  refine ⟨Y, hY, ?_⟩
  intro W hW x F instF instR read hread
  rcases hread with hz | ⟨e, r, y, hr, g, J, b, hx, hloc⟩
  · intro e t row
    refine ⟨⟨fun _ => 0, summable_zero, ?_⟩, ?_⟩
    · intro m i
      simp only [row, (hz m).2 i, smul_zero, norm_zero, le_refl]
    · intro m
      simp only [row, (hz m).1, (hz m).2, smul_zero]
      exact hasSum_zero
  · have htx : time x = (e, r.val) := by rw [hx, htime]
    rw [htx]
    intro e' t row
    obtain ⟨d, hd, hseries⟩ := (hboth e).2 y (cut e r.val) (bump e r.val) J b
    have hsingle (m i : ℕ) := hloc m _ _ (hY m i).1
    refine ⟨⟨d, hd, ?_⟩, ?_⟩
    · intro m i
      unfold row
      rw [hsingle m i]
      exact (hseries (VQ e) ((R m).connection e r hr) (g m)).1 i
    · intro m
      simp only [row, hsingle m, hloc m path (W m) (hW m)]
      exact (hseries (VQ e) ((R m).connection e r hr) (g m)).2

end KnotHolonomy.ProofExecution20261113.OriginalBothTrueWeightedEndRowsHaveOneCommonSummableMajorantAtEachPhysicalObservation
