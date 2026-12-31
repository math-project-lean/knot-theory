import KnotHolonomy.ProofExecution20261021.Task0304ActualPointSupportNeighborhoodH3
import Mathlib.Topology.Compactness.Compact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCompactLocalZeroBallCover

private abbrev LiftedSpace : Type u := ULift.{u} (EuclideanSpace ℝ (Fin 3))
private abbrev coefficient : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev supportPair (S : Set LiftedSpace.{u}) :=
  KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
    LiftedSpace.{u} S

private def openBall (x : LiftedSpace.{u}) (ε : ℝ) : Set LiftedSpace.{u} :=
  Set.ofPred (fun p => dist p.down x.down < ε)

private def closedBall (x : LiftedSpace.{u}) (ε : ℝ) : Set LiftedSpace.{u} :=
  Set.ofPred (fun p => dist p.down x.down ≤ ε)

/-- This packet keeps the single point map selected by M697, and only forgets
its intermediate open-neighborhood witnesses.  It never reselects that map for z. -/
private theorem actual_point_ball_packet (K : Set LiftedSpace.{u}) (x : ↥K) :
    ∃ rPoint : (supportPair Kᶜ).chainComplex (C := ModuleCat.{u} ℚ) coefficient ⟶
        (supportPair (Set.ofPred (fun p : LiftedSpace.{u} => p ≠ x.val))).chainComplex
          (C := ModuleCat.{u} ℚ) coefficient,
      (supportPair Kᶜ).chainComplexπ (C := ModuleCat.{u} ℚ) coefficient ≫ rPoint =
        (supportPair (Set.ofPred (fun p : LiftedSpace.{u} => p ≠ x.val))).chainComplexπ
          (C := ModuleCat.{u} ℚ) coefficient ∧
      ∀ z : ((supportPair Kᶜ).chainComplex (C := ModuleCat.{u} ℚ) coefficient).homology
          (C := ModuleCat.{u} ℚ) 3,
        (HomologicalComplex.homologyMap rPoint 3).hom z = 0 →
        ∃ ε : ℝ, 0 < ε ∧ IsClosed (closedBall x.val ε) ∧
          ∃ rB : (supportPair Kᶜ).chainComplex (C := ModuleCat.{u} ℚ) coefficient ⟶
              (supportPair (K ∩ closedBall x.val ε)ᶜ).chainComplex
                (C := ModuleCat.{u} ℚ) coefficient,
            (supportPair Kᶜ).chainComplexπ (C := ModuleCat.{u} ℚ) coefficient ≫ rB =
              (supportPair (K ∩ closedBall x.val ε)ᶜ).chainComplexπ
                (C := ModuleCat.{u} ℚ) coefficient ∧
            (HomologicalComplex.homologyMap rB 3).hom z = 0 := by
  obtain ⟨rPoint, hπ, hlocal⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualPointSupportNeighborhoodH3.actual_point_support_neighborhood_h3
      K x.val x.property
  refine ⟨rPoint, hπ, ?_⟩
  intro z hz
  obtain ⟨U, _hU, _hxU, rU, _hπU, _hzU, ε, hε, hclosed, _hBU, rB, hπB, hzB⟩ :=
    hlocal z hz
  exact ⟨ε, hε, hclosed, rB, hπB, hzB⟩

/-- Compactness is used only for a finite subcover of the actual open balls.
No Nonempty K is needed: the indexed cover and all choices allow an empty domain. -/
private theorem actual_finite_open_ball_cover
    (K : Set LiftedSpace.{u}) (hK : IsCompact K)
    (ε₀ : ↥K → ℝ) (hε₀ : ∀ x : ↥K, 0 < ε₀ x) :
    ∃ s : Finset ↥K,
      K ⊆ ⋃ i : ↥s, openBall i.val.val (ε₀ i.val) := by
  classical
  let O : ↥K → Set LiftedSpace.{u} := fun x => openBall x.val (ε₀ x)
  have hO : ∀ x : ↥K, IsOpen (O x) := by
    intro x
    change IsOpen ((ULift.down : LiftedSpace.{u} → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      Metric.ball x.val.down (ε₀ x))
    exact (continuous_uliftDown : Continuous
      (ULift.down : LiftedSpace.{u} → EuclideanSpace ℝ (Fin 3))).isOpen_preimage
        _ Metric.isOpen_ball
  have hcover : K ⊆ ⋃ x : ↥K, O x := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    change dist p.down p.down < ε₀ ⟨p, hp⟩
    simpa only [dist_self] using hε₀ ⟨p, hp⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO hcover
  refine ⟨s, ?_⟩
  intro p hp
  rcases Set.mem_iUnion₂.mp (hs hp) with ⟨x, hxs, hpx⟩
  refine Set.mem_iUnion.mpr ⟨⟨x, hxs⟩, ?_⟩
  exact hpx

/-- One point-map family precedes every class.  Compactness supplies only a
finite cover whose closed-support restriction maps kill that same class. -/
theorem actual_compact_local_zero_ball_cover :
let E := EuclideanSpace ℝ (Fin 3)
let X : Type u := ULift.{u} E
let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
∀ (K : Set X), IsCompact K →
  let PK :=
    KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
      X Kᶜ
  ∃ rPoint : (x : ↥K) →
      PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
        (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
          X (Set.ofPred (fun p : X => p ≠ x.val))).chainComplex (C := ModuleCat.{u} ℚ) R,
    (∀ x : ↥K, PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rPoint x =
      (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
        X (Set.ofPred (fun p : X => p ≠ x.val))).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
    ∀ z : (PK.chainComplex (C := ModuleCat.{u} ℚ) R).homology
        (C := ModuleCat.{u} ℚ) 3,
      (∀ x : ↥K, (HomologicalComplex.homologyMap (rPoint x) 3).hom z = 0) →
      ∃ s : Finset ↥K, ∃ ε : ↥s → ℝ,
        (∀ i : ↥s, 0 < ε i) ∧
        (K ⊆ ⋃ i : ↥s, Set.ofPred (fun p : X =>
          dist p.down i.val.val.down < ε i)) ∧
        (∀ i : ↥s, IsClosed (Set.ofPred (fun p : X =>
          dist p.down i.val.val.down ≤ ε i))) ∧
        ∃ rB : (i : ↥s) →
            PK.chainComplex (C := ModuleCat.{u} ℚ) R ⟶
              (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
                X (K ∩ Set.ofPred (fun p : X =>
                  dist p.down i.val.val.down ≤ ε i))ᶜ).chainComplex (C := ModuleCat.{u} ℚ) R,
          (∀ i : ↥s, PK.chainComplexπ (C := ModuleCat.{u} ℚ) R ≫ rB i =
            (KnotHolonomy.ProofExecution20261021.Task0304ActualSingularRelativePair.actualSingularPair
              X (K ∩ Set.ofPred (fun p : X =>
                dist p.down i.val.val.down ≤ ε i))ᶜ).chainComplexπ (C := ModuleCat.{u} ℚ) R) ∧
          ∀ i : ↥s, (HomologicalComplex.homologyMap (rB i) 3).hom z = 0 := by
  classical
  dsimp only
  intro K hK
  have hPoint := fun x : ↥K => actual_point_ball_packet K x
  choose rPoint hπ hlocal using hPoint
  refine ⟨rPoint, hπ, ?_⟩
  intro z hzero
  have hBall := fun x : ↥K => hlocal x z (hzero x)
  choose ε₀ hε₀ hclosed rB hπB hzB using hBall
  obtain ⟨s, hs⟩ := actual_finite_open_ball_cover K hK ε₀ hε₀
  refine ⟨s, (fun i => ε₀ i.val), ?_, ?_, ?_, (fun i => rB i.val), ?_, ?_⟩
  · intro i
    exact hε₀ i.val
  · exact hs
  · intro i
    exact hclosed i.val
  · intro i
    exact hπB i.val
  · intro i
    exact hzB i.val

end KnotHolonomy.ProofExecution20261021.Task0304ActualCompactLocalZeroBallCover
