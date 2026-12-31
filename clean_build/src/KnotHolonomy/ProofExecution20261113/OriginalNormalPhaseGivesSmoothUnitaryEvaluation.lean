import KnotHolonomy.ProofExecution20261113.OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel
import Mathlib.Analysis.Calculus.ContDiff.WithLp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint

open OriginalInverseDeckGaugeActsUnitarilyOnTheActualModel
open KnotHolonomy.Dots.Development.ReferenceConnection

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseGivesSmoothUnitaryEvaluation

/-- The totalized phase agrees locally with the radial unit on the punctured
plane. Taking its negative weight involves no choice of arg. -/
private theorem smoothWeights (ell : ℕ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Model 4 =>
      ((CompatibleCover.normalPhase (ASDGeometry.normalProjection x) ^ ell : Circle) : ℂ)) z ∧
    ContDiffAt ℝ ∞ (fun x : Model 4 =>
      (((CompatibleCover.normalPhase (ASDGeometry.normalProjection x) ^ ell)⁻¹ :
        Circle) : ℂ)) z := by
  let w := ASDGeometry.normalProjection z
  have hRadial : ContDiffAt ℝ ∞
      (fun y : Model 2 => normalComplexCLM (NormalCone.radialUnit y)) w :=
    normalComplexCLM.contDiff.contDiffAt.comp w (NormalCone.radialUnit_contDiffAt hz)
  have hPhase : ContDiffAt ℝ ∞
      (fun y : Model 2 => (CompatibleCover.normalPhase y : ℂ)) w := by
    apply hRadial.congr_of_eventuallyEq
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds
      (show w ≠ 0 from hz)] with y hy
    exact CompatibleCover.normalPhase_coe hy
  have hPull : ContDiffAt ℝ ∞
      (fun x : Model 4 => (CompatibleCover.normalPhase (ASDGeometry.normalProjection x) : ℂ))
      z :=
    hPhase.comp (f := fun x : Model 4 => ASDGeometry.normalProjection x)
      (g := fun y : Model 2 => (CompatibleCover.normalPhase y : ℂ))
      z ASDGeometry.normalProjection.contDiff.contDiffAt
  have hPositive : ContDiffAt ℝ ∞ (fun x : Model 4 =>
      ((CompatibleCover.normalPhase (ASDGeometry.normalProjection x) ^ ell : Circle) : ℂ))
      z := by
    simp only [Circle.coe_pow]
    exact hPull.pow ell
  refine ⟨hPositive, ?_⟩
  simp only [Circle.coe_inv]
  exact hPositive.inv (Circle.coe_ne_zero _)

/-- Evaluate both weights on the product. The second variable varies in
the complex Euclidean space, with differentiability over the reals. -/
private theorem weightedProducts (ell : ℕ) (z : Model 4) (v : SU2Model)
    (hz : ASDGeometry.normalProjection z ≠ 0) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
      ((CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1) ^ ell : Circle) :
        ℂ) * p.2 i) (z, v) ∧
    ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
      (((CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1) ^ ell)⁻¹ :
        Circle) : ℂ) * p.2 i) (z, v) := by
  obtain ⟨hPos, hNeg⟩ := smoothWeights ell z hz
  have hBase : ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model => p.1) (z, v) :=
    contDiffAt_fst
  have hFiber : ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model => p.2) (z, v) :=
    contDiffAt_snd
  have hCoord : ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model => p.2 i) (z, v) :=
    (contDiffAt_piLp 2).mp hFiber i
  have hp := hPos.comp (f := fun p : Model 4 × SU2Model => p.1)
    (g := fun x : Model 4 =>
      ((CompatibleCover.normalPhase (ASDGeometry.normalProjection x) ^ ell : Circle) : ℂ))
    (z, v) hBase
  have hn := hNeg.comp (f := fun p : Model 4 × SU2Model => p.1)
    (g := fun x : Model 4 =>
      (((CompatibleCover.normalPhase (ASDGeometry.normalProjection x) ^ ell)⁻¹ : Circle) : ℂ))
    (z, v) hBase
  exact ⟨hp.mul hCoord, hn.mul hCoord⟩

/-- Read the same two products in opposite orders for the two directions. -/
private theorem smoothEvaluation (ell : ℕ)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1)
    (hInv : ∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1)
    (z : Model 4) (v : SU2Model) (hz : ASDGeometry.normalProjection z ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
      U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2) (z, v) ∧
    ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
      (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1))).symm p.2)
      (z, v) := by
  obtain ⟨hp₀, hn₀⟩ := weightedProducts ell z v hz 0
  obtain ⟨hp₁, hn₁⟩ := weightedProducts ell z v hz 1
  constructor
  · apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i
    · apply hn₀.congr_of_eventuallyEq
      exact Eventually.of_forall fun p =>
        (hU (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2).1
    · apply hp₁.congr_of_eventuallyEq
      exact Eventually.of_forall fun p =>
        (hU (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2).2
  · apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i
    · apply hp₀.congr_of_eventuallyEq
      exact Eventually.of_forall fun p =>
        (hInv (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2).1
    · apply hn₁.congr_of_eventuallyEq
      exact Eventually.of_forall fun p =>
        (hInv (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2).2

/-- The ordered first line is preserved in both directions. -/
private theorem firstLine (ell : ℕ)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1)
    (c : Circle) (v : SU2Model) :
    U c (WithLp.toLp 2 ![v 0, 0]) = WithLp.toLp 2 ![U c v 0, 0] ∧
    (U c).symm (WithLp.toLp 2 ![v 0, 0]) = WithLp.toLp 2 ![(U c).symm v 0, 0] := by
  let P : SU2Model → SU2Model := fun x => WithLp.toLp 2 ![x 0, 0]
  have hComm : ∀ x : SU2Model, U c (P x) = P (U c x) := by
    intro x
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · change U c (P x) 0 = U c x 0
      exact (hU c (P x)).1.trans (hU c x).1.symm
    · change U c (P x) 1 = 0
      rw [(hU c (P x)).2]
      exact mul_zero _
  refine ⟨hComm v, ?_⟩
  change (U c).symm (P v) = P ((U c).symm v)
  apply (U c).injective
  rw [hComm ((U c).symm v), LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The actual deck rotation fixes the tangential pair. Transport in the
normal plane preserves the radius and is killed by the integer angle map. -/
private theorem deckProjections (ν : ℕ) (hν : 0 < ν) (k : ℤ) (z : Model 4) :
    ASDGeometry.normalProjection (deckCoordinates ν k z) =
      CompatibleCover.normalRotation (deckCircle ν k) (ASDGeometry.normalProjection z) ∧
    ASDGeometry.tangentialProjection (deckCoordinates ν k z) =
      ASDGeometry.tangentialProjection z ∧
    ASDGeometry.normalUniformizingCoordinates ν (deckCoordinates ν k z) =
      ASDGeometry.normalUniformizingCoordinates ν z := by
  have hRoot : (deckCircle ν k) ^ ν = 1 := by
    have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
    unfold deckCircle
    rw [← Circle.exp_natCast_mul]
    have hAngle : (ν : ℝ) * (2 * Real.pi * (k : ℝ) / (ν : ℝ)) =
        2 * Real.pi * (k : ℝ) := by field_simp [hn]
    rw [hAngle, Circle.exp_two_pi_mul_int]
  let y := CompatibleCover.normalRotation (deckCircle ν k) (ASDGeometry.normalProjection z)
  have hN : ASDGeometry.normalProjection (deckCoordinates ν k z) = y := by
    change ASDGeometry.normalProjection
      (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion y) = y
    ext i
    fin_cases i <;>
      simp [ASDGeometry.normalProjection, ASDGeometry.tangentialProjection,
        ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
  have hT : ASDGeometry.tangentialProjection (deckCoordinates ν k z) =
      ASDGeometry.tangentialProjection z := by
    change ASDGeometry.tangentialProjection
      (ASDGeometry.tangentialProjection z + ASDGeometry.normalInclusion y) = _
    ext i
    fin_cases i <;>
      simp [ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
        EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  refine ⟨hN, hT, ?_⟩
  unfold ASDGeometry.normalUniformizingCoordinates
  rw [hT, hN, show NormalCone.coverMap ν y =
    NormalCone.coverMap ν (ASDGeometry.normalProjection z) from
      CompatibleCover.coverMap_deck ν (deckCircle ν k) hRoot _]

/-- Composition order matters when the lifted frame is inverted. The
negative character acts first on the vector in that direction. -/
private theorem rotatedEvaluation (ν ell : ℕ)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hMul : ∀ c d : Circle, U (c * d) = (U d).trans (U c))
    (hDeck : ∀ (k : ℤ) (v : SU2Model),
      U (deckCircle ν k) v = deckUnitaryAction ν ell k v)
    (hDeckInv : ∀ (k : ℤ) (v : SU2Model),
      (U (deckCircle ν k)).symm v = deckUnitaryAction ν ell (-k) v)
    (k : ℤ) (z : Model 4)
    (hN : ASDGeometry.normalProjection (deckCoordinates ν k z) =
      CompatibleCover.normalRotation (deckCircle ν k) (ASDGeometry.normalProjection z))
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.normalProjection (deckCoordinates ν k z) ≠ 0 ∧
    CompatibleCover.normalPhase (ASDGeometry.normalProjection (deckCoordinates ν k z)) =
      deckCircle ν k * CompatibleCover.normalPhase (ASDGeometry.normalProjection z) ∧
    (∀ v : SU2Model,
      U (CompatibleCover.normalPhase (ASDGeometry.normalProjection (deckCoordinates ν k z))) v =
        deckUnitaryAction ν ell k
          (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection z)) v)) ∧
    (∀ v : SU2Model,
      (U (CompatibleCover.normalPhase
        (ASDGeometry.normalProjection (deckCoordinates ν k z)))).symm v =
        (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection z))).symm
          (deckUnitaryAction ν ell (-k) v)) := by
  rw [hN, CompatibleCover.normalPhase_rotation (deckCircle ν k) hz, hMul]
  refine ⟨CompatibleCover.normalRotation_ne_zero _ hz, rfl, ?_, ?_⟩
  · intro v
    exact hDeck k _
  · intro v
    exact congrArg
      (fun w => (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection z))).symm w)
      (hDeckInv k v)

theorem normalPhaseGivesSmoothUnitaryEvaluation :
∀ (ν ell : ℕ), 0 < ν →
    ∃ U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model,
      (∀ (c : Circle) (v : SU2Model),
        U c v = WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          ((CompatibleCover.deckGauge ell c :
            KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) i j) * v j)) ∧
      (∀ (c : Circle) (v : SU2Model),
        U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
        U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) ∧
      (∀ (c : Circle) (v : SU2Model),
        (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
        (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) ∧
      (∀ (c : Circle) (v : SU2Model),
        U c (WithLp.toLp 2 ![v 0, 0]) = WithLp.toLp 2 ![U c v 0, 0] ∧
        (U c).symm (WithLp.toLp 2 ![v 0, 0]) = WithLp.toLp 2 ![(U c).symm v 0, 0]) ∧
      (∀ (z : Model 4) (v : SU2Model), ASDGeometry.normalProjection z ≠ 0 →
        ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
          U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1)) p.2) (z, v) ∧
        ContDiffAt ℝ ∞ (fun p : Model 4 × SU2Model =>
          (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection p.1))).symm p.2)
          (z, v)) ∧
      (∀ (k : ℤ) (z : Model 4),
        ASDGeometry.normalProjection (deckCoordinates ν k z) =
          CompatibleCover.normalRotation (deckCircle ν k) (ASDGeometry.normalProjection z) ∧
        ASDGeometry.tangentialProjection (deckCoordinates ν k z) =
          ASDGeometry.tangentialProjection z ∧
        ASDGeometry.normalUniformizingCoordinates ν (deckCoordinates ν k z) =
          ASDGeometry.normalUniformizingCoordinates ν z) ∧
      (∀ (k : ℤ) (z : Model 4), ASDGeometry.normalProjection z ≠ 0 →
        ASDGeometry.normalProjection (deckCoordinates ν k z) ≠ 0 ∧
        CompatibleCover.normalPhase (ASDGeometry.normalProjection (deckCoordinates ν k z)) =
          deckCircle ν k * CompatibleCover.normalPhase (ASDGeometry.normalProjection z) ∧
        (∀ v : SU2Model,
          U (CompatibleCover.normalPhase (ASDGeometry.normalProjection (deckCoordinates ν k z))) v =
            deckUnitaryAction ν ell k
              (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection z)) v)) ∧
        (∀ v : SU2Model,
          (U (CompatibleCover.normalPhase
            (ASDGeometry.normalProjection (deckCoordinates ν k z)))).symm v =
            (U (CompatibleCover.normalPhase (ASDGeometry.normalProjection z))).symm
              (deckUnitaryAction ν ell (-k) v))) := by
  intro ν ell hν
  obtain ⟨U, hMatrix, hU, hInv, _hOne, hMul, _hInverse, _hSquare, _hPower,
    hDeck, hDeckInv, _hRest⟩ :=
    inverseDeckGaugeActsUnitarilyOnTheActualModel ν ell hν
  exact ⟨U, hMatrix, hU, hInv, firstLine ell U hU,
    smoothEvaluation ell U hU hInv, deckProjections ν hν,
    fun k z => rotatedEvaluation ν ell U hMul hDeck hDeckInv k z
      (deckProjections ν hν k z).1⟩

end KnotHolonomy.ProofExecution20261113.OriginalNormalPhaseGivesSmoothUnitaryEvaluation
