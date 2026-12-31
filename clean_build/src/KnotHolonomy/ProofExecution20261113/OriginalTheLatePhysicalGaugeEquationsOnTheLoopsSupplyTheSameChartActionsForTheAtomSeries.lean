import KnotHolonomy.ProofExecution20261113.OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom
import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining
import KnotHolonomy.ProofExecution20261113.OriginalTheActualLoopAndTimedReadingsGiveTheSameSixProjectedCoordinatesOnThePhysicalWindow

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
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open OriginalTheActualPhysicalGaugeHasItsNormalizedSpecialUnitaryReadingOnEveryAtom OriginalTheSamePhysicalChartEquationsOnTheLoopsGiveTheFullCutColumnIntertwining OriginalTheActualLoopAndTimedReadingsGiveTheSameSixProjectedCoordinatesOnThePhysicalWindow
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 32000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLatePhysicalGaugeEquationsOnTheLoopsSupplyTheSameChartActionsForTheAtomSeries

universe u

private theorem equality_from_action
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (B : W ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (M N : Matrix2) (F : W → W)
    (hM : ∀ w, op M (B w) = B (F w))
    (hN : ∀ w, op N (B w) = B (F w)) :
    M = N := by
  apply op.injective
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := B.surjective x
  exact (hM w).trans (hN w).symm

private theorem eventual_chart_equality
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (B : W ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (F : ℕ → W → W) (M : ℕ → Matrix2) (Q : ℕ → SU2)
    (hM : ∀ᶠ n in atTop, ∀ w, op (M n) (B w) = B (F n w))
    (hQ : ∀ n w, op (Q n) (B w) = B (F n w)) :
    M =ᶠ[atTop] (fun n => (Q n : Matrix2)) := by
  filter_upwards [hM] with n hn
  exact equality_from_action B op (M n) (Q n) (F n) hn (hQ n)

private theorem cauchy_of_same_late_chart
    (U : ℕ → SU2) (d : ℕ) (M : ℕ → Matrix2) (Q : ℕ → SU2)
    (heq : M =ᶠ[atTop] (fun n => (Q n : Matrix2)))
    (hc : CauchySeq (fun n => (U (d + n) : Matrix2) * star (M n))) :
    CauchySeq (fun n => (U (d + n) : Matrix2) * star (Q n : Matrix2)) := by
  have hprod :
      (fun n => (U (d + n) : Matrix2) * star (M n)) =ᶠ[atTop]
      (fun n => (U (d + n) : Matrix2) * star (Q n : Matrix2)) := by
    filter_upwards [heq] with n hn
    exact congrArg (fun T : Matrix2 => (U (d + n) : Matrix2) * star T) hn
  unfold CauchySeq at hc ⊢
  rw [Filter.map_congr hprod] at hc
  exact hc


theorem the_same_late_chart_action_on_each_original_atom_suffices_for_the_physical_six_row_criterion :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (Z : ℕ → Atom S) (A : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (q : P S) (B : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model) (U : ℕ → SU2),
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ i, q ∈ tsupport (Z i).ζ →
      ∃ (d : ℕ) (f : ℕ → ∀ p : P S, E.Fiber p ≃L[ℂ] E.Fiber p) (M : ℕ → Matrix2),
        (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) ∧
        (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) ∧
        SameAtomChartEquations S (Z i) (fun n => A (d + n)) f ∧
        (∀ᶠ n in atTop, ∀ w, op (M n) (B w) = B (f n q w)) ∧
        CauchySeq (fun n => (U (d + n) : Matrix2) * star (M n))) →
    SameLateAlignedAtomActions S Z A q B U := by
  intro Knot disk ν omega S Z A q B U E op h
  unfold SameLateAlignedAtomActions
  intro bundle reading i hi
  obtain ⟨d, f, M, hH, hDet, hchart, hM, hc⟩ := h i hi
  obtain ⟨g, hg, hframes⟩ :=
    each_actual_fiber_action_has_one_normalized_special_unitary_reading_and_the_same_fixed_frame_changes
      S (Z i) f hH hDet
  obtain ⟨Q, hQ, _⟩ := (hframes q B).2.2.1
  have heq : M =ᶠ[atTop] (fun n => (Q n : Matrix2)) :=
    eventual_chart_equality B op (fun n w => f n q w) M Q hM hQ
  have htail : CauchySeq (fun n => (U (d + n) : Matrix2) * star (Q n : Matrix2)) :=
    cauchy_of_same_late_chart U d M Q heq hc
  obtain ⟨C, hderiv, hbound⟩ :=
    each_actual_chart_equation_on_the_original_atom_transfers_to_all_its_normalized_cut_column_equations
      S (Z i) (fun n => A (d + n)) f g hchart hframes
  exact ⟨d, g, (fun n => f n q), Q, C, (fun n => hg n q), hQ, htail, hderiv, hbound⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheLatePhysicalGaugeEquationsOnTheLoopsSupplyTheSameChartActionsForTheAtomSeries
