import KnotHolonomy.ProofExecution20261113.OriginalAStrongLeftAlignmentPreservesEveryLocalConnectionRow
import KnotHolonomy.ProofExecution20261113.OriginalEveryEventualPhysicalLiftIsLocalAndSurvivesTheSameSubsequence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 176000
set_option maxHeartbeats 1060000000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000

open Set Filter
open scoped _root_.Topology ContDiff Classical Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra (V)
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open KnotHolonomy.FullContracts20261013.ASDSectors (SU2Model)
open OriginalAStrongLeftAlignmentPreservesEveryLocalConnectionRow
open private reindexRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAlignedWindowReadsTheSamePhysicalFiberMap

universe u

theorem the_aligned_window_reads_the_same_physical_fiber_map :
  ∀ (k : ℕ) (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (A Y : ℕ → V → Matrix2) (c f : Fin 4 → ℕ → V → Matrix2),
    (∀ z ∈ O, StrongWithRowsAt k z A) →
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt k z (fun _ => Y n)) →
    (∀ z ∈ O, ∀ i, StrongReadAt k z (c i)) →
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Y n z =
        Y n z * f i n z) →
    let U := fun n z => A n z * Y n z
    let b := fun (i : Fin 4) n z =>
      (A n z * c i n z - fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ))) *
        star (A n z)
    (∀ n, ∀ z ∈ O, StrongWithRowsAt k z (fun _ => U n)) ∧
    (∀ z ∈ O, ∀ i, StrongReadAt k z (b i)) ∧
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (U n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * U n z =
        U n z * f i n z) ∧
    (∀ z ∈ O, StrongWithRowsAt k z (fun n x => star (A n x))) ∧
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      U n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
     ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
       (F : E ≃ₗᵢ[ℂ] SU2Model) (n : ℕ) (z : V) (g h : E ≃L[ℂ] E),
       (∀ s, op (Y n z) (F s) = F (g s)) →
       (∀ s, op (A n z) (F (g s)) = F (h s)) →
       ∀ s, op (U n z) (F s) = F (h s)) ∧
    (∀ θ : ℕ → ℕ, Tendsto θ atTop atTop →
      ∀ z ∈ O, ∀ i, StrongReadAt k z ((b i) ∘ θ)) := by
  intro k O ho hsub A Y c f ha hu hy hc he U b
  obtain ⟨hU, hb, hd, hi, hmem⟩ :=
    a_strong_left_alignment_preserves_every_local_connection_row
      k O ho hsub A Y c f ha hu hy hc he
  refine ⟨hU, hb, hd, hi, hmem, ?_, ?_⟩
  · intro op E _ _ F n z g h hY hA s
    change op (A n z * Y n z) (F s) = F (h s)
    rw [map_mul]
    change op (A n z) (op (Y n z) (F s)) = F (h s)
    rw [hY s]
    exact hA s
  · intro θ hθ z hz i
    exact reindexRead (hb z hz i) θ (Or.inr hθ)

private theorem checkedExpected :
  ∀ (k : ℕ) (O : Set V), IsOpen O → O ⊆ Metric.ball (0 : V) 1 →
    ∀ (A Y : ℕ → V → Matrix2) (c f : Fin 4 → ℕ → V → Matrix2),
    (∀ z ∈ O, StrongWithRowsAt k z A) →
    (∀ n, ∀ z ∈ O, A n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n, ∀ z ∈ O, StrongWithRowsAt k z (fun _ => Y n)) →
    (∀ z ∈ O, ∀ i, StrongReadAt k z (c i)) →
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (Y n) z (EuclideanSpace.single i (1 : ℝ)) + c i n z * Y n z =
        Y n z * f i n z) →
    let U := fun n z => A n z * Y n z
    let b := fun (i : Fin 4) n z =>
      (A n z * c i n z - fderiv ℝ (A n) z (EuclideanSpace.single i (1 : ℝ))) *
        star (A n z)
    (∀ n, ∀ z ∈ O, StrongWithRowsAt k z (fun _ => U n)) ∧
    (∀ z ∈ O, ∀ i, StrongReadAt k z (b i)) ∧
    (∀ n, ∀ z ∈ O, ∀ i,
      fderiv ℝ (U n) z (EuclideanSpace.single i (1 : ℝ)) + b i n z * U n z =
        U n z * f i n z) ∧
    (∀ z ∈ O, StrongWithRowsAt k z (fun n x => star (A n x))) ∧
    (∀ n, ∀ z ∈ O, Y n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      U n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
     ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
       (F : E ≃ₗᵢ[ℂ] SU2Model) (n : ℕ) (z : V) (g h : E ≃L[ℂ] E),
       (∀ s, op (Y n z) (F s) = F (g s)) →
       (∀ s, op (A n z) (F (g s)) = F (h s)) →
       ∀ s, op (U n z) (F s) = F (h s)) ∧
    (∀ θ : ℕ → ℕ, Tendsto θ atTop atTop →
      ∀ z ∈ O, ∀ i, StrongReadAt k z ((b i) ∘ θ)) := the_aligned_window_reads_the_same_physical_fiber_map.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheAlignedWindowReadsTheSamePhysicalFiberMap
