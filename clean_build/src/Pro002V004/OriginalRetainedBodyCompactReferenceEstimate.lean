import Pro002V004.OriginalFiniteCompactReferenceEstimate
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNativeSourcePartition

noncomputable section
open Set Function Filter MeasureTheory
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002OrdinaryCompactHilbertRemainder
open OriginalASDMeasuredPRO002GivenNativeSourcePartition
open Pro002V004.OriginalFiniteCompactReferenceEstimate
open scoped Topology BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

namespace Pro002V004.OriginalRetainedBodyCompactReferenceEstimate

/-- The ordinary and signed axis branches use the same actual compact-bound
record. Their dependent finite Hilbert targets are retained literally, while
the reconstruction space inherits the original source norm. -/
theorem same_retained_body_compact_bounds_give_the_original_reconstruction_estimate
    {I X Y H : Type*} [Fintype I]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Pref : X →L[ℝ] Y) (value : X →L[ℝ] H) (hValue : Injective value)
    (M : I → X →L[ℝ] X)
    (hLocal : ∀ i, SameOrdinaryCutoffHilbertLeftBounds Pref Pref (M i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      (∑ i : I, M i (M i x)) = x →
      ‖x‖ ≤ C * (‖Pref x‖ + ‖value x‖) := by
  classical
  choose q R hCompact c hc hBounds using hLocal
  exact same_finite_native_compact_bounds_control_the_original_reconstruction_space
    Pref value hValue M (fun i => OrdinaryHilbertRemainderSpace (q i) Y)
      R hCompact c hc (fun i x => (hBounds i x).1)

/-- The same original finite partition controls both actual inner strips
with one constant fixed before a section is chosen. The retained end
cutoffs vanish there, so only the already supplied body maps reconstruct
the source. The target/value norms and native source carrier are unchanged. -/
theorem same_retained_body_compact_bounds_control_both_original_inner_strips
    {P F X : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (μ : Measure P) (q : ℕ) (endRegion : Bool → Set P) (r : Bool → P → ℝ)
    (χ : (Fin q ⊕ Bool) → P → ℝ)
    (hDisjoint : Disjoint (endRegion false) (endRegion true))
    (hEnd : ∀ e p, χ (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p)
    (Pref value : X →L[ℝ] Lp F 2 μ) (hInjective : Injective value)
    (M : (Fin q ⊕ Bool) → X →L[ℝ] X)
    (hM : ∀ i x, (fun p => value (M i x) p) =ᵐ[μ]
      fun p => χ i p • value x p)
    (hSum : ∀ x : X, ∑ i : Fin q ⊕ Bool, M i (M i x) = x)
    (hBody : ∀ j : Fin q, SameOrdinaryCutoffHilbertLeftBounds Pref Pref (M (.inl j))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Bool) (x : X),
      (∀ᵐ p ∂μ, value x p ≠ 0 → p ∈ endRegion e ∧ r e p < 2) →
      ‖x‖ ≤ C * (‖Pref x‖ + ‖value x‖) := by
  obtain ⟨C,hC,hEstimate⟩ :=
    same_retained_body_compact_bounds_give_the_original_reconstruction_estimate
      Pref value hInjective (fun j : Fin q => M (.inl j)) hBody
  refine ⟨C,hC,?_⟩
  intro e x hx
  exact hEstimate x
    (same_inner_strip_source_is_reconstructed_by_the_given_body_terms
      μ q endRegion r χ hDisjoint hEnd value hInjective M hM hSum e x hx).2

end Pro002V004.OriginalRetainedBodyCompactReferenceEstimate
