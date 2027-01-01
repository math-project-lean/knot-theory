import RellichOriginalSlotCompact
import RellichLocalJetNorm

/-! Transfer of the compact Fourier construction to the literal original
physical stages, using their actual dense insertion and two-sided E15 norm
comparison. The local compact approximants are never required to satisfy
physical deck or tensor constraints. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter MeasureTheory
open scoped Topology ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.RellichOriginalWeightedSlot P038.RellichLocalJetNorm
open KnotHolonomy.ContractRevision20261020.NativeRellich
namespace P038.RellichOriginalStageTransport

/-- Consecutive original graph orders evaluate the very same Schwartz
field and the same ordered weak derivative word. -/
theorem sameSchwartz_core_order (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    localFiniteJet d r m K hK
      ((show SchwartzGraphCore d r m from f) : SchwartzGraphCompletion d r m) =
    restrictedFiniteJet d r m K hK
      ((show SchwartzGraphCore d r (m+1) from f) : SchwartzGraphCompletion d r (m+1)) := by
  funext p
  change nativeLpSubsetRestriction K hK.measurableSet
      ((P038.FourierWeakJetCharacterization.coordinate p.2).compLpL 2 volume
        (completedWeakSlot d r m p.1 ((show SchwartzGraphCore d r m from f) : SchwartzGraphCompletion d r m))) =
    nativeLpSubsetRestriction K hK.measurableSet
      ((P038.FourierWeakJetCharacterization.coordinate p.2).compLpL 2 volume
        (completedWeakSlot d r (m+1) (liftIndex p.1)
          ((show SchwartzGraphCore d r (m+1) from f) : SchwartzGraphCompletion d r (m+1))))
  rw [completedWeakSlot_core,completedWeakSlot_core]
  rfl

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Compact physical order drop, fixed by the original source and target
insertions. All finite ordered derivatives occur in the same witness. -/
theorem compact_original_orderDrop {W V : Type*}
    (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (insertSource : W → E) (hDenseSource : DenseRange insertSource)
    (insertTarget : V → F) (hDenseTarget : DenseRange insertTarget)
    (sourceLocalization : E →L[ℝ] SchwartzGraphCompletion d r (m+1))
    (targetLocalization : F →L[ℝ] SchwartzGraphCompletion d r m)
    (C : NNReal) (hInverse : ∀ y, ‖y‖ ≤ C * ‖targetLocalization y‖)
    (targetCore : V → SchwartzGraphCore d r m)
    (hTargetCore : ∀ v, targetLocalization (insertTarget v) =
      (targetCore v : SchwartzGraphCompletion d r m))
    (hSupport : ∀ v, tsupport (schwartzReadout d r m (targetCore v)) ⊆ K)
    (T : E →L[ℝ] F)
    (hOriginal : ∀ w, localFiniteJet d r m K hK (targetLocalization (T (insertSource w))) =
      restrictedFiniteJet d r m K hK (sourceLocalization (insertSource w))) :
    IsCompactOperator T := by
  let J := (localFiniteJet d r m K hK).comp targetLocalization
  let A := (restrictedFiniteJet d r m K hK).comp sourceLocalization
  let D : NNReal := C * ⟨localJetConstant d r m,Real.sqrt_nonneg _⟩
  have hJ : ∀ y, ‖y‖ ≤ D * ‖J y‖ := by
    intro y
    refine DenseRange.induction_on hDenseTarget (p := fun z => ‖z‖ ≤ D * ‖J z‖) y ?_ ?_
    · exact isClosed_le continuous_norm (continuous_const.mul J.continuous.norm)
    · intro v
      have hflat : ‖targetLocalization (insertTarget v)‖ ≤
          localJetConstant d r m * ‖J (insertTarget v)‖ := by
        change ‖targetLocalization (insertTarget v)‖ ≤
          localJetConstant d r m * ‖localFiniteJet d r m K hK (targetLocalization (insertTarget v))‖
        rw [hTargetCore v]
        exact original_core_norm_le K hK (targetCore v) (hSupport v)
      have h := (hInverse (insertTarget v)).trans
        (mul_le_mul_of_nonneg_left hflat C.property)
      change ‖insertTarget v‖ ≤ ((C:ℝ) * localJetConstant d r m) * ‖J (insertTarget v)‖
      simpa only [mul_assoc] using h
  have hA : IsCompactOperator A :=
    (restrictedFiniteJet_isCompact d r m K hK).comp_clm sourceLocalization
  exact RellichCompactTransport.compact_of_original_core_agreement
    insertSource hDenseSource J D hJ T A hA hOriginal

#print axioms compact_original_orderDrop
end P038.RellichOriginalStageTransport
