import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02GlobalExteriorCompletionConsumer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.IndependentPhysicalMeasurePartition
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
open NativePositiveWeights
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable {q : ℕ} {R : NativeOrderedTensorData A V B q}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
variable (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
variable (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
variable (hCov : ActualFirstCovariantArrowLaw B C)
variable (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
local notation "K" => NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport
local notation "F" => globalJetPairingField L C g hA hΓ hCov m μ

#check integral_finset_sum_measure
#check Integrable.mono_measure

theorem globalJetPairingField_physicalPartition (s t : K)
    {S : Set M} {J : Finset S} {P : S → CompactChartPatch A}
    (Q : PhysicalPartition J P) (hS : MeasurableSet S) (hF : tsupport (F s t) ⊆ S) :
    (globalFiniteJetPreInner L C g hA hΓ hCov m μ).inner s t =
      ∑ a : J, ∫ p, F s t p ∂(partitionedMeasure Q μ a) := by
  classical
  let f := F s t
  have hf := (globalJetPairingField_spec L C g hA hΓ hCov m μ s t).2.2.1
  have he : S.indicator f = f := by
    funext p
    by_cases hp : p ∈ S
    · exact indicator_of_mem hp _
    · rw [indicator_of_notMem hp]
      by_contra h
      apply hp
      exact hF (subset_closure (Ne.symm h))
  have hpart := independent_measure_partition Q μ hS
  have hsub (a : J) : partitionedMeasure Q μ a ≤ μ := by
    calc
      _ ≤ ∑ j : J, partitionedMeasure Q μ j :=
        Finset.single_le_sum (fun x _ => bot_le) (Finset.mem_univ a)
      _ = μ.restrict S := hpart.symm
      _ ≤ μ := Measure.restrict_le_self
  change (∫ p, f p ∂μ) = ∑ a : J, ∫ p, f p ∂(partitionedMeasure Q μ a)
  calc
    _ = ∫ p, S.indicator f p ∂μ := congrArg (fun w => ∫ p, w p ∂μ) he.symm
    _ = ∫ p, f p ∂(μ.restrict S) := integral_indicator hS
    _ = _ := by
      rw [hpart]
      exact integral_finset_sum_measure (fun a _ => hf.mono_measure (hsub a))

/-- An actual finite partition of the genuine compact support supplies
physical measures patch by patch. This identity retains the exact same μ;
it does not name any other measure as the original chart density. -/
theorem globalJetPairingField_has_physicalPartition (s t : K) :
    ∃ (S : Set M) (J : Finset S) (P : S → CompactChartPatch A)
      (Q : PhysicalPartition J P),
      IsCompact S ∧ tsupport (F s t) ⊆ S ∧
      (globalFiniteJetPreInner L C g hA hΓ hCov m μ).inner s t =
        ∑ a : J, ∫ p, F s t p ∂(partitionedMeasure Q μ a) := by
  let S := tsupport (F s t)
  have hS : IsCompact S := (globalJetPairingField_spec L C g hA hΓ hCov m μ s t).2.1
  obtain ⟨J,P,_,⟨Q⟩⟩ := physicalCompactPartition L hS
  exact ⟨S,J,P,Q,hS,subset_rfl,
    globalJetPairingField_physicalPartition L C g hA hΓ hCov m μ s t Q hS.isClosed.measurableSet subset_rfl⟩

#print axioms globalJetPairingField_has_physicalPartition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
