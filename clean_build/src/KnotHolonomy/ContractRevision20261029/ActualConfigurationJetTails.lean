import KnotHolonomy.ContractRevision20261021.ASDSetup
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
import KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
The actual unweighted configuration has finite energy in its SAME complete
jet family, and this energy vanishes on the literal attached-time tails.
Every jet belongs to the original E21 carrier. The physical identification
is pointwise in that same canonical weak family, not an old/new vector
transport. The expanded-slab estimate supplies the actual right side for
the end trace argument; this file does not assert a lower-dimensional
trace, a decay rate, or a Fredholm conclusion.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped Topology BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The literal original attached-time tail. -/
def actualConfigurationTail (n : ℕ) : Set (ASDGeometry.Complement S.completion) :=
  {q | (n : ℝ) < actualAttachedTime d q.val}

/-- The sum uses exactly the original completion's whole finite jet.
The deformation profile is not applied to this nonlinear configuration. -/
def actualConfigurationJetEnergy
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ∑ j : Fin (S.order - 1 + 1), ‖(a.val j) q‖ ^ 2

theorem actualConfigurationJetEnergy_nonneg
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (q : ASDGeometry.Complement S.completion) :
    0 ≤ actualConfigurationJetEnergy S a q := by
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem actualConfigurationJetEnergy_integrable
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    Integrable (actualConfigurationJetEnergy S a) S.measure := by
  exact integrable_finsetSum _ (fun j _ =>
    (Lp.memLp (a.val j)).integrable_norm_pow (by norm_num))

/-- This is the energy of the SAME genuine physical weak jet family,
including its zero and first tensors, by the already fixed reconstruction. -/
theorem actualConfigurationJetEnergy_eq_physical
    (hS : S.GeometryConditions)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint
      hS.volume 1 (S.order - 1) a
    actualConfigurationJetEnergy S a q =
      ∑ j : Fin (S.order - 1 + 1),
        ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
          ASDAdjoint.AdjointModel S.metricData.metric
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (W.val j) q‖ ^ 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  dsimp only
  apply Finset.sum_congr rfl
  intro j hj
  rw [originalSobolev_canonicalWeakWitness_weighted]

/-- All actual jets become small on one common original physical tail. -/
theorem actualConfigurationJetEnergy_tail_tendsto_zero
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    Tendsto (fun n : ℕ => ∫ q in actualConfigurationTail S n,
      actualConfigurationJetEnergy S a q ∂S.measure) atTop (𝓝 0) := by
  have ht : Continuous (fun q : ASDGeometry.Complement S.completion =>
      actualAttachedTime d q.val) :=
    (actualAttachedTime_continuous d).comp continuous_subtype_val
  have hm : ∀ n, MeasurableSet (actualConfigurationTail S n) :=
    fun n => ht.borel_measurable measurableSet_Ioi
  have hanti : Antitone (actualConfigurationTail S) := by
    intro n m hnm q hq
    exact lt_of_le_of_lt (show (n : ℝ) ≤ m by exact_mod_cast hnm) hq
  have hempty : (⋂ n : ℕ, actualConfigurationTail S n) = ∅ := by
    ext q
    simp only [mem_iInter, actualConfigurationTail, mem_setOf_eq,
      mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨n,hn⟩ := exists_nat_gt (actualAttachedTime d q.val)
    exact (not_lt_of_ge hn.le) (hq n)
  have h := tendsto_setIntegral_of_antitone hm hanti
    (show ∃ n : ℕ, IntegrableOn (actualConfigurationJetEnergy S a)
        (actualConfigurationTail S n) S.measure from
      ⟨0,(actualConfigurationJetEnergy_integrable S a).integrableOn⟩)
  simpa only [hempty, setIntegral_empty] using h

/-- A single tail of the same full energy controls every later enlarged
slab. No sequence of special times, extra smoothness, or end weight is used. -/
theorem actualConfigurationJetEnergy_expandedSlab_small
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∫ q in actualExpandedTimeSlab S.completion n,
        actualConfigurationJetEnergy S a q ∂S.measure) < eps := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp (actualConfigurationJetEnergy_tail_tendsto_zero S a)).2
      eps heps)
  refine ⟨N+2,?_⟩
  intro n hn
  have hsub : actualExpandedTimeSlab S.completion n ⊆
      actualConfigurationTail S N := by
    intro q hq
    change (N : ℝ) <
      KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d q.val
    have hnr : (N : ℝ) + 2 ≤ n := by exact_mod_cast hn
    change (n : ℝ) - 1 ≤
      KnotHolonomy.ContractRevision20261020.PositiveWeightSupply.actualAttachedTime d q.val ∧ _ at hq
    linarith [hq.1]
  apply lt_of_le_of_lt _ (hN N le_rfl)
  exact setIntegral_mono_set (actualConfigurationJetEnergy_integrable S a).integrableOn
    (ae_of_all _ (actualConfigurationJetEnergy_nonneg S a)) (ae_of_all _ hsub)

#print axioms actualConfigurationJetEnergy_eq_physical
#print axioms actualConfigurationJetEnergy_tail_tendsto_zero
#print axioms actualConfigurationJetEnergy_expandedSlab_small

end KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails
end
