import KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
import KnotHolonomy.ContractRevision20261020.PositiveWeightComplementDifferential
import Mathlib.Topology.Compactness.LocallyFinite

/-!
Finite localization on a compact subset of the ORIGINAL completed ambient
manifold.  The scalar partition is the already constructed actual orbifold
partition, including its canonical full normal-chart lifts.  Compactness is
used only for the ambient band, not for its deleted complement.

The retained functions sum to one on an OPEN NEIGHBORHOOD of that band.  In
particular their derivatives cancel in the original complement.  The local
physical Green callers, not a new analytic assumption, must still supply
the local integral identities used in the subsequent gluing module.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition

universe u v w

/-- A locally finite partition admits one finite family which is a
partition on a whole open neighborhood of the given compact set. -/
theorem exists_finite_partition_near_compact
    {X : Type v} [TopologicalSpace X] {ι : Type w}
    (rho : PartitionOfUnity ι X) (C : Set X) (hC : IsCompact C) :
    ∃ (I : Finset ι) (V : Set X), IsOpen V ∧ C ⊆ V ∧
      (∀ i ∈ I, (tsupport (rho i) ∩ C).Nonempty) ∧
      (∀ p ∈ V, ∑ i ∈ I, rho i p = 1) := by
  classical
  have hfin := rho.locallyFinite_tsupport.finite_nonempty_inter_compact hC
  let I := hfin.toFinset
  let Z : Set X := ⋃ i : {i // i ∉ I}, tsupport (rho i.val)
  have hZ : IsClosed Z :=
    (rho.locallyFinite_tsupport.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun i => isClosed_tsupport (rho i.val))
  refine ⟨I, Zᶜ, hZ.isOpen_compl, ?_, ?_, ?_⟩
  · intro p hp hpZ
    obtain ⟨i, hi⟩ := mem_iUnion.mp hpZ
    exact i.property (hfin.mem_toFinset.mpr ⟨p, hi, hp⟩)
  · intro i hi
    exact hfin.mem_toFinset.mp hi
  · intro p hp
    rw [← rho.sum_eq_one (mem_univ p)]
    symm
    apply finsum_eq_sum_of_support_subset
    intro i hi
    by_contra hnot
    exact hp (mem_iUnion.mpr ⟨⟨i, hnot⟩, subset_tsupport (rho i) hi⟩)

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)

/-- Apply the finite extraction to the EXISTING actual orbifold partition.
Subordination, compact support and the same canonical lift are retained. -/
theorem exists_actualFiniteOrbifoldPartition
    (U : Completion.Ambient d → Set (Completion.Ambient d))
    (hU : ∀ p, U p ∈ 𝓝 p)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    ∃ (ι : Type) (c : ι → Completion.Ambient d)
      (rho : PartitionOfUnity ι (Completion.Ambient d))
      (I : Finset ι) (V : Set (Completion.Ambient d)),
      IsOpen V ∧ C ⊆ V ∧
      (∀ i ∈ I, (tsupport (rho i) ∩ C).Nonempty) ∧
      (∀ i ∈ I, tsupport (rho i) ⊆ U (c i)) ∧
      (∀ i ∈ I, HasCompactSupport (rho i)) ∧
      (∀ i ∈ I, AmbientOrbifoldSmooth E atlas (rho i)) ∧
      (∀ p ∈ V, ∑ i ∈ I, rho i p = 1) := by
  obtain ⟨ι, _, c, rho, hsub, hc, hs⟩ := exists_actualOrbifoldPartition E atlas U hU
  obtain ⟨I, V, hV, hCV, hmeet, hone⟩ := exists_finite_partition_near_compact rho C hC
  exact ⟨ι, c, rho, I, V, hV, hCV, hmeet,
    fun i _ => hsub i, fun i _ => hc i, fun i _ => hs i, hone⟩

/-- Derivative cancellation is on the literal complement and follows from
equality to one on a genuine ambient neighborhood.  The derivative is not
inferred merely from values on the compact band. -/
theorem actualFiniteOrbifoldPartition_mvfderiv_sum_zero
    {ι : Type v} (I : Finset ι) (rho : ι → Completion.Ambient d → ℝ)
    (hs : ∀ i ∈ I, AmbientOrbifoldSmooth E atlas (rho i))
    (V : Set (Completion.Ambient d)) (hV : IsOpen V)
    (hone : ∀ p ∈ V, ∑ i ∈ I, rho i p = 1)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ V) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∑ i ∈ I, mvfderiv (𝓡 4)
      (fun x : ASDGeometry.Complement G => rho i x.val) q) = 0 := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  let f : ι → ASDGeometry.Complement G → ℝ := fun i x => rho i x.val
  have hf (i : ι) (hi : i ∈ I) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (f i) q :=
    (((hs i hi).1.comp (actualComplement_inclusion_contMDiff G)).mdifferentiable (by simp)) q
  have he : (∑ i ∈ I, f i) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hV.mem_nhds hq)] with x hx
    simpa only [Finset.sum_apply, f] using hone x.val hx
  have hsum : ∀ J : Finset ι,
      (∀ i ∈ J, MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (f i) q) →
      mvfderiv (𝓡 4) (∑ i ∈ J, f i) q =
        ∑ i ∈ J, mvfderiv (𝓡 4) (f i) q := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty,mvfderiv_zero]
    | @insert i J hi ih =>
      intro hJ
      have htail (j : ι) (hj : j ∈ J) := hJ j (Finset.mem_insert_of_mem hj)
      have hdiff : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (∑ j ∈ J, f j) q :=
        MDifferentiableAt.sum htail
      simp only [Finset.sum_insert hi]
      rw [mvfderiv_add (hJ i (Finset.mem_insert_self i J)) hdiff,ih htail]
  have hz : mvfderiv (𝓡 4) (∑ i ∈ I, f i) q = 0 := by
    simp only [mvfderiv,he.mfderiv_eq,mfderiv_const,ContinuousLinearMap.comp_zero]
  exact (hsum I hf).symm.trans hz

#print axioms exists_actualFiniteOrbifoldPartition
#print axioms actualFiniteOrbifoldPartition_mvfderiv_sum_zero
end KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition
end
