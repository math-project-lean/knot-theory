import KnotHolonomy.ContractRevision20261029.ActualNormalPatchRellich
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich
import KnotHolonomy.ContractRevision20261020.NativeCompactSlabGluing

/-! Actual compact-slab Rellich on the ORIGINAL completed Sobolev domain.
The ambient compact set includes the removed surface. Its finite cover
uses the proved actual normal and ordinary compact restriction maps.
No compactness of the punctured physical complement is assumed. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualCompactSlabRellich
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCompactSlabGluing
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualPhysicalJetRestriction
open KnotHolonomy.ContractRevision20261029.ActualNormalPatchRellich
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryPatchRellich

private theorem eLpNorm_le_finite_cover
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [Fintype ι]
    (μ : Measure X) (f : X → F) (hf : MemLp f 2 μ)
    (U : Set X) (hU : MeasurableSet U) (V : ι → Set X)
    (hV : ∀ i, MeasurableSet (V i)) (hcover : U ⊆ ⋃ i, V i) :
    eLpNorm f 2 (μ.restrict U) ≤ ∑ i, eLpNorm f 2 (μ.restrict (V i)) := by
  classical
  rw [←eLpNorm_indicator_eq_eLpNorm_restrict hU]
  calc
    _ ≤ eLpNorm (fun x => ∑ i, ‖(V i).indicator f x‖) 2 μ := by
      apply eLpNorm_mono (hf.indicator hU).aestronglyMeasurable
      intro x
      rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
      by_cases hx : x ∈ U
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcover hx)
        rw [Set.indicator_of_mem hx]
        calc
          _ = ‖(V i).indicator f x‖ := by rw [Set.indicator_of_mem hi]
          _ ≤ _ := Finset.single_le_sum (fun l _ => norm_nonneg ((V l).indicator f x)) (Finset.mem_univ i)
      · rw [Set.indicator_of_notMem hx,norm_zero]
        exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    _ ≤ ∑ i, eLpNorm (fun x => ‖(V i).indicator f x‖) 2 μ := by
      have he : (fun x => ∑ i, ‖(V i).indicator f x‖) =
          ∑ i, (fun x => ‖(V i).indicator f x‖) := by
        funext x
        simp only [Finset.sum_apply]
      rw [he]
      exact eLpNorm_sum_le (by norm_num)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [eLpNorm_norm ((V i).indicator f) (hf.indicator (hV i)).aestronglyMeasurable,
        eLpNorm_indicator_eq_eLpNorm_restrict (hV i)]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

omit hS in
theorem actualPhysicalJet_finite_cover_isCompact
    {ι : Type*} [Fintype ι] (degree k : ℕ) (j : Fin (k+1))
    (U : Set (ASDGeometry.Complement S.completion)) (hU : MeasurableSet U)
    (V : ι → Set (ASDGeometry.Complement S.completion))
    (hV : ∀ i, MeasurableSet (V i)) (hcover : U ⊆ ⋃ i, V i)
    (hcompact : ∀ i, IsCompactOperator (actualPhysicalJetRestrict S degree k j (V i))) :
    IsCompactOperator (actualPhysicalJetRestrict S degree k j U) := by
  classical
  let L := fun i => actualPhysicalJetRestrict S degree k j (V i)
  let D := ContinuousLinearMap.pi L
  have hDc : IsCompactOperator D := isCompactOperator_finite_pi L hcompact
  apply isCompactOperator_of_norm_le_compact D _ hDc (Fintype.card ι) (by positivity)
  intro v
  have hcoeff (i : ι) : eLpNorm (v.val j) 2 (S.measure.restrict (V i)) ≤ ‖D v‖ₑ := by
    rw [←ENNReal.ofReal_toReal ((Lp.memLp (v.val j)).restrict (V i)).ne,
      ←actualPhysicalJetRestrict_norm S degree k j (V i) v,←ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (D v) i)
  have hb := eLpNorm_le_finite_cover S.measure (v.val j) (Lp.memLp (v.val j)) U hU V hV hcover
  have hs : (∑ i, eLpNorm (v.val j) 2 (S.measure.restrict (V i))) ≤
      (Fintype.card ι : ℝ≥0∞) * ‖D v‖ₑ := by
    calc
      _ ≤ ∑ _i : ι, ‖D v‖ₑ := Finset.sum_le_sum (fun i _ => hcoeff i)
      _ = _ := by simp
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) enorm_ne_top) (hb.trans hs)
  rw [actualPhysicalJetRestrict_norm]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,toReal_enorm] using hr

include hS

theorem actualPhysicalJet_exists_compact_ambient_neighborhood
    (p : Completion.Ambient d) (degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k) :
    ∃ V : Set (Completion.Ambient d), IsOpen V ∧ p ∈ V ∧
      IsCompactOperator (actualPhysicalJetRestrict S degree k j (Subtype.val ⁻¹' V)) := by
  classical
  by_cases hp : p ∈ Set.range (Completion.surfaceMap d)
  · obtain ⟨s,rfl⟩ := hp
    exact actualPhysicalJet_exists_compact_normal_neighborhood S hS s degree k j hj
  · exact actualPhysicalJet_exists_compact_ordinary_neighborhood S hS ⟨p,hp⟩ degree k j hj

/-- Every original physical jet with one remaining derivative has compact
restriction to every COMPACT AMBIENT set, including the removed surface. -/
theorem actualPhysicalJet_ambientCompact_isCompact
    (C : Set (Completion.Ambient d)) (hC : IsCompact C)
    (degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k) :
    IsCompactOperator (actualPhysicalJetRestrict S degree k j (Subtype.val ⁻¹' C)) := by
  classical
  letI := S.completion.ambientT2
  choose V hVo hVp hVc using (fun p : C =>
    actualPhysicalJet_exists_compact_ambient_neighborhood S hS p.val degree k j hj)
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover V hVo (by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩,hVp ⟨p,hp⟩⟩)
  let W (i : t) : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' V i.val
  have hW (i : t) : MeasurableSet (W i) := by
    have ho : IsOpen (W i) := (hVo i.val).preimage
      (continuous_subtype_val : Continuous (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d))
    exact ho.measurableSet
  have hcover : (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d) ⁻¹' C ⊆
      ⋃ i : t, W i := by
    intro q hq
    obtain ⟨p,hpt,hp⟩ := Set.mem_iUnion₂.mp (ht hq)
    exact Set.mem_iUnion.mpr ⟨⟨p,hpt⟩,hp⟩
  let U : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' C
  have hUc : IsClosed U := hC.isClosed.preimage continuous_subtype_val
  have hUm : MeasurableSet U := hUc.measurableSet
  exact actualPhysicalJet_finite_cover_isCompact S degree k j U
    hUm W hW hcover
    (fun i => hVc i.val)

/-- The literal attached-time slab of the original completion. Its
compactness comes from the actual ambient slab, not the punctured space. -/
theorem actualPhysicalJet_timeSlab_isCompact
    (n degree k : ℕ) (j : Fin (k+1)) (hj : j.val+1 ≤ k) :
    IsCompactOperator (actualPhysicalJetRestrict S degree k j (actualTimeSlab S.completion n)) :=
  actualPhysicalJet_ambientCompact_isCompact S hS
    (nativeTimeSlab (actualAttachedTime d) n) (actualAmbientTimeSlab_isCompact d n) degree k j hj

#print axioms actualPhysicalJet_ambientCompact_isCompact
#print axioms actualPhysicalJet_timeSlab_isCompact

end KnotHolonomy.ContractRevision20261029.ActualCompactSlabRellich
end
