import GG39bOriginalWholePartition

/-! The entire original A: one countable scalar family, larger compact guards,
finite overlap, and exact common-grid native end readback. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalWhole
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open GG39bOriginalNative GG39bOriginalTails GG39bFixedGrid Geometry.GG41Original
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

abbrev FamilyIndex := CoreIndex x d n S hn anchor B ⊕ (TailIndex x d n hn×ℤ)
def scalar : FamilyIndex x d n S hn anchor B→Completion.Ambient d.disk→ℝ :=
  Sum.elim (GG39bOriginalPartition.scalar x d n S hn B.D (sameBandLevels x d n S hn anchor B))
    (fun ik => tailScalar x d n S hn anchor B ik.1 ik.2)
def largerGuard : FamilyIndex x d n S hn anchor B→Completion.Ambient d.disk→ℝ :=
  Sum.elim (GG39bOriginalPartition.guard x d n S hn B.D (sameBandLevels x d n S hn anchor B))
    (fun ik => tailLargerGuard x d n S hn anchor B ik.1 ik.2)

theorem scalar_continuous (i : FamilyIndex x d n S hn anchor B) : Continuous (scalar x d n S hn anchor B i) := by
  cases i with
  | inl i => exact GG39bOriginalPartition.scalar_continuous x d n S hn B.D _ i
  | inr ik => exact tail_scalar_continuous x d n S hn anchor B ik.1 ik.2
theorem largerGuard_continuous (i : FamilyIndex x d n S hn anchor B) : Continuous (largerGuard x d n S hn anchor B i) := by
  cases i with
  | inl i => exact GG39bOriginalPartition.guard_continuous x d n S hn B.D _ i
  | inr ik => exact tail_guard_continuous x d n S hn anchor B ik.1 ik.2

theorem scalar_compact (i : FamilyIndex x d n S hn anchor B) : HasCompactSupport (scalar x d n S hn anchor B i) := by
  cases i with
  | inl i => exact GG39bOriginalPartition.scalar_compact x d n S hn B.D _ i
  | inr ik => exact tail_scalar_compact x d n S hn anchor B ik.1 ik.2
theorem largerGuard_compact (i : FamilyIndex x d n S hn anchor B) : HasCompactSupport (largerGuard x d n S hn anchor B i) := by
  cases i with
  | inl i => exact GG39bOriginalPartition.guard_compact x d n S hn B.D _ i
  | inr ik => exact tail_guard_compact x d n S hn anchor B ik.1 ik.2

theorem guard_one_nhds (i : FamilyIndex x d n S hn anchor B) :
    ∀ᶠa in 𝓝ˢ (tsupport (scalar x d n S hn anchor B i)),largerGuard x d n S hn anchor B i a=1 := by
  cases i with
  | inl i => exact GG39bOriginalPartition.guard_one_nhds x d n S hn B.D _ i
  | inr ik => exact tail_guard_one_nhds x d n S hn anchor B ik.1 ik.2

theorem scalar_locallyFinite : LocallyFinite (fun i => tsupport (scalar x d n S hn anchor B i)) := by
  have he : (fun i => tsupport (scalar x d n S hn anchor B i)) =
      Sum.elim (fun i => tsupport (GG39bOriginalPartition.scalar x d n S hn B.D (sameBandLevels x d n S hn anchor B) i))
        (fun ik => tsupport (tailScalar x d n S hn anchor B ik.1 ik.2)) := by
    funext i;cases i <;>rfl
  rw [he]
  exact (locallyFinite_of_finite _).sumElim (tail_locallyFinite x d n S hn anchor B)
theorem guard_locallyFinite : LocallyFinite (fun i => tsupport (largerGuard x d n S hn anchor B i)) := by
  have he : (fun i => tsupport (largerGuard x d n S hn anchor B i)) =
      Sum.elim (fun i => tsupport (GG39bOriginalPartition.guard x d n S hn B.D (sameBandLevels x d n S hn anchor B) i))
        (fun ik => tsupport (tailLargerGuard x d n S hn anchor B ik.1 ik.2)) := by
    funext i;cases i <;>rfl
  rw [he]
  exact (locallyFinite_of_finite _).sumElim (tail_guard_locallyFinite x d n S hn anchor B)

private theorem sum_overlap {ι κ M : Type*} [Fintype ι] (f : ι→Set M) (g : κ→Set M)
    (C : ℕ) (hg : ∀a,{i | a∈g i}.ncard≤C) (a : M) :
    {i | a∈Sum.elim f g i}.ncard≤Fintype.card ι+C := by
  have he : {i | a∈Sum.elim f g i}=Sum.inl '' {i | a∈f i}∪Sum.inr '' {i | a∈g i} := by
    ext i;cases i <;> simp
  rw [he]
  apply (Set.ncard_union_le _ _).trans
  rw [Set.ncard_image_of_injective _ Sum.inl_injective,Set.ncard_image_of_injective _ Sum.inr_injective]
  exact Nat.add_le_add (by simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card {i | a∈f i}) (hg a)

theorem scalar_overlap (a : Completion.Ambient d.disk) :
    {i | a∈tsupport (scalar x d n S hn anchor B i)}.ncard≤
      Fintype.card (CoreIndex x d n S hn anchor B)+Fintype.card (TailIndex x d n hn)*3 := by
  have he : (fun i => tsupport (scalar x d n S hn anchor B i)) =
      Sum.elim (fun i => tsupport (GG39bOriginalPartition.scalar x d n S hn B.D (sameBandLevels x d n S hn anchor B) i))
        (fun ik => tsupport (tailScalar x d n S hn anchor B ik.1 ik.2)) := by
    funext i;cases i <;>rfl
  simpa only [←he] using (sum_overlap
    (fun i => tsupport (GG39bOriginalPartition.scalar x d n S hn B.D (sameBandLevels x d n S hn anchor B) i))
    (fun ik : TailIndex x d n hn×ℤ => tsupport (tailScalar x d n S hn anchor B ik.1 ik.2))
    _ (tail_overlap x d n S hn anchor B) a)

theorem guard_overlap (a : Completion.Ambient d.disk) :
    {i | a∈tsupport (largerGuard x d n S hn anchor B i)}.ncard≤
      Fintype.card (CoreIndex x d n S hn anchor B)+Fintype.card (TailIndex x d n hn)*7 := by
  have he : (fun i => tsupport (largerGuard x d n S hn anchor B i)) =
      Sum.elim (fun i => tsupport (GG39bOriginalPartition.guard x d n S hn B.D (sameBandLevels x d n S hn anchor B) i))
        (fun ik => tsupport (tailLargerGuard x d n S hn anchor B ik.1 ik.2)) := by
    funext i;cases i <;>rfl
  simpa only [←he] using (sum_overlap
    (fun i => tsupport (GG39bOriginalPartition.guard x d n S hn B.D (sameBandLevels x d n S hn anchor B) i))
    (fun ik : TailIndex x d n hn×ℤ => tsupport (tailLargerGuard x d n S hn anchor B ik.1 ik.2))
    _ (tail_guard_overlap x d n S hn anchor B) a)

/-- The actual source scalar readback; the common boundary grid is unchanged. -/
theorem incoming_tail_readback (i : IncomingChartIndex) (k : ℤ)
    (p : IncomingBoundary×Completion.PositiveTime) :
    tailScalar x d n S hn anchor B (.inl i) k (GG39bOriginalEnds.incomingPosting x d n p)=
      tailWeight x d n S hn anchor B (GG39bOriginalEnds.incomingPosting x d n p)*
        GG39bOriginalEnds.incomingScalar n hn i k p := by
  change sideBase x d n S hn anchor B (GG39bCoarseBoundary.incoming n hn) false i
    (GG39bOriginalEnds.incomingPosting x d n p)*translated (k : ℝ)
      (actualAttachedTime d.disk (GG39bOriginalEnds.incomingPosting x d n p))=_
  rw [GG39bOriginalEnds.incoming_clock]
  unfold GG39bOriginalEnds.incomingPosting
  rw [sideBase_on_posting,GG39bCoarseBoundary.incoming_scalar_readback]
  exact mul_assoc _ _ _

theorem outgoing_tail_readback (i : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingBoundary x d n×Completion.PositiveTime) :
    tailScalar x d n S hn anchor B (.inr i) k (GG39bOriginalEnds.outgoingPosting x d n p)=
      tailWeight x d n S hn anchor B (GG39bOriginalEnds.outgoingPosting x d n p)*
        GG39bOriginalEnds.outgoingScalar x d n hn i k p := by
  change sideBase x d n S hn anchor B (GG39bCoarseBoundary.outgoing n hn x d) true i
    (GG39bOriginalEnds.outgoingPosting x d n p)*translated (k : ℝ)
      (actualAttachedTime d.disk (GG39bOriginalEnds.outgoingPosting x d n p))=_
  rw [GG39bOriginalEnds.outgoing_clock]
  unfold GG39bOriginalEnds.outgoingPosting
  rw [sideBase_on_posting,GG39bCoarseBoundary.outgoing_scalar_readback]
  exact mul_assoc _ _ _

theorem incoming_tail_far (i : IncomingChartIndex) (k : ℤ)
    (p : IncomingBoundary×Completion.PositiveTime)
    (hp : (sameBandLevels x d n S hn anchor B).high≤p.2.val) :
    tailScalar x d n S hn anchor B (.inl i) k (GG39bOriginalEnds.incomingPosting x d n p)=
      GG39bOriginalEnds.incomingScalar n hn i k p := by
  rw [incoming_tail_readback,tailWeight_one_far]
  · exact one_mul _
  · rwa [GG39bOriginalEnds.incoming_clock]

theorem outgoing_tail_far (i : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : OutgoingBoundary x d n×Completion.PositiveTime)
    (hp : (sameBandLevels x d n S hn anchor B).high≤p.2.val) :
    tailScalar x d n S hn anchor B (.inr i) k (GG39bOriginalEnds.outgoingPosting x d n p)=
      GG39bOriginalEnds.outgoingScalar x d n hn i k p := by
  rw [outgoing_tail_readback,tailWeight_one_far]
  · exact one_mul _
  · rwa [GG39bOriginalEnds.outgoing_clock]

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

def localized (U : Completion.Ambient d.disk→V) (i : FamilyIndex x d n S hn anchor B)
    (a : Completion.Ambient d.disk) : V := scalar x d n S hn anchor B i a • U a

/-- Every actual vector source is reconstructed on all original A. -/
theorem source_reassembly (U : Completion.Ambient d.disk→V) (a : Completion.Ambient d.disk) :
    (∑i : CoreIndex x d n S hn anchor B,scalar x d n S hn anchor B (.inl i) a •
      localized x d n S hn anchor B U (.inl i) a)+
    (∑i : TailIndex x d n hn,∑k∈activeGrid (actualAttachedTime d.disk a),
      scalar x d n S hn anchor B (.inr (i,k)) a •
        localized x d n S hn anchor B U (.inr (i,k)) a)=U a := by
  simp only [localized,smul_smul,←pow_two]
  simp_rw [←Finset.sum_smul]
  rw [←add_smul]
  change ((∑i : CoreIndex x d n S hn anchor B,
    GG39bOriginalPartition.scalar x d n S hn B.D (sameBandLevels x d n S hn anchor B) i a^2)+
    (∑i : TailIndex x d n hn,∑k∈activeGrid (actualAttachedTime d.disk a),
      tailScalar x d n S hn anchor B i k a^2)) • U a=U a
  rw [whole_square_sum,one_smul]

#print axioms source_reassembly
#print axioms scalar_compact
#print axioms scalar_overlap
#print axioms incoming_tail_readback
#print axioms outgoing_tail_far
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalWhole
