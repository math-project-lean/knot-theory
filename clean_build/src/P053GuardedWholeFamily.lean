import P053WholeCoreGuardedJets

/-! The complete original partition with an internal finite core refinement.
Both original product ends, integer grid, proper clock and tail guards remain
literal. The refined maps factor the original core chi/eta and regroup to it. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
open Set Function Filter
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053GuardedWhole
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.P002I02 Geometry.GG41Original Geometry.GG41Product
open GG39bOriginalNative GG39bOriginalWhole GG39bOriginalTails GG39bFixedGrid P053E28 P053WholeCore
open P038.Cutoffs
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "oldChi" => GG39bOriginalWhole.scalar x d n S hn anchor B
local notation "oldEta" => GG39bOriginalWhole.largerGuard x d n S hn anchor B

abbrev RefinedCoreIndex := Σ v : CoreIndex x d n S hn anchor B, InnerIndex x d n S hn anchor B v
abbrev RefinedIndex := RefinedCoreIndex x d n S hn anchor B ⊕ (TailIndex x d n hn × ℤ)

def originalIndex : RefinedIndex x d n S hn anchor B → FamilyIndex x d n S hn anchor B :=
  Sum.map Sigma.fst id

def scalar : RefinedIndex x d n S hn anchor B → Completion.Ambient d.disk → ℝ :=
  Sum.elim (fun a => refinedChi x d n S hn anchor B a.1 a.2) (fun ik => oldChi (.inr ik))

def largerGuard : RefinedIndex x d n S hn anchor B → Completion.Ambient d.disk → ℝ := by
  letI := S.completion.ambientT2
  exact Sum.elim (fun a => coarseCutoff (guardedNested x d n S hn anchor B a.1 a.2).outer)
    (fun ik => oldEta (.inr ik))

theorem scalar_support_original (v : RefinedIndex x d n S hn anchor B) :
    tsupport (scalar x d n S hn anchor B v) ⊆ tsupport (oldChi (originalIndex x d n S hn anchor B v)) := by
  cases v with
  | inl a => exact tsupport_mul_subset_left
  | inr ik => exact subset_rfl

theorem guard_support_original (v : RefinedIndex x d n S hn anchor B) :
    tsupport (largerGuard x d n S hn anchor B v) ⊆ tsupport (oldEta (originalIndex x d n S hn anchor B v)) := by
  letI := S.completion.ambientT2
  cases v with
  | inl a =>
      exact (coarseCutoff_support (guardedNested x d n S hn anchor B a.1 a.2).outer).trans
        (guarded_outer_support_original x d n S hn anchor B a.1 a.2)
  | inr ik => exact subset_rfl

theorem scalar_compact (v : RefinedIndex x d n S hn anchor B) :
    HasCompactSupport (scalar x d n S hn anchor B v) :=
  (GG39bOriginalWhole.scalar_compact x d n S hn anchor B (originalIndex x d n S hn anchor B v)).of_isClosed_subset
    isClosed_closure (scalar_support_original x d n S hn anchor B v)

theorem guard_compact (v : RefinedIndex x d n S hn anchor B) :
    HasCompactSupport (largerGuard x d n S hn anchor B v) :=
  (GG39bOriginalWhole.largerGuard_compact x d n S hn anchor B (originalIndex x d n S hn anchor B v)).of_isClosed_subset
    isClosed_closure (guard_support_original x d n S hn anchor B v)

theorem guard_one_nhds (v : RefinedIndex x d n S hn anchor B) :
    ∀ᶠ q in 𝓝ˢ (tsupport (scalar x d n S hn anchor B v)), largerGuard x d n S hn anchor B v q = 1 := by
  letI := S.completion.ambientT2
  cases v with
  | inl a =>
      have h := coarse_nested_guard_one_nhds (guardedNested x d n S hn anchor B a.1 a.2)
      rw [guarded_inner_coarse] at h
      exact h
  | inr ik => exact GG39bOriginalWhole.guard_one_nhds x d n S hn anchor B (.inr ik)

theorem scalar_locallyFinite : LocallyFinite (fun v => tsupport (scalar x d n S hn anchor B v)) := by
  letI := S.completion.ambientT2
  have h : (fun v => tsupport (scalar x d n S hn anchor B v)) =
      Sum.elim (fun a : RefinedCoreIndex x d n S hn anchor B => tsupport (refinedChi x d n S hn anchor B a.1 a.2))
        (fun ik : TailIndex x d n hn × ℤ => tsupport (oldChi (.inr ik))) := by
    funext v; cases v <;> rfl
  rw [h]
  exact (locallyFinite_of_finite _).sumElim (tail_locallyFinite x d n S hn anchor B)

theorem guard_locallyFinite : LocallyFinite (fun v => tsupport (largerGuard x d n S hn anchor B v)) := by
  letI := S.completion.ambientT2
  have h : (fun v => tsupport (largerGuard x d n S hn anchor B v)) =
      Sum.elim (fun a : RefinedCoreIndex x d n S hn anchor B =>
        tsupport (coarseCutoff (guardedNested x d n S hn anchor B a.1 a.2).outer))
        (fun ik : TailIndex x d n hn × ℤ => tsupport (oldEta (.inr ik))) := by
    funext v; cases v <;> rfl
  rw [h]
  exact (locallyFinite_of_finite _).sumElim (tail_guard_locallyFinite x d n S hn anchor B)

def pointIndices (q : Completion.Ambient d.disk) : Finset (RefinedIndex x d n S hn anchor B) := by
  letI := S.completion.ambientT2
  exact (Finset.univ : Finset (RefinedCoreIndex x d n S hn anchor B)).disjSum
    ((Finset.univ : Finset (TailIndex x d n hn)).product (activeGrid (actualAttachedTime d.disk q)))

theorem point_square_sum (q : Completion.Ambient d.disk) :
    ∑ v ∈ pointIndices x d n S hn anchor B q, scalar x d n S hn anchor B v q ^ 2 = 1 := by
  letI := S.completion.ambientT2
  simp only [pointIndices,Finset.sum_disjSum]
  change (∑ a : RefinedCoreIndex x d n S hn anchor B, refinedChi x d n S hn anchor B a.1 a.2 q ^ 2) +
    (∑ ik ∈ ((Finset.univ : Finset (TailIndex x d n hn)).product (activeGrid (actualAttachedTime d.disk q))),
      oldChi (.inr ik) q ^ 2) = 1
  rw [Fintype.sum_sigma]
  exact whole_point_square_refined x d n S hn anchor B q

theorem scalar_zero_off_point (q : Completion.Ambient d.disk) (v : RefinedIndex x d n S hn anchor B)
    (hv : v ∉ pointIndices x d n S hn anchor B q) : scalar x d n S hn anchor B v q = 0 := by
  letI := S.completion.ambientT2
  cases v with
  | inl a => exact False.elim (hv (by simp [pointIndices]))
  | inr ik =>
      exact P053E28OriginalWhole.scalar_zero_off_point x d n S hn anchor B q (.inr ik)
        (by intro h; apply hv; simpa [pointIndices,P053E28OriginalWhole.pointIndices] using h)

theorem square_finsum (q : Completion.Ambient d.disk) :
    ∑ᶠ v : RefinedIndex x d n S hn anchor B, scalar x d n S hn anchor B v q ^ 2 = 1 := by
  rw [finsum_eq_finsetSum_of_support_subset _ (s := pointIndices x d n S hn anchor B q)]
  · exact point_square_sum x d n S hn anchor B q
  · intro v hv
    by_contra hn'
    exact hv (by simp [scalar_zero_off_point x d n S hn anchor B q v hn'])

def compactIndices (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K) :
    Finset (RefinedIndex x d n S hn anchor B) :=
  ((scalar_locallyFinite x d n S hn anchor B).finite_nonempty_inter_compact hK).toFinset

theorem scalar_zero_off_compact (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K)
    (v : RefinedIndex x d n S hn anchor B) (hv : v ∉ compactIndices x d n S hn anchor B K hK)
    (q : Completion.Ambient d.disk) (hq : q ∈ K) : scalar x d n S hn anchor B v q = 0 := by
  by_contra hne
  apply hv
  exact (((scalar_locallyFinite x d n S hn anchor B).finite_nonempty_inter_compact hK).mem_toFinset).mpr
    ⟨q,subset_tsupport _ hne,hq⟩

theorem compact_square_sum (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K)
    (q : Completion.Ambient d.disk) (hq : q ∈ K) :
    ∑ v ∈ compactIndices x d n S hn anchor B K hK, scalar x d n S hn anchor B v q ^ 2 = 1 := by
  rw [← square_finsum x d n S hn anchor B q]
  symm
  apply finsum_eq_finsetSum_of_support_subset
  intro v hv
  by_contra hn'
  exact hv (by simp [scalar_zero_off_compact x d n S hn anchor B K hK v hn' q hq])

def activeGuards (q : Completion.Ambient d.disk) : Finset (RefinedIndex x d n S hn anchor B) :=
  ((guard_locallyFinite x d n S hn anchor B).point_finite q).toFinset

theorem guard_mem_active (v : RefinedIndex x d n S hn anchor B) (q : Completion.Ambient d.disk)
    (hq : q ∈ tsupport (largerGuard x d n S hn anchor B v)) : v ∈ activeGuards x d n S hn anchor B q :=
  ((guard_locallyFinite x d n S hn anchor B).point_finite q).mem_toFinset.mpr hq

#print axioms guard_support_original
#print axioms guard_one_nhds
#print axioms guard_locallyFinite
#print axioms point_square_sum
#print axioms compact_square_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053GuardedWhole
