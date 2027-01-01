import GG39bActualOriginalJetReadback
import P053E28FiniteJets

/-! E28 on the original noncompact ambient space. The actual GG39b
finite core and fixed product-end translates are used without changing the
clock, chart profiles, or larger guards. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxErrors 1
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped ContDiff BigOperators Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28OriginalWhole
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open Geometry.GG41Original Geometry.GG41Product GG39bOriginalNative
open GG39bOriginalWhole GG39bFixedGrid GG39bOriginalProducts GG39bActualOriginalBounds
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

/-- This is the literal original fixed-grid finite set at the original
proper attached time. It contains every nonzero scalar at the point. -/
def pointIndices (a : Completion.Ambient d.disk) : Finset (FamilyIndex x d n S hn anchor B) :=
  (Finset.univ : Finset (CoreIndex x d n S hn anchor B)).disjSum
    ((Finset.univ : Finset (TailIndex x d n hn)).product
      (activeGrid (actualAttachedTime d.disk a)))

theorem point_square_sum (a : Completion.Ambient d.disk) :
    ∑ v ∈ pointIndices x d n S hn anchor B a,
      scalar x d n S hn anchor B v a ^ 2 = 1 := by
  simp only [pointIndices,Finset.sum_disjSum]
  have hp := Finset.sum_finset_product
    ((Finset.univ : Finset (TailIndex x d n hn)).product
      (activeGrid (actualAttachedTime d.disk a))) Finset.univ
    (fun _ : TailIndex x d n hn => activeGrid (actualAttachedTime d.disk a))
    (fun p => Finset.mem_product)
    (f := fun ik => scalar x d n S hn anchor B (Sum.inr ik) a ^ 2)
  rw [hp]
  exact whole_square_sum x d n S hn anchor B a

theorem scalar_zero_off_point (a : Completion.Ambient d.disk)
    (v : FamilyIndex x d n S hn anchor B)
    (hv : v ∉ pointIndices x d n S hn anchor B a) :
    scalar x d n S hn anchor B v a = 0 := by
  cases v with
  | inl v => exact False.elim (hv (by simp [pointIndices]))
  | inr vk =>
    have hk : vk.2 ∉ activeGrid (actualAttachedTime d.disk a) := by
      intro hk
      exact hv (by simp [pointIndices,hk])
    change base x d n S hn anchor B vk.1 a *
      translated (vk.2 : ℝ) (actualAttachedTime d.disk a) = 0
    rw [grid_vanishes_off_active _ _ hk,mul_zero]

theorem square_finsum (a : Completion.Ambient d.disk) :
    ∑ᶠ v : FamilyIndex x d n S hn anchor B,
      scalar x d n S hn anchor B v a ^ 2 = 1 := by
  rw [finsum_eq_finsetSum_of_support_subset _
    (s := pointIndices x d n S hn anchor B a)]
  · exact point_square_sum x d n S hn anchor B a
  · intro v hv
    by_contra hn'
    exact hv (by simp [scalar_zero_off_point x d n S hn anchor B a v hn'])

/-- Only finitely many of the original enlarged supports meet a fixed
compact original test support. No truncation of the ambient space is made. -/
def compactIndices (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K) :
    Finset (FamilyIndex x d n S hn anchor B) :=
  ((scalar_locallyFinite x d n S hn anchor B).finite_nonempty_inter_compact hK).toFinset

theorem scalar_zero_off_compact (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K)
    (v : FamilyIndex x d n S hn anchor B)
    (hv : v ∉ compactIndices x d n S hn anchor B K hK)
    (a : Completion.Ambient d.disk) (ha : a ∈ K) :
    scalar x d n S hn anchor B v a = 0 := by
  by_contra hne
  apply hv
  exact (((scalar_locallyFinite x d n S hn anchor B).finite_nonempty_inter_compact hK).mem_toFinset).mpr
    ⟨a,subset_tsupport _ hne,ha⟩

theorem compact_square_sum (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K)
    (a : Completion.Ambient d.disk) (ha : a ∈ K) :
    ∑ v ∈ compactIndices x d n S hn anchor B K hK,
      scalar x d n S hn anchor B v a ^ 2 = 1 := by
  rw [← square_finsum x d n S hn anchor B a]
  symm
  apply finsum_eq_finsetSum_of_support_subset
  intro v hv
  by_contra hn'
  exact hv (by simp [scalar_zero_off_compact x d n S hn anchor B K hK v hn' a ha])

section TestCarrier
variable {V F G : Type*} [AddCommMonoid V] [Module ℝ V]
  [AddCommMonoid F] [Module ℝ F] [AddCommMonoid G] [Module ℝ G]

/-- Naturality on an unchanged original test carrier: the hypotheses only
identify its literal evaluation and scalar action. Square unity is proved
above from the actual original GG39b construction. -/
theorem test_reconstruction
    (evaluation : V →ₗ[ℝ] (Completion.Ambient d.disk → F))
    (hinj : Injective evaluation)
    (cut : FamilyIndex x d n S hn anchor B → V →ₗ[ℝ] V)
    (hcut : ∀ v f a, evaluation (cut v f) a =
      scalar x d n S hn anchor B v a • evaluation f a)
    (f : V) (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K)
    (hf : ∀ a, evaluation f a ≠ 0 → a ∈ K) :
    ∑ v ∈ compactIndices x d n S hn anchor B K hK, cut v (cut v f) = f := by
  apply hinj
  ext a
  simp only [map_sum,Finset.sum_apply,hcut,smul_smul,← pow_two]
  by_cases ha : evaluation f a = 0
  · simp [ha]
  · rw [← Finset.sum_smul,compact_square_sum x d n S hn anchor B K hK a (hf a ha),one_smul]

theorem distribution_reconstruction
    (evaluation : V →ₗ[ℝ] (Completion.Ambient d.disk → F))
    (hinj : Injective evaluation)
    (cut : FamilyIndex x d n S hn anchor B → V →ₗ[ℝ] V)
    (hcut : ∀ v f a, evaluation (cut v f) a =
      scalar x d n S hn anchor B v a • evaluation f a)
    (T : V →ₗ[ℝ] G) (f : V) (K : Set (Completion.Ambient d.disk)) (hK : IsCompact K)
    (hf : ∀ a, evaluation f a ≠ 0 → a ∈ K) :
    ∑ v ∈ compactIndices x d n S hn anchor B K hK, T (cut v (cut v f)) = T f := by
  rw [← map_sum,test_reconstruction x d n S hn anchor B evaluation hinj cut hcut f K hK hf]
end TestCarrier

def activeGuards (a : Completion.Ambient d.disk) :
    Finset (FamilyIndex x d n S hn anchor B) :=
  ((guard_locallyFinite x d n S hn anchor B).point_finite a).toFinset

def overlapBound : ℕ := Fintype.card (CoreIndex x d n S hn anchor B) +
  Fintype.card (TailIndex x d n hn) * 7

theorem activeGuards_card (a : Completion.Ambient d.disk) :
    (activeGuards x d n S hn anchor B a).card ≤ overlapBound x d n S hn anchor B := by
  have h := guard_overlap x d n S hn anchor B a
  rw [Set.ncard_eq_toFinset_card _ ((guard_locallyFinite x d n S hn anchor B).point_finite a)] at h
  exact h

/-- Both cutoff and enlarged-guard full Fréchet jets are summed over
the actual active original supports. The order m is fixed for this call. -/
theorem incoming_jet_sum (m k : ℕ) (hk : k ≤ m) (i : IncomingChartIndex)
    (q : Model) (hq : q.1 ∈ (incomingFixedBoundaryChart i).target)
    (ht : (sameBandLevels x d n S hn anchor B).low < q.2)
    (hy : (incomingFixedBoundaryChart i).symm q.1 ∈
      tsupport (GG39bActualBoundary.incomingCover.scalar i))
    (a : Completion.Ambient d.disk) :
    (∑ v ∈ activeGuards x d n S hn anchor B a,
      (‖iteratedFDeriv ℝ k
        (incomingCoordinate x d n (field x d n S hn anchor B false v) i) q‖ +
       ‖iteratedFDeriv ℝ k
        (incomingCoordinate x d n (field x d n S hn anchor B true v) i) q‖)) ≤
      (overlapBound x d n S hn anchor B : ℝ) *
        (max 0 (incomingBound x d n S hn anchor B false m) +
         max 0 (incomingBound x d n S hn anchor B true m)) := by
  apply P053E28.finite_overlap_sum_bound _ _ _ _ (by positivity)
    (activeGuards_card x d n S hn anchor B a)
  intro v _
  exact add_le_add
    ((incoming_bound x d n S hn anchor B false m k hk i v q hq ht hy).trans (le_max_right _ _))
    ((incoming_bound x d n S hn anchor B true m k hk i v q hq ht hy).trans (le_max_right _ _))

variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem outgoing_jet_sum (hS : S.GeometryConditions) (m k : ℕ) (hk : k ≤ m)
    (i : OutgoingChartIndex x d n hn) (q : Model)
    (hq : q.1 ∈ (outgoingFixedBoundaryChart x d n hn i).target)
    (ht : (sameBandLevels x d n S hn anchor B).low < q.2)
    (hy : (outgoingFixedBoundaryChart x d n hn i).symm q.1 ∈
      tsupport ((GG39bActualBoundary.outgoingCover x d n hn).scalar i))
    (a : Completion.Ambient d.disk) :
    (∑ v ∈ activeGuards x d n S hn anchor B a,
      (‖iteratedFDeriv ℝ k
        (outgoingCoordinate x d n hn (field x d n S hn anchor B false v) i) q‖ +
       ‖iteratedFDeriv ℝ k
        (outgoingCoordinate x d n hn (field x d n S hn anchor B true v) i) q‖)) ≤
      (overlapBound x d n S hn anchor B : ℝ) *
        (max 0 (outgoingBound x d n S hn anchor B false m) +
         max 0 (outgoingBound x d n S hn anchor B true m)) := by
  apply P053E28.finite_overlap_sum_bound _ _ _ _ (by positivity)
    (activeGuards_card x d n S hn anchor B a)
  intro v _
  exact add_le_add
    ((outgoing_bound x d n S hn anchor B hS false m k hk i v q hq ht hy).trans (le_max_right _ _))
    ((outgoing_bound x d n S hn anchor B hS true m k hk i v q hq ht hy).trans (le_max_right _ _))

/-- Literal original time readbacks, used by the same product grid. -/
theorem incoming_original_clock (p : IncomingBoundary × Completion.PositiveTime) :
    actualAttachedTime d.disk (GG39bOriginalEnds.incomingPosting x d n p) = p.2.val :=
  GG39bOriginalEnds.incoming_clock x d n p

theorem outgoing_original_clock (p : OutgoingBoundary x d n × Completion.PositiveTime) :
    actualAttachedTime d.disk (GG39bOriginalEnds.outgoingPosting x d n p) = p.2.val :=
  GG39bOriginalEnds.outgoing_clock x d n p

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28OriginalWhole
