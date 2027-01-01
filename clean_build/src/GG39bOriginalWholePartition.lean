import GG39bOriginalEndSeparation
import GG39bOriginalNativeChartLaws

/-! A genuine finite native compact core plus the two actual original ends.
The infinite part is exactly the fixed finite boundary families times one
integer translate grid. The resulting squared partition is on all original A. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped ContDiff Manifold
attribute [local instance] Classical.propDecidable
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalWhole
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply
open GG39bOriginalNative GG39bOriginalTails GG39bSeparatedEnd GG39bFixedGrid Geometry.GG41Original
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

variable {ι : Type*} [Fintype ι] (q : GG39bContinuousSquare.Data ι UnitS3) (side : Bool)

def sideBase (i : ι) : Completion.Ambient d.disk→ℝ :=
  localize (coordinates x d n S side) (tailWeight x d n S hn anchor B) (q.scalar i)
def sideGuard (i : ι) : Completion.Ambient d.disk→ℝ :=
  localize (coordinates x d n S side) (tailGuard x d n S hn anchor B) (q.guard i)

theorem weight_cover : tsupport (tailWeight x d n S hn anchor B)⊆
    (coordinates x d n S side).source∪actualEndOpen S.completion (!side) := by
  rw [←originalEnds_eq x d n S side]
  exact tailWeight_end_support x d n S hn anchor B
theorem guard_cover : tsupport (tailGuard x d n S hn anchor B)⊆
    (coordinates x d n S side).source∪actualEndOpen S.completion (!side) := by
  rw [←originalEnds_eq x d n S side]
  exact tailGuard_end_support x d n S hn anchor B

theorem sideBase_continuous (i : ι) : Continuous (sideBase x d n S hn anchor B q side i) :=
  localize_continuous _ _ (actualEndOpen S.completion (!side)).isOpen (opposite_end_disjoint x d n S side)
    _ (tailWeight_continuous x d n S hn anchor B) (weight_cover x d n S hn anchor B side) _ (q.continuous i)
theorem sideGuard_continuous (i : ι) : Continuous (sideGuard x d n S hn anchor B q side i) :=
  localize_continuous _ _ (actualEndOpen S.completion (!side)).isOpen (opposite_end_disjoint x d n S side)
    _ (tailGuard_continuous x d n S hn anchor B) (guard_cover x d n S hn anchor B side) _ (q.guard_continuous i)

theorem sideBase_support (i : ι) : tsupport (sideBase x d n S hn anchor B q side i)⊆
    tsupport (tailWeight x d n S hn anchor B)∩actualEndOpen S.completion side := by
  rw [←coordinates_source x d n S side]
  exact localize_support _ _ (actualEndOpen S.completion (!side)).isOpen (opposite_end_disjoint x d n S side)
    _ (weight_cover x d n S hn anchor B side) _
theorem sideGuard_support (i : ι) : tsupport (sideGuard x d n S hn anchor B q side i)⊆
    tsupport (tailGuard x d n S hn anchor B)∩actualEndOpen S.completion side := by
  rw [←coordinates_source x d n S side]
  exact localize_support _ _ (actualEndOpen S.completion (!side)).isOpen (opposite_end_disjoint x d n S side)
    _ (guard_cover x d n S hn anchor B side) _

theorem side_guard_one_nhds (i : ι) :
    ∀ᶠa in 𝓝ˢ (tsupport (sideBase x d n S hn anchor B q side i)),sideGuard x d n S hn anchor B q side i a=1 :=
  localize_guard_one_nhds _ _ (actualEndOpen S.completion (!side)).isOpen (opposite_end_disjoint x d n S side)
    _ (weight_cover x d n S hn anchor B side) q _ (tail_guard_one_nhds x d n S hn anchor B) i

theorem side_square_sum (a : Completion.Ambient d.disk) :
    ∑i,sideBase x d n S hn anchor B q side i a^2=
      if a∈actualEndOpen S.completion side then tailWeight x d n S hn anchor B a^2 else 0 := by
  have h := localize_square_sum (coordinates x d n S side) (tailWeight x d n S hn anchor B) q a
  by_cases ha : a∈actualEndOpen S.completion side
  · have hs : a∈(coordinates x d n S side).source := by rw [coordinates_source]; exact ha
    simpa only [sideBase, if_pos ha, if_pos hs] using h
  · have hs : a∉(coordinates x d n S side).source := by rw [coordinates_source]; exact ha
    simpa only [sideBase, if_neg ha, if_neg hs] using h

theorem sideBase_on_posting (i : ι) (p : UnitS3×Completion.PositiveTime) :
    sideBase x d n S hn anchor B q side i (openEndMap (d := d.disk) side p)=
      tailWeight x d n S hn anchor B (openEndMap side p)*q.scalar i p.1 := by
  rw [sideBase,localize_on _ _ _ (by rw [coordinates_source];exact ⟨p,rfl⟩),coordinates_posting]

theorem sideGuard_on_posting (i : ι) (p : UnitS3×Completion.PositiveTime) :
    sideGuard x d n S hn anchor B q side i (openEndMap (d := d.disk) side p)=
      tailGuard x d n S hn anchor B (openEndMap side p)*q.guard i p.1 := by
  rw [sideGuard,localize_on _ _ _ (by rw [coordinates_source];exact ⟨p,rfl⟩),coordinates_posting]

abbrev CoreIndex := GG39bOriginalPartition.Index x d n S hn B.D
abbrev TailIndex := IncomingChartIndex ⊕ OutgoingChartIndex x d n hn

def base : TailIndex x d n hn→Completion.Ambient d.disk→ℝ :=
  Sum.elim (sideBase x d n S hn anchor B (GG39bCoarseBoundary.incoming n hn) false)
    (sideBase x d n S hn anchor B (GG39bCoarseBoundary.outgoing n hn x d) true)
def baseGuard : TailIndex x d n hn→Completion.Ambient d.disk→ℝ :=
  Sum.elim (sideGuard x d n S hn anchor B (GG39bCoarseBoundary.incoming n hn) false)
    (sideGuard x d n S hn anchor B (GG39bCoarseBoundary.outgoing n hn x d) true)

theorem base_continuous (i : TailIndex x d n hn) : Continuous (base x d n S hn anchor B i) := by
  cases i with
  | inl i => exact sideBase_continuous x d n S hn anchor B _ false i
  | inr i => exact sideBase_continuous x d n S hn anchor B _ true i
theorem baseGuard_continuous (i : TailIndex x d n hn) : Continuous (baseGuard x d n S hn anchor B i) := by
  cases i with
  | inl i => exact sideGuard_continuous x d n S hn anchor B _ false i
  | inr i => exact sideGuard_continuous x d n S hn anchor B _ true i
theorem base_guard_one_nhds (i : TailIndex x d n hn) :
    ∀ᶠa in 𝓝ˢ (tsupport (base x d n S hn anchor B i)),baseGuard x d n S hn anchor B i a=1 := by
  cases i with
  | inl i => exact side_guard_one_nhds x d n S hn anchor B _ false i
  | inr i => exact side_guard_one_nhds x d n S hn anchor B _ true i

theorem base_square_sum (a : Completion.Ambient d.disk) :
    ∑i,base x d n S hn anchor B i a^2=tailWeight x d n S hn anchor B a^2 := by
  classical
  rw [Fintype.sum_sum_type]
  change (∑i,sideBase x d n S hn anchor B (GG39bCoarseBoundary.incoming n hn) false i a^2)+
    (∑i,sideBase x d n S hn anchor B (GG39bCoarseBoundary.outgoing n hn x d) true i a^2)=_
  rw [side_square_sum,side_square_sum]
  by_cases hi : a∈actualEndOpen S.completion false
  · have ho : a∉actualEndOpen S.completion true := fun ho => Set.disjoint_left.mp (original_ends_disjoint x d n S) hi ho
    simp [hi,ho]
  · by_cases ho : a∈actualEndOpen S.completion true
    · simp [hi,ho]
    · have hz : tailWeight x d n S hn anchor B a=0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro ha
        have he := tailWeight_end_support x d n S hn anchor B ha
        rw [originalEnds_eq x d n S false,coordinates_source] at he
        exact he.elim hi ho
      simp [hi,ho,hz]

def tailScalar (i : TailIndex x d n hn) (k : ℤ) : Completion.Ambient d.disk→ℝ :=
  GG39bHeightGrid.scalar (actualAttachedTime d.disk) (base x d n S hn anchor B) i k
def tailLargerGuard (i : TailIndex x d n hn) (k : ℤ) : Completion.Ambient d.disk→ℝ :=
  GG39bHeightGrid.guard (actualAttachedTime d.disk) (baseGuard x d n S hn anchor B) i k

theorem tail_scalar_compact (i : TailIndex x d n hn) (k : ℤ) : HasCompactSupport (tailScalar x d n S hn anchor B i k) :=
  GG39bHeightGrid.scalar_compact _ (actualAttachedTime_continuous d.disk) _
    (GG39bOriginalCore.height_sublevel_compact x d) i k
theorem tail_guard_compact (i : TailIndex x d n hn) (k : ℤ) : HasCompactSupport (tailLargerGuard x d n S hn anchor B i k) :=
  GG39bHeightGrid.guard_compact _ (actualAttachedTime_continuous d.disk) _
    (GG39bOriginalCore.height_sublevel_compact x d) i k
theorem tail_scalar_continuous (i : TailIndex x d n hn) (k : ℤ) : Continuous (tailScalar x d n S hn anchor B i k) :=
  GG39bHeightGrid.scalar_continuous _ (actualAttachedTime_continuous d.disk) _ (base_continuous x d n S hn anchor B) i k
theorem tail_guard_continuous (i : TailIndex x d n hn) (k : ℤ) : Continuous (tailLargerGuard x d n S hn anchor B i k) :=
  GG39bHeightGrid.guard_continuous _ (actualAttachedTime_continuous d.disk) _ (baseGuard_continuous x d n S hn anchor B) i k
theorem tail_guard_one_nhds (i : TailIndex x d n hn) (k : ℤ) :
    ∀ᶠa in 𝓝ˢ (tsupport (tailScalar x d n S hn anchor B i k)),tailLargerGuard x d n S hn anchor B i k a=1 :=
  GG39bHeightGrid.guard_one_nhds _ (actualAttachedTime_continuous d.disk) _ _ (base_guard_one_nhds x d n S hn anchor B) i k

theorem tail_locallyFinite : LocallyFinite (fun ik : TailIndex x d n hn×ℤ => tsupport (tailScalar x d n S hn anchor B ik.1 ik.2)) :=
  GG39bHeightGrid.locallyFinite_scalar _ (actualAttachedTime_continuous d.disk) _
theorem tail_guard_locallyFinite : LocallyFinite (fun ik : TailIndex x d n hn×ℤ => tsupport (tailLargerGuard x d n S hn anchor B ik.1 ik.2)) :=
  GG39bHeightGrid.locallyFinite_guard _ (actualAttachedTime_continuous d.disk) _
theorem tail_overlap (a : Completion.Ambient d.disk) :
    {ik : TailIndex x d n hn×ℤ | a∈tsupport (tailScalar x d n S hn anchor B ik.1 ik.2)}.ncard≤Fintype.card (TailIndex x d n hn)*3 :=
  GG39bHeightGrid.scalar_overlap _ (actualAttachedTime_continuous d.disk) _ a
theorem tail_guard_overlap (a : Completion.Ambient d.disk) :
    {ik : TailIndex x d n hn×ℤ | a∈tsupport (tailLargerGuard x d n S hn anchor B ik.1 ik.2)}.ncard≤Fintype.card (TailIndex x d n hn)*7 :=
  GG39bHeightGrid.guard_overlap _ (actualAttachedTime_continuous d.disk) _ a

/-- The core and both actual ends, on the same original A, have squared sum one. -/
theorem whole_square_sum (a : Completion.Ambient d.disk) :
    (∑i : CoreIndex x d n S hn anchor B,
      GG39bOriginalPartition.scalar x d n S hn B.D (sameBandLevels x d n S hn anchor B) i a^2)+
    (∑i : TailIndex x d n hn,∑k∈activeGrid (actualAttachedTime d.disk a),tailScalar x d n S hn anchor B i k a^2)=1 := by
  rw [GG39bOriginalPartition.core_square_sum]
  change GG39bPhase.core (cutoff x d n S hn anchor B a)^2+
    (∑i,∑k∈activeGrid (actualAttachedTime d.disk a),GG39bHeightGrid.scalar _ (base x d n S hn anchor B) i k a^2)=1
  rw [GG39bHeightGrid.square_sum,base_square_sum]
  exact GG39bPhase.square_sum _

#print axioms base_square_sum
#print axioms whole_square_sum
#print axioms tail_guard_one_nhds
#print axioms tail_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalWhole
