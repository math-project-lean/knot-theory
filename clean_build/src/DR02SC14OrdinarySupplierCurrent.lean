import DR02ActualOrdinaryHorizontal

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
open Set Function Manifold Topology Finset
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02SC14OrdinarySupplierCurrent

open SC01
open DR02ActualRelativeHorizontal (slotSign upSlot downSlot slot_anticommutator)

section GenericOrdinary

/-- Original SC14 finite labeled cover interface; repeated centers remain
distinct labels. No assertion on the empty open is added here. -/
structure NativeCoverFamily (K Y : Type*) [LinearOrder K] [DecidableEq K] [TopologicalSpace Y] where
  cell : Finset K → TopologicalSpace.Opens Y
  anti : Antitone cell
  ball : K → Set Y
  insert_cell : ∀ s i, (cell (insert i s) : Set Y) = (cell s : Set Y) ∩ ball i

variable {K E H Y : Type*} [LinearOrder K] [DecidableEq K] [Fintype K]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ Y]
variable (C : NativeCoverFamily K Y)

abbrev Forms (U : TopologicalSpace.Opens Y) (q : ℕ) := NativeSmooth (M := U) I q
abbrev OrdinaryFamily (q : ℕ) := (s : Finset K) → Forms I (C.cell s) q

structure OrdinaryPartition where
  rho : K → Y → ℝ
  smooth : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (rho i)
  subordinate : ∀ i, tsupport (rho i) ⊆ C.ball i
  unity : ∀ (s : Finset K) (p : C.cell s), ∑ i, rho i p.val = 1

variable (w : OrdinaryPartition I C)

/-- Local input only. The weighted existence/readback matches original
SC14.oneSlot on its two regions; no mixed or row identity is assumed. -/
structure OrdinaryCellReceivers where
  pull : ∀ {U V : TopologicalSpace.Opens Y}, U ≤ V →
    ∀ q, Forms I V q →ₗ[ℂ] Forms I U q
  pull_inside : ∀ {U V : TopologicalSpace.Opens Y} (uv : U ≤ V) (q : ℕ)
    (a : Forms I V q) (p : U), (pull uv q a).val p = a.val ⟨p.val,uv p.property⟩
  oneSlot : ∀ (q : ℕ) (i : K) (s : Finset K),
    ∃ L : Forms I (C.cell (insert i s)) q →ₗ[ℂ] Forms I (C.cell s) q,
      (∀ a (p : C.cell (insert i s)),
        (L a).val ⟨p.val,C.anti (Finset.subset_insert i s) p.property⟩ =
          w.rho i p.val • a.val p) ∧
      ∀ a (p : C.cell s), p.val ∉ C.cell (insert i s) → (L a).val p = 0

variable (R : OrdinaryCellReceivers I C w)

def restrictSlotMap (q : ℕ) (i : K) : Module.End ℂ (OrdinaryFamily I C q) :=
  LinearMap.pi (fun s => if i ∈ s then
    (slotSign (s.erase i) i : ℂ) •
      (R.pull (C.anti (Finset.erase_subset i s)) q).comp (LinearMap.proj (s.erase i))
    else 0)

def partitionSlotMap (q : ℕ) (i : K) : Module.End ℂ (OrdinaryFamily I C q) :=
  LinearMap.pi (fun s => if i ∈ s then 0 else
    (slotSign s i : ℂ) • ((R.oneSlot q i s).choose.comp (LinearMap.proj (insert i s))))

def ordinaryDelta (q : ℕ) : Module.End ℂ (OrdinaryFamily I C q) :=
  ∑ i, restrictSlotMap I C w R q i

def ordinaryH (q : ℕ) : Module.End ℂ (OrdinaryFamily I C q) :=
  ∑ i, partitionSlotMap I C w R q i

private def sample {q : ℕ} (a : OrdinaryFamily I C q) (p : Y) (v : Fin q → E)
    (s : Finset K) : ℂ := by
  classical
  exact if hp : p ∈ C.cell s then (a s).val ⟨p,hp⟩ v else 0

private theorem sample_in {q : ℕ} (a : OrdinaryFamily I C q) (s : Finset K)
    (p : C.cell s) (v : Fin q → E) :
    sample I C a p.val v s = (a s).val p v := by
  simp [sample,p.property]

private theorem insert_of_weight_ne_zero (i : K) (s : Finset K) (p : C.cell s)
    (hp : w.rho i p.val ≠ 0) : p.val ∈ C.cell (insert i s) := by
  change p.val ∈ (C.cell (insert i s) : Set Y)
  rw [C.insert_cell]
  exact ⟨p.property,w.subordinate i (subset_closure hp)⟩

private theorem restrictSlot_at {q : ℕ} (i : K) (a : OrdinaryFamily I C q)
    (s : Finset K) (p : C.cell s) (v : Fin q → E) :
    (restrictSlotMap I C w R q i a s).val p v = upSlot i (sample I C a p.val v) s := by
  by_cases hi : i ∈ s
  · let uv := C.anti (Finset.erase_subset i s)
    have hp : p.val ∈ C.cell (s.erase i) := uv p.property
    simp only [restrictSlotMap,LinearMap.pi_apply,hi,ite_true,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.proj_apply,upSlot]
    rw [show sample I C a p.val v (s.erase i) = (a (s.erase i)).val ⟨p.val,hp⟩ v from
      sample_in I C a (s.erase i) ⟨p.val,hp⟩ v]
    change ((slotSign (s.erase i) i : ℝ) : ℂ) * (R.pull uv q (a (s.erase i))).val p v = _
    exact congrArg (fun b : ℂ => ((slotSign (s.erase i) i : ℝ) : ℂ) * b)
      (congrArg (fun f : E [⋀^Fin q]→L[ℝ] ℂ => f v) (R.pull_inside uv q (a (s.erase i)) p))
  · simp [restrictSlotMap,upSlot,hi]

private theorem partitionSlot_sample {q : ℕ} (i : K) (a : OrdinaryFamily I C q)
    (p : Y) (v : Fin q → E) (s : Finset K) :
    sample I C (partitionSlotMap I C w R q i a) p v s =
      w.rho i p • downSlot i (sample I C a p v) s := by
  by_cases hi : i ∈ s
  · simp [sample,partitionSlotMap,downSlot,hi]
  · by_cases hp : p ∈ C.cell s
    · let z : C.cell s := ⟨p,hp⟩
      by_cases hu : p ∈ C.cell (insert i s)
      · let z' : C.cell (insert i s) := ⟨p,hu⟩
        have ht := congrArg (fun f : E [⋀^Fin q]→L[ℝ] ℂ => f v)
          ((R.oneSlot q i s).choose_spec.1 (a (insert i s)) z')
        simp only [sample,partitionSlotMap,downSlot,hi,ite_false,dite_eq_left hp,dite_eq_left hu,
          LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
        change slotSign s i • ((R.oneSlot q i s).choose (a (insert i s))).val z v =
          w.rho i p • (slotSign s i • (a (insert i s)).val z' v)
        exact (congrArg (fun b : ℂ => slotSign s i • b) ht).trans (smul_comm _ _ _)
      · have ht := (R.oneSlot q i s).choose_spec.2 (a (insert i s)) z hu
        simp only [sample,partitionSlotMap,downSlot,hi,ite_false,dite_eq_left hp,dite_eq_right hu,
          LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
        change ((slotSign s i : ℝ) : ℂ) * ((R.oneSlot q i s).choose (a (insert i s))).val z v = _
        have htv : ((R.oneSlot q i s).choose (a (insert i s))).val z v = 0 :=
          (congrArg (fun f : E [⋀^Fin q]→L[ℝ] ℂ => f v) ht).trans (by rfl)
        rw [htv,mul_zero]
        simp
    · have hu : p ∉ C.cell (insert i s) := fun h => hp (C.anti (Finset.subset_insert i s) h)
      simp [sample,downSlot,hp,hi,hu]

theorem ordinary_mixed_slot {q : ℕ} (i l : K) (a : OrdinaryFamily I C q)
    (s : Finset K) (p : C.cell s) (v : Fin q → E) :
    (restrictSlotMap I C w R q i (partitionSlotMap I C w R q l a) s).val p v +
      (partitionSlotMap I C w R q l (restrictSlotMap I C w R q i a) s).val p v =
      if i=l then w.rho l p.val • (a s).val p v else 0 := by
  let g := sample I C a p.val v
  let z := w.rho l p.val
  have ha : (restrictSlotMap I C w R q i (partitionSlotMap I C w R q l a) s).val p v =
      z • upSlot i (downSlot l g) s := by
    rw [restrictSlot_at]
    by_cases hi : i ∈ s
    · rw [upSlot,ite_eq_left hi,upSlot,ite_eq_left hi,partitionSlot_sample]
      exact smul_comm _ _ _
    · simp [upSlot,hi]
  have hb : (partitionSlotMap I C w R q l (restrictSlotMap I C w R q i a) s).val p v =
      z • downSlot l (upSlot i g) s := by
    rw [← sample_in I C _ s p v,partitionSlot_sample]
    by_cases hl : l ∈ s
    · simp [downSlot,hl]
    · simp only [downSlot,ite_eq_right hl]
      by_cases hz : z = 0
      · simp only [show w.rho l p.val = 0 from hz,hz,zero_smul]
      · let p' : C.cell (insert l s) := ⟨p.val,insert_of_weight_ne_zero I C w l s p hz⟩
        exact congrArg (fun b : ℂ => z • (slotSign s l • b))
          ((sample_in I C _ (insert l s) p' v).trans (restrictSlot_at I C w R i a (insert l s) p' v))
  rw [ha,hb,← smul_add,slot_anticommutator]
  by_cases h : i=l
  · rw [ite_eq_left h,ite_eq_left h]
    exact congrArg (z • ·) (sample_in I C a s p v)
  · rw [ite_eq_right h,ite_eq_right h,smul_zero]

private def evaluateFamily (q : ℕ) (s : Finset K) (p : C.cell s) (v : Fin q → E) :
    OrdinaryFamily I C q →ₗ[ℂ] ℂ where
  toFun a := (a s).val p v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Original generic ordinary mixed-slot and finite-sum contraction argument. -/
theorem ordinary_contraction (q : ℕ) :
    (ordinaryDelta I C w R q).comp (ordinaryH I C w R q) +
      (ordinaryH I C w R q).comp (ordinaryDelta I C w R q) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  funext s
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let ev := evaluateFamily I C q s p v
  change ev (ordinaryDelta I C w R q (ordinaryH I C w R q a) +
    ordinaryH I C w R q (ordinaryDelta I C w R q a)) = ev a
  simp only [ordinaryDelta,ordinaryH,LinearMap.sum_apply,map_sum,map_add]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  have h (i l : K) :
      ev (restrictSlotMap I C w R q i (partitionSlotMap I C w R q l a)) +
      ev (partitionSlotMap I C w R q l (restrictSlotMap I C w R q i a)) =
        if i=l then w.rho l p.val • ev a else 0 :=
    ordinary_mixed_slot I C w R i l a s p v
  simp_rw [h]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Complex.real_smul]
  rw [← Finset.sum_mul,← Complex.ofReal_sum,w.unity s p,Complex.ofReal_one,one_mul]

end GenericOrdinary

section ActualFilled

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SC01 DR01 GC01 DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02ActualRelativeHorizontal
open DR02ActualOrdinaryWeighted DR02ActualOrdinaryHorizontal

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "IF" => 𝓡∂ 4
local notation "P" => (rawSelected x d n hn raw)
local notation "j₀" => inclusion (actualBoundary x d n hn) true

attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable
local instance : LinearOrder ↥((P).partition.labels) := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq ↥((P).partition.labels) :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

private theorem mem_actual_cell (s : Finset ↥((P).partition.labels)) (p : F) :
    p ∈ W x d n hn raw s ↔
      ∀ i ∈ s, j₀ p ∈ (P).S ((P).partition.index i).val := by
  constructor
  · intro hp i hi; exact mem_iInter₂.mp hp i hi
  · intro hp; exact mem_iInter₂.mpr hp

/-- The original selected Raw cells on the entire actual filled manifold,
not CP969's independently chosen ambient open N. -/
def filledCover : NativeCoverFamily ↥((P).partition.labels) F where
  cell := W x d n hn raw
  anti := by
    intro s t h
    exact actual_W_anti x d n hn raw h
  ball := fun i => j₀ ⁻¹' ((P).S ((P).partition.index i).val)
  insert_cell := by
    intro s i
    ext p
    change p ∈ W x d n hn raw (insert i s) ↔
      p ∈ W x d n hn raw s ∧ j₀ p ∈ (P).S ((P).partition.index i).val
    rw [mem_actual_cell, mem_actual_cell]
    constructor
    · intro h
      exact ⟨fun l hl => h l (Finset.mem_insert_of_mem hl),
        h i (Finset.mem_insert_self i s)⟩
    · rintro ⟨hs, hi⟩ l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hi
      · exact hs l hl

theorem filled_cell (s : Finset ↥((P).partition.labels)) :
    (filledCover x d n hn raw).cell s = W x d n hn raw s := rfl

def rho (i : ↥((P).partition.labels)) (p : F) : ℝ :=
  (P).partition.weight i.val (j₀ p)

theorem rho_smooth (i : ↥((P).partition.labels)) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF 𝓘(ℝ,ℝ) ∞ (rho x d n hn raw i) := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := (actualGC01Data x d n hn).atlas
  let := (actualDoubleAtlasClasses (actualGC01Data x d n hn)).1
  exact ((P).partition.smooth i).comp
    (actualFirstCopy_contMDiff x d n hn (actualGC01Data x d n hn))

theorem rho_support (i : ↥((P).partition.labels)) :
    tsupport (rho x d n hn raw i) ⊆ (filledCover x d n hn raw).ball i := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let := (actualGC01Data x d n hn).atlas
  have hj : Continuous (j₀ : F → _) :=
    (actualFirstCopy_contMDiff x d n hn (actualGC01Data x d n hn)).continuous
  have hp : tsupport (rho x d n hn raw i) ⊆ j₀ ⁻¹' tsupport ((P).partition.weight i.val) :=
    closure_minimal (fun _ hz => subset_closure hz) (isClosed_closure.preimage hj)
  intro p h
  exact (P).partition.subordinate i (hp h)

theorem rho_unity (s : Finset ↥((P).partition.labels)) (p : (filledCover x d n hn raw).cell s) :
    ∑ i : ↥((P).partition.labels), rho x d n hn raw i p.val = 1 := by
  change (∑ i : ↥((P).partition.labels), (P).partition.weight i.val (j₀ p.val)) = 1
  have hu : (Finset.univ : Finset ↥((P).partition.labels)) = (P).partition.labels.attach := by
    ext i
    simp
  rw [hu]
  exact (Finset.sum_attach (P).partition.labels (fun a => (P).partition.weight a (j₀ p.val))).trans
    ((P).partition.unity (j₀ p.val) ⟨p.val,rfl⟩)

private theorem rho_on_cell_support (i : ↥((P).partition.labels)) (s : Finset ↥((P).partition.labels))
    {p : W x d n hn raw s}
    (hp : p ∈ tsupport (fun z : W x d n hn raw s => rho x d n hn raw i z.val)) :
    p.val ∈ W x d n hn raw (insert i s) := by
  have hs : tsupport (fun z : W x d n hn raw s => rho x d n hn raw i z.val) ⊆
      (Subtype.val : W x d n hn raw s → F) ⁻¹' tsupport (rho x d n hn raw i) :=
    closure_minimal (fun _ hz => subset_closure hz) (isClosed_closure.preimage continuous_subtype_val)
  have hh : p.val ∈ (filledCover x d n hn raw).ball i :=
    rho_support x d n hn raw i (hs hp)
  apply (mem_actual_cell x d n hn raw _ _).mpr
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact hh
  · exact (mem_actual_cell x d n hn raw s p.val).mp p.property l hl

/-- Verified Raw partition on the same filled atlas and original cells. -/
def actualPartition :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    OrdinaryPartition IF (filledCover x d n hn raw) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact
    { rho := rho x d n hn raw
      smooth := rho_smooth x d n hn raw
      subordinate := rho_support x d n hn raw
      unity := rho_unity x d n hn raw }

/-- Verify the local input of the original generic construction using the same
ordinaryPull and actual weighted extension on the original Raw cells. -/
def actualReceivers :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    OrdinaryCellReceivers IF (filledCover x d n hn raw) (actualPartition x d n hn raw) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  refine
    { pull := @ordinaryPull x d n hn
      pull_inside := ?_
      oneSlot := ?_ }
  · intro U V uv q a p
    exact ordinaryPull_inside x d n hn uv q a p
  · intro q i s
    refine ⟨ordinaryOneCell x d n hn raw i s q, ?_, ?_⟩
    · intro a p
      exact ordinaryOneCell_inside x d n hn raw i s q a p
    · intro a p hp
      have hs : p ∉ tsupport (fun z : W x d n hn raw s => rho x d n hn raw i z.val) :=
        fun hz => hp (rho_on_cell_support x d n hn raw i s hz)
      exact ordinaryOneCell_outside x d n hn raw i s q a p hs

local notation "C₀" => (filledCover x d n hn raw)
local notation "w₀" => (actualPartition x d n hn raw)
local notation "R₀" => (actualReceivers x d n hn raw)

/-- Extensional uniqueness for the chosen lift on the original two regions.
The proof does not identify the witness by unfolding Classical.choose. -/
private theorem chosen_actual_lift_eq (q : ℕ) (i : ↥((P).partition.labels))
    (s : Finset ↥((P).partition.labels)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ((R₀).oneSlot q i s).choose = ordinaryOneCell x d n hn raw i s q := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  let hex := (R₀).oneSlot q i s
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext p
  change (hex.choose a).val p = (ordinaryOneCell x d n hn raw i s q a).val p
  by_cases hp : p.val ∈ W x d n hn raw (insert i s)
  · let y : W x d n hn raw (insert i s) := ⟨p.val,hp⟩
    exact (hex.choose_spec.1 a y).trans (ordinaryOneCell_inside x d n hn raw i s q a y).symm
  · have hs : p ∉ tsupport (fun z : W x d n hn raw s => rho x d n hn raw i z.val) :=
      fun hz => hp (rho_on_cell_support x d n hn raw i s hz)
    exact (hex.choose_spec.2 a p hp).trans (ordinaryOneCell_outside x d n hn raw i s q a p hs).symm

private theorem absUpward_at_current (q : ℕ) (i : ↥((P).partition.labels))
    (a : AbsFamily x d n hn raw q) (s : Finset ↥((P).partition.labels)) :
    absUpward x d n hn raw q i a s =
      if i ∈ s then (slotSign (s.erase i) i : ℂ) •
        ordinaryPull x d n hn (actual_W_anti x d n hn raw (Finset.erase_subset i s)) q (a (s.erase i))
      else 0 := by
  by_cases hi : i ∈ s
  · simp only [absUpward,LinearMap.pi_apply,hi,ite_true,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.proj_apply]
  · simp only [absUpward,LinearMap.pi_apply,hi,ite_false,LinearMap.zero_apply]

private theorem absDownward_at_current (q : ℕ) (i : ↥((P).partition.labels))
    (a : AbsFamily x d n hn raw q) (s : Finset ↥((P).partition.labels)) :
    absDownward x d n hn raw q i a s =
      if i ∈ s then 0 else (slotSign s i : ℂ) • ordinaryOneCell x d n hn raw i s q (a (insert i s)) := by
  by_cases hi : i ∈ s
  · simp only [absDownward,LinearMap.pi_apply,hi,ite_true,LinearMap.zero_apply]
  · simp only [absDownward,LinearMap.pi_apply,hi,ite_false,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.proj_apply]

/-- Exact readback of the restriction term using the literal ordinaryPull. -/
theorem actual_restrict_slot_exact (q : ℕ) (i : ↥((P).partition.labels)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    restrictSlotMap IF C₀ w₀ R₀ q i = absUpward x d n hn raw q i := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  apply LinearMap.ext
  intro a
  funext s
  refine Eq.trans ?_ (absUpward_at_current x d n hn raw q i a s).symm
  by_cases hi : i ∈ s
  · simp only [restrictSlotMap,hi,ite_true,LinearMap.pi_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]; rfl
  · simp only [restrictSlotMap,hi,ite_false,LinearMap.pi_apply,LinearMap.zero_apply]

/-- Exact readback of the weighted term via uniqueness of the two-region lift. -/
theorem actual_partition_slot_exact (q : ℕ) (i : ↥((P).partition.labels)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    partitionSlotMap IF C₀ w₀ R₀ q i = absDownward x d n hn raw q i := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  apply LinearMap.ext
  intro a
  funext s
  refine Eq.trans ?_ (absDownward_at_current x d n hn raw q i a s).symm
  by_cases hi : i ∈ s
  · simp only [partitionSlotMap,hi,ite_true,LinearMap.pi_apply,LinearMap.zero_apply]
  · simp only [partitionSlotMap,hi,ite_false,LinearMap.pi_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    change (slotSign s i : ℂ) • (((R₀).oneSlot q i s).choose (a (insert i s))) =
      (slotSign s i : ℂ) • ordinaryOneCell x d n hn raw i s q (a (insert i s))
    rw [chosen_actual_lift_eq x d n hn raw q i s]; rfl

theorem actual_ordinaryDelta_exact (q : ℕ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ordinaryDelta IF C₀ w₀ R₀ q = absDelta x d n hn raw q := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  unfold ordinaryDelta absDelta
  exact Finset.sum_congr rfl (fun i _ => actual_restrict_slot_exact x d n hn raw q i)

theorem actual_ordinaryH_exact (q : ℕ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ordinaryH IF C₀ w₀ R₀ q = absH x d n hn raw q := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  unfold ordinaryH absH
  exact Finset.sum_congr rfl (fun i _ => actual_partition_slot_exact x d n hn raw q i)

/-- Actual ordinary SC14 source requalification on the original filled F.
This derives the DR02 equation from the generic supplier, not from the
already-proved DR02 ordinary contraction. -/
theorem ordinary_row_from_SC14_requalified (q : ℕ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (absDelta x d n hn raw q).comp (absH x d n hn raw q) +
      (absH x d n hn raw q).comp (absDelta x d n hn raw q) = LinearMap.id := by
  let := capFilledChartedSpace x d n hn
  let := capFilledIsManifold x d n hn
  have hh := ordinary_contraction IF C₀ w₀ R₀ q
  rw [actual_ordinaryDelta_exact,actual_ordinaryH_exact] at hh
  exact hh

end ActualFilled

#print axioms ordinary_mixed_slot
#print axioms ordinary_contraction
#print axioms actualReceivers
#print axioms actual_restrict_slot_exact
#print axioms actual_partition_slot_exact
#print axioms actual_ordinaryDelta_exact
#print axioms actual_ordinaryH_exact
#print axioms ordinary_row_from_SC14_requalified

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02SC14OrdinarySupplierCurrent
