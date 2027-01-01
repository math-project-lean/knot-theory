import DR02RelativeWeightDefect

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Function Manifold Topology Finset
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeHorizontal
open SC01 DR01 GC01 DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction
open DR02RelativeWeightDefect DR02OriginalRelativeZeroActualConsumer
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

section Signs1062

variable {K : Type*} [LinearOrder K] [DecidableEq K]
def slotSign (s : Finset K) (i : K) : ℝ := (-1 : ℝ) ^ (s.filter (· < i)).card
theorem slotSign_sq (s : Finset K) (i : K) : slotSign s i * slotSign s i = 1 := by
  unfold slotSign; rw [← mul_pow]; simp
theorem slotSign_insert {s : Finset K} {j : K} (hj : j ∉ s) (i : K) :
    slotSign (insert j s) i = (if j < i then -1 else 1) * slotSign s i := by
  unfold slotSign
  by_cases h : j < i
  · have eq : (insert j s).filter (· < i) = insert j (s.filter (· < i)) := by ext z; by_cases hz : z = j <;> simp [hz,h]
    rw [eq,Finset.card_insert_of_notMem (fun hj' => hj (Finset.mem_filter.mp hj').1),pow_succ,ite_eq_left h,mul_comm]
  · have eq : (insert j s).filter (· < i) = s.filter (· < i) := by ext z; by_cases hz : z = j <;> simp [hz,h]
    rw [eq,ite_eq_right h,one_mul]
theorem slotSign_anticomm {s : Finset K} {i j : K} (hi : i ∉ s) (hj : j ∉ s) (ne : i ≠ j) :
    slotSign (insert i s) j * slotSign s i = -(slotSign (insert j s) i * slotSign s j) := by
  rw [slotSign_insert hi,slotSign_insert hj]
  rcases lt_or_gt_of_ne ne with h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]; ring
  · rw [ite_eq_right (not_lt_of_ge h.le),ite_eq_left h]; ring
end Signs1062
section Signs1064

variable {K V : Type*} [LinearOrder K] [DecidableEq K] [AddCommGroup V] [Module ℝ V]
def upSlot (i : K) (c : Finset K → V) (s : Finset K) : V :=
  if i ∈ s then slotSign (s.erase i) i • c (s.erase i) else 0
def downSlot (j : K) (c : Finset K → V) (s : Finset K) : V :=
  if j ∈ s then 0 else slotSign s j • c (insert j s)
theorem slot_anticommutator (i j : K) (c : Finset K → V) (s : Finset K) :
    upSlot i (downSlot j c) s + downSlot j (upSlot i c) s = if i=j then c s else 0 := by
  by_cases eq : i = j
  · subst j
    by_cases h : i ∈ s
    · simp only [upSlot,downSlot,ite_eq_left h,Finset.notMem_erase,ite_false,Finset.insert_erase h,
        smul_smul,slotSign_sq,one_smul,add_zero,ite_true]
    · simp only [upSlot,downSlot,ite_eq_right h,Finset.mem_insert_self,ite_true,Finset.erase_insert h,
        smul_smul,slotSign_sq,one_smul,zero_add]
  · rw [ite_eq_right eq]
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s
      · simp [upSlot,downSlot,hi,hj,(Ne.symm eq)]
      · let b := s.erase i
        have ib : i ∉ b := notMem_erase _ _
        have jb : j ∉ b := fun h => hj (mem_of_mem_erase h)
        have sform : insert i b = s := insert_erase hi
        rw [← sform]
        have er : (insert j (insert i b)).erase i = insert j b := by
          ext a
          simp [Finset.mem_insert, Finset.mem_erase]
          grind
        simp [upSlot, downSlot, Finset.mem_insert, ib, jb, eq, Ne.symm eq, er, smul_smul]
        rw [← add_smul]
        rw [slotSign_insert ib,slotSign_insert jb]
        rcases lt_or_gt_of_ne eq with h|h
        · rw [ite_eq_left h,ite_eq_right (not_lt_of_ge h.le)]; ring_nf; exact zero_smul _ _
        · rw [ite_eq_right (not_lt_of_ge h.le),ite_eq_left h]; ring_nf; exact zero_smul _ _
    · simp [upSlot,downSlot,hi,eq]
end Signs1064

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "IF" => 𝓡∂ 4
local notation "P" => (rawSelected x d n hn raw)

local notation "j₀" => inclusion (actualBoundary x d n hn) true
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

/-- The archived SC14 order algorithm, on original distinct GC10 slots. -/
@[instance_reducible] def slotOrder : LinearOrder ↥((P).partition.labels) :=
  LinearOrder.lift' (Fintype.equivFin ↥((P).partition.labels)) (Fintype.equivFin ↥((P).partition.labels)).injective

abbrev Family (k : ℕ) := ∀ s : Finset ↥((P).partition.labels), localRelative x d n hn (W x d n hn raw s) k

section
local instance : LinearOrder ↥((P).partition.labels) := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq ↥((P).partition.labels) :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

def upward (k : ℕ) (i : ↥((P).partition.labels)) : Module.End ℂ (Family x d n hn raw k) :=
  LinearMap.pi (fun s => if i ∈ s then
    (slotSign (s.erase i) i : ℂ) •
      (relPull x d n hn (actual_W_anti x d n hn raw (Finset.erase_subset i s)) k).comp
        (LinearMap.proj (s.erase i)) else 0)

def downward (k : ℕ) (i : ↥((P).partition.labels)) : Module.End ℂ (Family x d n hn raw k) :=
  LinearMap.pi (fun s => if i ∈ s then 0 else
    (slotSign s i : ℂ) •
      (actualOneCell x d n hn raw i s k).comp (LinearMap.proj (insert i s)))

def delta (k : ℕ) : Module.End ℂ (Family x d n hn raw k) := ∑ i,upward x d n hn raw k i
def H (k : ℕ) : Module.End ℂ (Family x d n hn raw k) := ∑ i,downward x d n hn raw k i

private theorem inc_deriv {U V : TopologicalSpace.Opens F} (uv : U ≤ V) (p : U) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    mfderiv IF IF (fun z : U => (⟨z.val,uv z.property⟩ : V)) p =
      ContinuousLinearMap.id ℝ E4 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let f : U → V := fun z => ⟨z.val,uv z.property⟩
  have hf : ContMDiff IF IF ∞ f :=
    (ContMDiff.subtypeVal_comp_iff V f).mp contMDiff_subtype_val
  have hv : ContMDiff IF IF ∞ (Subtype.val : V → F) := contMDiff_subtype_val
  have fd := mfderiv_comp p (hv.mdifferentiable (by simp) (f p)) (hf.mdifferentiable (by simp) p)
  change mfderiv IF IF (Subtype.val : U → F) p =
    (mfderiv IF IF (Subtype.val : V → F) (f p)).comp (mfderiv IF IF f p) at fd
  rw [GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity] at fd
  exact fd.symm

private theorem restriction_at {U V : TopologicalSpace.Opens F} (uv : U ≤ V) (k : ℕ)
    (a : localRelative x d n hn V k) (p : U) :
    letI := capFilledChartedSpace x d n hn
    (relPull x d n hn uv k a).val.val p = a.val.val (⟨p.val,uv p.property⟩ : V) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  rw [relPull_val]
  change (a.val.val (⟨p.val,uv p.property⟩ : V)).compContinuousLinearMap
    (mfderiv IF IF (fun z : U => (⟨z.val,uv z.property⟩ : V)) p) = _
  rw [inc_deriv x d n hn uv p]
  rfl

private theorem memW (s : Finset ↥((P).partition.labels)) (p : F) :
    p ∈ W x d n hn raw s ↔
      ∀ i ∈ s, j₀ p ∈ (P).S ((P).partition.index i).val := by
  constructor
  · intro hp i hi; exact mem_iInter₂.mp hp i hi
  · intro hp; exact mem_iInter₂.mpr hp

private def weight (i : ↥((P).partition.labels)) (p : F) : ℝ := (P).partition.weight i.val (j₀ p)

private theorem nonzeroWeight_insert (s : Finset ↥((P).partition.labels)) (i : ↥((P).partition.labels))
    (p : W x d n hn raw s) (hi : weight x d n hn raw i p.val ≠ 0) :
    p.val ∈ W x d n hn raw (insert i s) := by
  apply (memW x d n hn raw _ _).mpr
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact (P).partition.subordinate l (subset_closure hi)
  · exact (memW x d n hn raw s p.val).mp p.property l hl

private theorem supportWeight_insert (s : Finset ↥((P).partition.labels)) (i : ↥((P).partition.labels))
    (p : W x d n hn raw s)
    (hp : p ∈ tsupport (fun y : W x d n hn raw s => weight x d n hn raw i y.val)) :
    p.val ∈ W x d n hn raw (insert i s) := by
  letI := capFilledChartedSpace x d n hn
  letI := (actualGC01Data x d n hn).atlas
  let f := fun y : W x d n hn raw s => j₀ y.val
  have hfc : Continuous f :=
    (actualFirstCopy_contMDiff x d n hn (actualGC01Data x d n hn)).continuous.comp continuous_subtype_val
  have hs : tsupport (fun y : W x d n hn raw s => weight x d n hn raw i y.val) ⊆
      f ⁻¹' tsupport ((P).partition.weight i.val) :=
    closure_minimal (fun _ hy => subset_closure hy) (isClosed_closure.preimage hfc)
  apply (memW x d n hn raw _ _).mpr
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · exact (P).partition.subordinate l (hs hp)
  · exact (memW x d n hn raw s p.val).mp p.property l hl

private def sample {k : ℕ} (c : Family x d n hn raw k) (p : F) (v : Fin k → E4)
    (s : Finset ↥((P).partition.labels)) : ℂ := by
  letI := capFilledChartedSpace x d n hn
  classical
  exact if hp : p ∈ W x d n hn raw s then (c s).val.val ⟨p,hp⟩ v else 0

private theorem sample_in {k : ℕ} (c : Family x d n hn raw k)
    (s : Finset ↥((P).partition.labels)) (p : W x d n hn raw s) (v : Fin k → E4) :
    letI := capFilledChartedSpace x d n hn
    sample x d n hn raw c p.val v s = (c s).val.val p v := by
  simp [sample,p.property]

set_option maxHeartbeats 450000 in
private theorem up_at {k : ℕ} (i : ↥((P).partition.labels)) (c : Family x d n hn raw k)
    (s : Finset ↥((P).partition.labels)) (p : W x d n hn raw s) (v : Fin k → E4) :
    letI := capFilledChartedSpace x d n hn
    (upward x d n hn raw k i c s).val.val p v =
      upSlot i (sample x d n hn raw c p.val v) s := by
  letI := capFilledChartedSpace x d n hn
  by_cases hi : i ∈ s
  · let h := actual_W_anti x d n hn raw (Finset.erase_subset i s)
    have hp : p.val ∈ W x d n hn raw (s.erase i) := h p.property
    simp only [upward,LinearMap.pi_apply,hi,ite_true,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,upSlot]
    rw [show sample x d n hn raw c p.val v (s.erase i) = (c (s.erase i)).val.val ⟨p.val,hp⟩ v from
      sample_in x d n hn raw c (s.erase i) ⟨p.val,hp⟩ v]
    change ((slotSign (s.erase i) i : ℝ) : ℂ) *
      (relPull x d n hn h k (c (s.erase i))).val.val p v = _
    exact congrArg (fun b : ℂ => ((slotSign (s.erase i) i : ℝ) : ℂ) * b)
      (congrArg (fun A : E4 [⋀^Fin k]→L[ℝ] ℂ => A v) (restriction_at x d n hn h k (c (s.erase i)) p))
  · simp [upward,upSlot,hi]

set_option maxHeartbeats 450000 in
private theorem one_inside {k : ℕ} (i : ↥((P).partition.labels)) (s : Finset ↥((P).partition.labels))
    (a : localRelative x d n hn (W x d n hn raw (insert i s)) k)
    (p : W x d n hn raw (insert i s)) :
    letI := capFilledChartedSpace x d n hn
    (actualOneCell x d n hn raw i s k a).val.val
      ⟨p.val,actual_W_anti x d n hn raw (Finset.subset_insert i s) p.property⟩ =
        weight x d n hn raw i p.val • a.val.val p := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let h := actual_W_anti x d n hn raw (Finset.subset_insert i s)
  have ht : (relPull x d n hn h k (actualOneCell x d n hn raw i s k a)).val.val p =
      weight x d n hn raw i p.val • a.val.val p :=
    actualOneCell_inside x d n hn raw i s k a p
  exact (restriction_at x d n hn h k (actualOneCell x d n hn raw i s k a) p).symm.trans ht

set_option maxHeartbeats 520000 in
private theorem down_sample {k : ℕ} (i : ↥((P).partition.labels)) (c : Family x d n hn raw k)
    (p : F) (v : Fin k → E4) (s : Finset ↥((P).partition.labels)) :
    sample x d n hn raw (downward x d n hn raw k i c) p v s =
      weight x d n hn raw i p • downSlot i (sample x d n hn raw c p v) s := by
  letI := capFilledChartedSpace x d n hn
  by_cases hi : i ∈ s
  · simp [sample,downward,downSlot,hi]
  · by_cases hp : p ∈ W x d n hn raw s
    · let z : W x d n hn raw s := ⟨p,hp⟩
      by_cases hu : p ∈ W x d n hn raw (insert i s)
      · let z' : W x d n hn raw (insert i s) := ⟨p,hu⟩
        have ht := congrArg (fun A : E4 [⋀^Fin k]→L[ℝ] ℂ => A v)
          (one_inside x d n hn raw i s (c (insert i s)) z')
        simp only [sample,downward,downSlot,hi,ite_false,dite_eq_left hp,dite_eq_left hu,
          LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
        change slotSign s i • (actualOneCell x d n hn raw i s k (c (insert i s))).val.val z v =
          weight x d n hn raw i p • (slotSign s i • (c (insert i s)).val.val z' v)
        exact (congrArg (fun b : ℂ => slotSign s i • b) ht).trans (smul_comm _ _ _)
      · have hs : z ∉ tsupport (fun y : W x d n hn raw s => weight x d n hn raw i y.val) :=
          fun hz => hu (supportWeight_insert x d n hn raw s i z hz)
        have ht := actualOneCell_outside x d n hn raw i s k (c (insert i s)) z hs
        simp only [sample, downward, downSlot, hi, ite_false, dite_eq_left hp,
          dite_eq_right hu, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        change ((slotSign s i : ℝ) : ℂ) * (actualOneCell x d n hn raw i s k (c (insert i s))).val.val z v = _
        have htv : (actualOneCell x d n hn raw i s k (c (insert i s))).val.val z v = 0 :=
          (congrArg (fun A : E4 [⋀^Fin k]→L[ℝ] ℂ => A v) ht).trans (by rfl)
        rw [htv, mul_zero]
        simp
    · have hno : p ∉ W x d n hn raw (insert i s) :=
        fun h => hp (actual_W_anti x d n hn raw (Finset.subset_insert i s) h)
      simp [sample,downSlot,hp,hi,hno]

private theorem slot_at {k : ℕ} (i l : ↥((P).partition.labels)) (c : Family x d n hn raw k)
    (s : Finset ↥((P).partition.labels)) (p : W x d n hn raw s) (v : Fin k → E4) :
    letI := capFilledChartedSpace x d n hn
    (upward x d n hn raw k i (downward x d n hn raw k l c) s).val.val p v +
      (downward x d n hn raw k l (upward x d n hn raw k i c) s).val.val p v =
      if i=l then weight x d n hn raw l p.val • (c s).val.val p v else 0 := by
  letI := capFilledChartedSpace x d n hn
  let g := sample x d n hn raw c p.val v
  let w := weight x d n hn raw l p.val
  have ha : (upward x d n hn raw k i (downward x d n hn raw k l c) s).val.val p v =
      w • upSlot i (downSlot l g) s := by
    rw [up_at]
    by_cases hi : i ∈ s
    · rw [upSlot,ite_eq_left hi,upSlot,ite_eq_left hi,down_sample]
      exact smul_comm _ _ _
    · simp [upSlot,hi]
  have hb : (downward x d n hn raw k l (upward x d n hn raw k i c) s).val.val p v =
      w • downSlot l (upSlot i g) s := by
    rw [← sample_in x d n hn raw _ s p v,down_sample]
    by_cases hl : l ∈ s
    · simp [downSlot,hl]
    · simp only [downSlot,ite_eq_right hl]
      by_cases hw : w = 0
      · simp only [show weight x d n hn raw l p.val = 0 from hw, hw, zero_smul]
      · let p' : W x d n hn raw (insert l s) :=
          ⟨p.val,nonzeroWeight_insert x d n hn raw s l p hw⟩
        exact congrArg (fun b : ℂ => w • (slotSign s l • b))
          ((sample_in x d n hn raw _ (insert l s) p' v).trans
            (up_at x d n hn raw i c (insert l s) p' v))
  rw [ha,hb,← smul_add,slot_anticommutator]
  by_cases hij : i=l
  · rw [ite_eq_left hij,ite_eq_left hij]
    exact congrArg (w • ·) (sample_in x d n hn raw c s p v)
  · rw [ite_eq_right hij,ite_eq_right hij,smul_zero]

private def evalFamily (k : ℕ) (s : Finset ↥((P).partition.labels)) (p : W x d n hn raw s) (v : Fin k → E4) :
    Family x d n hn raw k →ₗ[ℂ] ℂ := by
  letI := capFilledChartedSpace x d n hn
  exact { toFun := fun c => (c s).val.val p v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }

private theorem weight_unity (p : F) : (∑ i : ↥((P).partition.labels),weight x d n hn raw i p) = 1 := by
  change (∑ i : ↥((P).partition.labels),(P).partition.weight i.val (j₀ p)) = 1
  have hu : (Finset.univ : Finset ↥((P).partition.labels)) = (P).partition.labels.attach := by ext i; simp
  rw [hu]
  exact (Finset.sum_attach (P).partition.labels (fun a => (P).partition.weight a (j₀ p))).trans
    ((P).partition.unity (j₀ p) ⟨p,rfl⟩)

/-- All original relative horizontal degrees, including the empty label set. -/
theorem actual_horizontal_anticommutator (k : ℕ) :
    (delta x d n hn raw k).comp (H x d n hn raw k) +
      (H x d n hn raw k).comp (delta x d n hn raw k) = LinearMap.id := by
  letI := capFilledChartedSpace x d n hn
  apply LinearMap.ext
  intro c
  funext s
  apply Subtype.ext
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let ev := evalFamily x d n hn raw k s p v
  change ev (delta x d n hn raw k (H x d n hn raw k c) +
    H x d n hn raw k (delta x d n hn raw k c)) = ev c
  simp only [delta,H,LinearMap.sum_apply,map_sum,map_add]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  have h (i l : ↥((P).partition.labels)) :
      ev (upward x d n hn raw k i (downward x d n hn raw k l c)) +
      ev (downward x d n hn raw k l (upward x d n hn raw k i c)) =
        if i=l then weight x d n hn raw l p.val • ev c else 0 :=
    slot_at x d n hn raw i l c s p v
  simp_rw [h]
  have hs : (∑ i : ↥((P).partition.labels),weight x d n hn raw i p.val) = 1 := weight_unity x d n hn raw p.val
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.real_smul]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul]
end

#print axioms slotOrder
#print axioms delta
#print axioms H
#print axioms actual_horizontal_anticommutator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualRelativeHorizontal
