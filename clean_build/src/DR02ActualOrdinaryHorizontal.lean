import DR02ActualOrdinaryWeighted

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Function Manifold Topology Finset
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualOrdinaryHorizontal
open SC01 DR01 GC01 DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction
open DR02RelativeWeightDefect DR02OriginalRelativeZeroActualConsumer
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold

open DR02ActualRelativeHorizontal DR02ActualOrdinaryWeighted
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "F" => SC01.Filled x d n
local notation "IF" => 𝓡∂ 4
local notation "P" => (rawSelected x d n hn raw)

local notation "j₀" => inclusion (actualBoundary x d n hn) true
attribute [local irreducible] rawSelected
attribute [local instance] Classical.propDecidable

abbrev AbsFamily (k : ℕ) := ∀ s : Finset ↥((P).partition.labels), localForms x d n hn (W x d n hn raw s) k

section
local instance : LinearOrder ↥((P).partition.labels) := slotOrder x d n hn raw
@[instance_reducible] local instance : DecidableEq ↥((P).partition.labels) :=
  letI : DecidableEq (Double (actualBoundary x d n hn)) := Classical.decEq _
  fun a b => a.instDecidableEq b

def absUpward (k : ℕ) (i : ↥((P).partition.labels)) : Module.End ℂ (AbsFamily x d n hn raw k) :=
  LinearMap.pi (fun s => if i ∈ s then
    (slotSign (s.erase i) i : ℂ) •
      (ordinaryPull x d n hn (actual_W_anti x d n hn raw (Finset.erase_subset i s)) k).comp
        (LinearMap.proj (s.erase i)) else 0)

def absDownward (k : ℕ) (i : ↥((P).partition.labels)) : Module.End ℂ (AbsFamily x d n hn raw k) :=
  LinearMap.pi (fun s => if i ∈ s then 0 else
    (slotSign s i : ℂ) •
      (ordinaryOneCell x d n hn raw i s k).comp (LinearMap.proj (insert i s)))

def absDelta (k : ℕ) : Module.End ℂ (AbsFamily x d n hn raw k) := ∑ i,absUpward x d n hn raw k i
def absH (k : ℕ) : Module.End ℂ (AbsFamily x d n hn raw k) := ∑ i,absDownward x d n hn raw k i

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

private def sample {k : ℕ} (c : AbsFamily x d n hn raw k) (p : F) (v : Fin k → E4)
    (s : Finset ↥((P).partition.labels)) : ℂ := by
  letI := capFilledChartedSpace x d n hn
  classical
  exact if hp : p ∈ W x d n hn raw s then (c s).val ⟨p,hp⟩ v else 0

private theorem sample_in {k : ℕ} (c : AbsFamily x d n hn raw k)
    (s : Finset ↥((P).partition.labels)) (p : W x d n hn raw s) (v : Fin k → E4) :
    letI := capFilledChartedSpace x d n hn
    sample x d n hn raw c p.val v s = (c s).val p v := by
  simp [sample,p.property]

set_option maxHeartbeats 450000 in
private theorem up_at {k : ℕ} (i : ↥((P).partition.labels)) (c : AbsFamily x d n hn raw k)
    (s : Finset ↥((P).partition.labels)) (p : W x d n hn raw s) (v : Fin k → E4) :
    letI := capFilledChartedSpace x d n hn
    (absUpward x d n hn raw k i c s).val p v =
      upSlot i (sample x d n hn raw c p.val v) s := by
  letI := capFilledChartedSpace x d n hn
  by_cases hi : i ∈ s
  · let h := actual_W_anti x d n hn raw (Finset.erase_subset i s)
    have hp : p.val ∈ W x d n hn raw (s.erase i) := h p.property
    simp only [absUpward,LinearMap.pi_apply,hi,ite_true,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,upSlot]
    rw [show sample x d n hn raw c p.val v (s.erase i) = (c (s.erase i)).val ⟨p.val,hp⟩ v from
      sample_in x d n hn raw c (s.erase i) ⟨p.val,hp⟩ v]
    change ((slotSign (s.erase i) i : ℝ) : ℂ) *
      (ordinaryPull x d n hn h k (c (s.erase i))).val p v = _
    exact congrArg (fun b : ℂ => ((slotSign (s.erase i) i : ℝ) : ℂ) * b)
      (congrArg (fun A : E4 [⋀^Fin k]→L[ℝ] ℂ => A v) (ordinaryPull_inside x d n hn h k (c (s.erase i)) p))
  · simp [absUpward,upSlot,hi]

set_option maxHeartbeats 450000 in
private theorem one_inside {k : ℕ} (i : ↥((P).partition.labels)) (s : Finset ↥((P).partition.labels))
    (a : localForms x d n hn (W x d n hn raw (insert i s)) k)
    (p : W x d n hn raw (insert i s)) :
    letI := capFilledChartedSpace x d n hn
    (ordinaryOneCell x d n hn raw i s k a).val
        ⟨p.val,actual_W_anti x d n hn raw (Finset.subset_insert i s) p.property⟩ =
      weight x d n hn raw i p.val • a.val p :=
  ordinaryOneCell_inside x d n hn raw i s k a p

set_option maxHeartbeats 520000 in
private theorem down_sample {k : ℕ} (i : ↥((P).partition.labels)) (c : AbsFamily x d n hn raw k)
    (p : F) (v : Fin k → E4) (s : Finset ↥((P).partition.labels)) :
    sample x d n hn raw (absDownward x d n hn raw k i c) p v s =
      weight x d n hn raw i p • downSlot i (sample x d n hn raw c p v) s := by
  letI := capFilledChartedSpace x d n hn
  by_cases hi : i ∈ s
  · simp [sample,absDownward,downSlot,hi]
  · by_cases hp : p ∈ W x d n hn raw s
    · let z : W x d n hn raw s := ⟨p,hp⟩
      by_cases hu : p ∈ W x d n hn raw (insert i s)
      · let z' : W x d n hn raw (insert i s) := ⟨p,hu⟩
        have ht := congrArg (fun A : E4 [⋀^Fin k]→L[ℝ] ℂ => A v)
          (one_inside x d n hn raw i s (c (insert i s)) z')
        simp only [sample,absDownward,downSlot,hi,ite_false,dite_eq_left hp,dite_eq_left hu,
          LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
        change slotSign s i • (ordinaryOneCell x d n hn raw i s k (c (insert i s))).val z v =
          weight x d n hn raw i p • (slotSign s i • (c (insert i s)).val z' v)
        exact (congrArg (fun b : ℂ => slotSign s i • b) ht).trans (smul_comm _ _ _)
      · have hs : z ∉ tsupport (fun y : W x d n hn raw s => weight x d n hn raw i y.val) :=
          fun hz => hu (supportWeight_insert x d n hn raw s i z hz)
        have ht := ordinaryOneCell_outside x d n hn raw i s k (c (insert i s)) z hs
        simp only [sample, absDownward, downSlot, hi, ite_false, dite_eq_left hp,
          dite_eq_right hu, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        change ((slotSign s i : ℝ) : ℂ) * (ordinaryOneCell x d n hn raw i s k (c (insert i s))).val z v = _
        have htv : (ordinaryOneCell x d n hn raw i s k (c (insert i s))).val z v = 0 :=
          (congrArg (fun A : E4 [⋀^Fin k]→L[ℝ] ℂ => A v) ht).trans (by rfl)
        rw [htv, mul_zero]
        simp
    · have hno : p ∉ W x d n hn raw (insert i s) :=
        fun h => hp (actual_W_anti x d n hn raw (Finset.subset_insert i s) h)
      simp [sample,downSlot,hp,hi,hno]

private theorem slot_at {k : ℕ} (i l : ↥((P).partition.labels)) (c : AbsFamily x d n hn raw k)
    (s : Finset ↥((P).partition.labels)) (p : W x d n hn raw s) (v : Fin k → E4) :
    letI := capFilledChartedSpace x d n hn
    (absUpward x d n hn raw k i (absDownward x d n hn raw k l c) s).val p v +
      (absDownward x d n hn raw k l (absUpward x d n hn raw k i c) s).val p v =
      if i=l then weight x d n hn raw l p.val • (c s).val p v else 0 := by
  letI := capFilledChartedSpace x d n hn
  let g := sample x d n hn raw c p.val v
  let w := weight x d n hn raw l p.val
  have ha : (absUpward x d n hn raw k i (absDownward x d n hn raw k l c) s).val p v =
      w • upSlot i (downSlot l g) s := by
    rw [up_at]
    by_cases hi : i ∈ s
    · rw [upSlot,ite_eq_left hi,upSlot,ite_eq_left hi,down_sample]
      exact smul_comm _ _ _
    · simp [upSlot,hi]
  have hb : (absDownward x d n hn raw k l (absUpward x d n hn raw k i c) s).val p v =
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
    AbsFamily x d n hn raw k →ₗ[ℂ] ℂ := by
  letI := capFilledChartedSpace x d n hn
  exact { toFun := fun c => (c s).val p v
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }

private theorem weight_unity (p : F) : (∑ i : ↥((P).partition.labels),weight x d n hn raw i p) = 1 := by
  change (∑ i : ↥((P).partition.labels),(P).partition.weight i.val (j₀ p)) = 1
  have hu : (Finset.univ : Finset ↥((P).partition.labels)) = (P).partition.labels.attach := by ext i; simp
  rw [hu]
  exact (Finset.sum_attach (P).partition.labels (fun a => (P).partition.weight a (j₀ p))).trans
    ((P).partition.unity (j₀ p) ⟨p,rfl⟩)

/-- All original ordinary horizontal degrees, including the empty label set. -/
theorem actual_ordinary_anticommutator (k : ℕ) :
    (absDelta x d n hn raw k).comp (absH x d n hn raw k) +
      (absH x d n hn raw k).comp (absDelta x d n hn raw k) = LinearMap.id := by
  letI := capFilledChartedSpace x d n hn
  apply LinearMap.ext
  intro c
  funext s
  apply Subtype.ext
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let ev := evalFamily x d n hn raw k s p v
  change ev (absDelta x d n hn raw k (absH x d n hn raw k c) +
    absH x d n hn raw k (absDelta x d n hn raw k c)) = ev c
  simp only [absDelta,absH,LinearMap.sum_apply,map_sum,map_add]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  have h (i l : ↥((P).partition.labels)) :
      ev (absUpward x d n hn raw k i (absDownward x d n hn raw k l c)) +
      ev (absDownward x d n hn raw k l (absUpward x d n hn raw k i c)) =
        if i=l then weight x d n hn raw l p.val • ev c else 0 :=
    slot_at x d n hn raw i l c s p v
  simp_rw [h]
  have hs : (∑ i : ↥((P).partition.labels),weight x d n hn raw i p.val) = 1 := weight_unity x d n hn raw p.val
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.real_smul]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul]

/-- Include the checked relative face kernel into the same ordinary row. -/
def kernelInclude (q : ℕ) :
    Family x d n hn raw q →ₗ[ℂ] AbsFamily x d n hn raw q :=
  LinearMap.pi (fun s =>
    (localRelative x d n hn (W x d n hn raw s) q).subtype.comp (LinearMap.proj s))

set_option maxHeartbeats 550000 in
private theorem kernel_up (q : ℕ) (a : Family x d n hn raw q)
    (i : ↥((P).partition.labels)) :
    kernelInclude x d n hn raw q (upward x d n hn raw q i a) =
      absUpward x d n hn raw q i (kernelInclude x d n hn raw q a) := by
  funext s
  by_cases hi : i ∈ s
  · simp only [kernelInclude,upward,absUpward,hi,ite_true,LinearMap.pi_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    change (slotSign (s.erase i) i : ℂ) •
      (relPull x d n hn (actual_W_anti x d n hn raw (Finset.erase_subset i s)) q
        (a (s.erase i))).val = _
    exact congrArg (fun v : localForms x d n hn (W x d n hn raw s) q =>
      (slotSign (s.erase i) i : ℂ) • v)
      (ordinaryPull_agrees x d n hn (actual_W_anti x d n hn raw (Finset.erase_subset i s))
        q (a (s.erase i))).symm
  · simp [kernelInclude,upward,absUpward,hi]

set_option maxHeartbeats 550000 in
private theorem kernel_down (q : ℕ) (a : Family x d n hn raw q)
    (i : ↥((P).partition.labels)) :
    kernelInclude x d n hn raw q (downward x d n hn raw q i a) =
      absDownward x d n hn raw q i (kernelInclude x d n hn raw q a) := by
  funext s
  by_cases hi : i ∈ s
  · simp [kernelInclude,downward,absDownward,hi]
  · simp only [kernelInclude,downward,absDownward,hi,ite_false,LinearMap.pi_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    change (slotSign s i : ℂ) • (actualOneCell x d n hn raw i s q (a (insert i s))).val = _
    exact congrArg (fun v : localForms x d n hn (W x d n hn raw s) q =>
      (slotSign s i : ℂ) • v)
      (ordinaryOneCell_agrees x d n hn raw i s q (a (insert i s))).symm

theorem kernel_delta (q : ℕ) :
    (kernelInclude x d n hn raw q).comp (delta x d n hn raw q) =
      (absDelta x d n hn raw q).comp (kernelInclude x d n hn raw q) := by
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply,delta,absDelta,LinearMap.sum_apply,map_sum,kernel_up]

theorem kernel_H (q : ℕ) :
    (kernelInclude x d n hn raw q).comp (H x d n hn raw q) =
      (absH x d n hn raw q).comp (kernelInclude x d n hn raw q) := by
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply,H,absH,LinearMap.sum_apply,map_sum,kernel_down]
end

#print axioms actual_ordinary_anticommutator
#print axioms kernel_delta
#print axioms kernel_H
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualOrdinaryHorizontal
