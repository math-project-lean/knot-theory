import P053RawPacketAverage
import GeometryCutoffDeckPacket
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
open Set Function Filter
open scoped ContDiff Topology BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace P053.RawCutoffDeckPacket
open P038NativePacket NativeCompactTestStages
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : P053RawPacket.AtlasLaws A)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F) (RL : P053RawPacket.TransportLaws A AL F R)
  (hSmooth : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
  {i : A.Chart} {K : Set A.Model} (c : P038.Cutoffs.NativeCutoff A i K)
  {t r : ℕ} (G : A.Model → NativeE t →L[ℝ] F i) (hG : ContDiffOn ℝ ∞ G (A.domain i))

local instance : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩

/-- The actual finite deck average of the physical inverse-frame packet. -/
def field (f : A.Model → NativeE t) : A.Model → F i :=
  average A F R i (fun x => c.value x • G x (f x))

theorem field_zero_outside (f : A.Model → NativeE t) (x : A.Model) (hx : x ∉ c.carrier) :
    field A F R c G f x = 0 := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  by_cases hxU : x ∈ A.domain i
  · unfold field average
    rw [if_pos hxU]
    have hcx := P038.Cutoffs.cutoff_zero_of_out c.support_subset hx
    unfold averageRaw
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro k hk
    change R.deck i (-k) (A.deck i k x) (c.value (A.deck i k x) • G (A.deck i k x) (f (A.deck i k x))) = 0
    rw [c.invariant k x hxU,hcx,zero_smul,map_zero]
  · exact if_neg hxU

include AL RL hSmooth hG in
theorem field_smooth (f : SchwartzMap A.Model (NativeE t)) : ContDiff ℝ ∞ (field A F R c G f) := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  apply contDiff_of_compact_inside (A.domain_open i) c.compact_carrier c.carrier_subset
    (field A F R c G f) _ (field_zero_outside A F R c G f)
  have hraw : ContDiffOn ℝ ∞ (averageRaw A F R i (fun x => c.value x • G x (f x))) (A.domain i) := by
    apply ContDiffOn.const_smul
    apply ContDiffOn.sum
    intro k hk
    exact ((P053RawPacket.deckTransport_smooth A AL F R RL hSmooth i (-k)).comp (A.deck_smooth i k) (A.deck_mem i k)).clm_apply
      ((c.smooth.contDiffOn.smul (hG.clm_apply f.smooth'.contDiffOn)).comp (A.deck_smooth i k) (A.deck_mem i k))
  apply hraw.congr
  intro x hx
  exact if_pos hx

include AL RL in
theorem field_deck (f : A.Model → NativeE t) (k : ZMod (A.order i)) (x : A.Model) (hx : x ∈ A.domain i) :
    field A F R c G f (A.deck i k x) = R.deck i k x (field A F R c G f x) :=
  P053RawPacket.average_deck A AL F R RL i _ k x hx

def packet : SchwartzMap A.Model (NativeE t) →ₗ[ℝ] compactPackets A F R i c.carrier where
  toFun f := ⟨field A F R c G f,field_smooth A AL F R RL hSmooth c G hG f,
    field_zero_outside A F R c G f,field_deck A AL F R RL c G f⟩
  map_add' f g := by
    apply Subtype.ext
    have hi : (fun x => c.value x • G x ((f+g) x)) =
        (fun x => c.value x • G x (f x)) + (fun x => c.value x • G x (g x)) := by
      funext x
      simp only [SchwartzMap.add_apply,map_add,smul_add,Pi.add_apply]
    change averageLinear A F R i (fun x => c.value x • G x ((f+g) x)) = _
    rw [hi,map_add]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    have hi : (fun x => c.value x • G x ((a • f) x)) = a • (fun x => c.value x • G x (f x)) := by
      funext x
      simp only [SchwartzMap.smul_apply,map_smul,Pi.smul_apply]
      exact smul_comm _ _ _
    change averageLinear A F R i (fun x => c.value x • G x ((a • f) x)) = _
    rw [hi,map_smul]
    rfl

variable (L : F i ≃L[ℝ] NativeE r)

def matrix (k : ZMod (A.order i)) (x : A.Model) : NativeE t →L[ℝ] NativeE r :=
  c.value x • (L.toContinuousLinearMap.comp ((R.deck i (-k) (A.deck i k x)).comp (G (A.deck i k x))))

include AL RL hSmooth hG in
theorem matrix_smooth (k : ZMod (A.order i)) :
    ContDiffOn ℝ ∞ (matrix A F R c G L k) (A.domain i) :=
  c.smooth.contDiffOn.smul (contDiffOn_const.clm_comp
    (((P053RawPacket.deckTransport_smooth A AL F R RL hSmooth i (-k)).comp (A.deck_smooth i k) (A.deck_mem i k)).clm_comp
      (hG.comp (A.deck_smooth i k) (A.deck_mem i k))))

theorem matrix_zero_outside (k : ZMod (A.order i)) (x : A.Model) (hx : x ∉ c.carrier) :
    matrix A F R c G L k x = 0 := by
  unfold matrix
  rw [P038.Cutoffs.cutoff_zero_of_out c.support_subset hx]
  apply ContinuousLinearMap.ext
  intro v
  change (0 : ℝ) • L ((R.deck i (-k) (A.deck i k x)) (G (A.deck i k x) v)) = 0
  exact zero_smul ℝ _

/-- Factoring the actual invariant cutoff keeps the original carrier itself;
no carrier-invariance premise is added. -/
theorem field_coordinates (f : A.Model → NativeE t) (x : A.Model) :
    L (field A F R c G f x) = (A.order i : ℝ)⁻¹ •
      ∑ k : ZMod (A.order i), matrix A F R c G L k x (f (A.deck i k x)) := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  by_cases hx : x ∈ A.domain i
  · unfold field average
    rw [if_pos hx]
    unfold averageRaw
    rw [map_smul,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [c.invariant k x hx,map_smul,matrix,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
    rfl
  · have hc : x ∉ c.carrier := fun h => hx (c.carrier_subset h)
    rw [field_zero_outside A F R c G f x hc,map_zero]
    symm
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro k hk
    rw [matrix_zero_outside A F R c G L k x hc]
    rfl
theorem field_original (f : A.Model → NativeE t) :
    field A F R c G f = P038CutoffDeckPacket.field A F R c G f := rfl

#print axioms field_smooth
#print axioms packet
#print axioms field_original
end P053.RawCutoffDeckPacket
