import P053RawCutoffDeckPacket
import FourierNativeDeckPullback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 550000
open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators
namespace P053.RawCutoffDeckPacket
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P038NativePacket NativeCompactTestStages NativeEuclideanL2 NativeCompactMultipliers
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  (A : NativeAtlasData M) (AL : P053RawPacket.AtlasLaws A)
  (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  (R : NativeLinearTransport A F) (RL : P053RawPacket.TransportLaws A AL F R)
  (hSmooth : ∀ a : A.Arrow, ContDiffOn ℝ ∞ (R.overlap a) (A.arrowDomain a))
  {i : A.Chart} {K : Set A.Model} (c : P038.Cutoffs.NativeCutoff A i K)
  {t r : ℕ} (G : A.Model → NativeE t →L[ℝ] F i) (hG : ContDiffOn ℝ ∞ G (A.domain i))
  (L : F i ≃L[ℝ] NativeE r)

local instance : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩

def schwartz : SchwartzMap A.Model (NativeE t) →ₗ[ℝ] SchwartzMap A.Model (NativeE r) where
  toFun f := (HasCompactSupport.intro c.compact_carrier
    (fun x hx => by
      change L (field A F R c G f x) = 0
      rw [field_zero_outside A F R c G f x hx,map_zero])).toSchwartzMap
      (L.contDiff.comp (field_smooth A AL F R RL hSmooth c G hG f))
  map_add' f g := by
    apply SchwartzMap.ext
    intro x
    have he := congrArg (fun p : compactPackets A F R i c.carrier => p.val x)
      ((packet A AL F R RL hSmooth c G hG).map_add f g)
    change field A F R c G (f+g) x = field A F R c G f x+field A F R c G g x at he
    change L (field A F R c G (f+g) x) = _
    rw [he,map_add]
    rfl
  map_smul' a f := by
    apply SchwartzMap.ext
    intro x
    have he := congrArg (fun p : compactPackets A F R i c.carrier => p.val x)
      ((packet A AL F R RL hSmooth c G hG).map_smul a f)
    change field A F R c G (a•f) x = a•field A F R c G f x at he
    change L (field A F R c G (a•f) x) = _
    rw [he,map_smul]
    rfl

def graph (m : ℕ) : SchwartzGraphCore A.dimension t m →ₗ[ℝ] SchwartzGraphCompletion A.dimension r m :=
  UniformSpace.Completion.toComplL.toLinearMap.comp
    (show SchwartzGraphCore A.dimension t m →ₗ[ℝ] SchwartzGraphCore A.dimension r m from
      schwartz A AL F R RL hSmooth c G hG L)

local notation "B" => matrix A F R c G L
local notation "hB" => matrix_smooth A AL F R RL hSmooth c G hG L
local notation "hBzero" => matrix_zero_outside A F R c G L

/-- Exact finite deck sum, prior to completion. -/
theorem schwartz_eq_sum (f : SchwartzMap A.Model (NativeE t)) :
    schwartz A AL F R RL hSmooth c G hG L f = (A.order i:ℝ)⁻¹ •
      ∑ k : ZMod (A.order i), P038.DiffeoPullback.schwartz (A.domain_open i)
        c.compact_carrier c.carrier_subset (B k) (A.deck i k) (hB k) (A.deck_smooth i k) (hBzero k) f := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  apply SchwartzMap.ext
  intro x
  change L (field A F R c G f x) = _
  have hh (k : ZMod (A.order i)) :
      (P038.DiffeoPullback.schwartz (A.domain_open i) c.compact_carrier c.carrier_subset
        (B k) (A.deck i k) (hB k) (A.deck_smooth i k) (hBzero k) f) x =
        B k x (f (A.deck i k x)) := rfl
  simpa only [SchwartzMap.smul_apply,SchwartzMap.sum_apply,hh] using field_coordinates A F R c G L f x

/-- The same exact finite sum in the original graph completion. -/
theorem graph_eq_sum (m : ℕ) (f : SchwartzGraphCore A.dimension t m) :
    graph A AL F R RL hSmooth c G hG L m f = (A.order i:ℝ)⁻¹ •
      ∑ k : ZMod (A.order i), P038.DiffeoPullback.core (A.domain_open i)
        c.compact_carrier c.carrier_subset (B k) (A.deck i k) (hB k) (A.deck_smooth i k) (hBzero k) m f := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  have he := schwartz_eq_sum A AL F R RL hSmooth c G hG L (schwartzReadout A.dimension t m f)
  have he' : (show SchwartzGraphCore A.dimension r m from
      schwartz A AL F R RL hSmooth c G hG L (schwartzReadout A.dimension t m f)) =
      (A.order i:ℝ)⁻¹ • ∑ k : ZMod (A.order i),
        (show SchwartzGraphCore A.dimension r m from P038.DiffeoPullback.schwartz (A.domain_open i)
          c.compact_carrier c.carrier_subset (B k) (A.deck i k) (hB k) (A.deck_smooth i k)
          (hBzero k) (schwartzReadout A.dimension t m f)) := he
  let ins : SchwartzGraphCore A.dimension r m →L[ℝ] SchwartzGraphCompletion A.dimension r m :=
    UniformSpace.Completion.toComplL
  calc
    graph A AL F R RL hSmooth c G hG L m f = ins
        (show SchwartzGraphCore A.dimension r m from
          schwartz A AL F R RL hSmooth c G hG L (schwartzReadout A.dimension t m f)) := rfl
    _ = ins ((A.order i:ℝ)⁻¹ • ∑ k : ZMod (A.order i),
        (show SchwartzGraphCore A.dimension r m from P038.DiffeoPullback.schwartz (A.domain_open i)
          c.compact_carrier c.carrier_subset (B k) (A.deck i k) (hB k) (A.deck_smooth i k)
          (hBzero k) (schwartzReadout A.dimension t m f))) := congrArg ins he'
    _ = _ := by
      rw [map_smul]
      congr 1
      exact map_sum ins (fun k : ZMod (A.order i) =>
        (show SchwartzGraphCore A.dimension r m from P038.DiffeoPullback.schwartz (A.domain_open i)
          c.compact_carrier c.carrier_subset (B k) (A.deck i k) (hB k) (A.deck_smooth i k)
          (hBzero k) (schwartzReadout A.dimension t m f))) Finset.univ

theorem graph_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzGraphCore A.dimension t m,
    ‖graph A AL F R RL hSmooth c G hG L m f‖ ≤ C * ‖(f : SchwartzGraphCompletion A.dimension t m)‖ := by
  classical
  letI : NeZero (A.order i) := ⟨(A.order_pos i).ne'⟩
  have hk (k : ZMod (A.order i)) := P038.NativeDeckPullback.core_bound A i k c.carrier c.compact_carrier
    c.carrier_subset (B k) (hB k) (hBzero k) m
  choose C hC hBound using hk
  refine ⟨|(A.order i:ℝ)⁻¹| * ∑ k, C k,mul_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun k _ => hC k)),?_⟩
  intro f
  rw [graph_eq_sum,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |(A.order i:ℝ)⁻¹| * ∑ k : ZMod (A.order i),
        ‖P038.DiffeoPullback.core (A.domain_open i) c.compact_carrier c.carrier_subset
          (B k) (A.deck i k) (hB k) (A.deck_smooth i k) (hBzero k) m f‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (abs_nonneg _)
    _ ≤ |(A.order i:ℝ)⁻¹| * ∑ k, C k * ‖(f : SchwartzGraphCompletion A.dimension t m)‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hBound k f)) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,mul_assoc]

def completeGraph (m : ℕ) : SchwartzGraphCompletion A.dimension t m →L[ℝ] SchwartzGraphCompletion A.dimension r m :=
  P038.OriginalReconstructionExtension.complete (graph A AL F R RL hSmooth c G hG L m)

theorem completeGraph_core (m : ℕ) (f : SchwartzGraphCore A.dimension t m) :
    completeGraph A AL F R RL hSmooth c G hG L m (f : SchwartzGraphCompletion A.dimension t m) =
      graph A AL F R RL hSmooth c G hG L m f := by
  obtain ⟨C,hC,hbound⟩ := graph_bound A AL F R RL hSmooth c G hG L m
  exact P038.OriginalReconstructionExtension.complete_core _ C hbound f

#print axioms graph_bound
#print axioms completeGraph_core
end P053.RawCutoffDeckPacket
