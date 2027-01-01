import I06956ActualMetricProjection
import P030W04PhysicalDensity
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualMetric
import Lean.Util.CollectAxioms

/-! Exact positive half-density and inverse half-density on the original
native metric.  These theorems do not assume any regularity of I06 frames.
The 4D density retains its original chart-order normalization. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Function
open scoped ContDiff Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
universe u

/-- A fixed finite jet budget has one finite bound on the specified compact.
No common constant over all derivative orders is asserted. -/
theorem smooth_compact_finiteJetBound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z ∈ K, ‖iteratedFDeriv ℝ j f z‖ ≤ C := by
  classical
  have hj (j : Fin (m+1)) : ∃ C : ℝ, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ j.val f U z‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hKU)
  choose B hB using hj
  refine ⟨∑ j : Fin (m+1), max (B j) 0,
    Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  intro j hj z hz
  let k : Fin (m+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hk := hB k z hz
  rw [iteratedFDerivWithin_of_isOpen j hU (hKU hz)] at hk
  exact hk.trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun a _ => le_max_right (B a) 0) (Finset.mem_univ k)))

theorem positive_compact_lower_bound
    {E : Type*} [TopologicalSpace E] {U K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → ℝ} (hf : ContinuousOn f U) (hpos : ∀ z ∈ U, 0 < f z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ f z :=
  hK.exists_forall_le' (hf.mono hKU) (fun z hz => hpos z (hKU hz))

section NativeHalfDensity
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} (g : NativeMetricData A)

def halfDensity (i : A.Chart) (z : A.Model) : ℝ :=
  Real.sqrt (I06956.metricDensity g i z)

def inverseHalfDensity (i : A.Chart) (z : A.Model) : ℝ :=
  (halfDensity g i z)⁻¹

theorem halfDensity_pos (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) : 0 < halfDensity g i z :=
  Real.sqrt_pos.mpr (I06956.metricDensity_positive g i z hz)

theorem halfDensity_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (halfDensity g i) (A.domain i) :=
  (I06956.metricDensity_smooth g i).sqrt
    (fun z hz => (I06956.metricDensity_positive g i z hz).ne')

theorem inverseHalfDensity_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (inverseHalfDensity g i) (A.domain i) :=
  (halfDensity_smooth g i).inv
    (fun z hz => (halfDensity_pos g i z hz).ne')

theorem halfDensity_sq (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) :
    halfDensity g i z ^ 2 = I06956.metricDensity g i z :=
  Real.sq_sqrt (I06956.metricDensity_positive g i z hz).le

theorem halfDensity_mul_inverse (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) :
    halfDensity g i z * inverseHalfDensity g i z = 1 :=
  mul_inv_cancel₀ (halfDensity_pos g i z hz).ne'

theorem inverse_mul_halfDensity (i : A.Chart) (z : A.Model)
    (hz : z ∈ A.domain i) :
    inverseHalfDensity g i z * halfDensity g i z = 1 :=
  inv_mul_cancel₀ (halfDensity_pos g i z hz).ne'

theorem halfDensity_finiteSmooth (i : A.Chart) (m : ℕ) :
    ContDiffOn ℝ m (halfDensity g i) (A.domain i) :=
  (halfDensity_smooth g i).of_le (by simp)

theorem inverseHalfDensity_finiteSmooth (i : A.Chart) (m : ℕ) :
    ContDiffOn ℝ m (inverseHalfDensity g i) (A.domain i) :=
  (inverseHalfDensity_smooth g i).of_le (by simp)

theorem metricDensity_compact_lower_bound (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ I06956.metricDensity g i z :=
  positive_compact_lower_bound hK hKU (I06956.metricDensity_smooth g i).continuousOn
    (I06956.metricDensity_positive g i)

theorem halfDensity_finiteJetBound (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (halfDensity g i) z‖ ≤ C :=
  smooth_compact_finiteJetBound (A.domain_open i) hK hKU (halfDensity_smooth g i) m

theorem inverseHalfDensity_finiteJetBound (i : A.Chart)
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (inverseHalfDensity g i) z‖ ≤ C :=
  smooth_compact_finiteJetBound (A.domain_open i) hK hKU
    (inverseHalfDensity_smooth g i) m

end NativeHalfDensity

section Original4D
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
local notation "A" => Q.D7.native
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn Q
local notation "e" => P026Hodge.selectedBasis x d n S hn Q.D7

theorem originalDensity_pos (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) : 0 < ρ i z := by
  unfold Analytic.W04.originalDensity
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr ((A).order_pos i)))
    (Real.sqrt_pos.mpr (SourcePositiveMetricGram.metricGram_det_pos e
      (Q.D8.metric.tensor i z) (Q.D8.metric.symmetric i z hz)
      (Q.D8.metric.positive i z hz)))

theorem originalDensity_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (ρ i) ((A).domain i) :=
  contDiffOn_const.mul
    (P030ExactHodge.originalMetricDensity_smooth x d n S anchor hn Q i)

def originalHalfDensity (i : (A).Chart) (z : E4) : ℝ := Real.sqrt (ρ i z)

def originalInverseHalfDensity (i : (A).Chart) (z : E4) : ℝ :=
  (originalHalfDensity x d n S anchor hn Q i z)⁻¹

theorem originalHalfDensity_pos (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) :
    0 < originalHalfDensity x d n S anchor hn Q i z :=
  Real.sqrt_pos.mpr (originalDensity_pos x d n S anchor hn Q i z hz)

theorem originalHalfDensity_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalHalfDensity x d n S anchor hn Q i) ((A).domain i) :=
  (originalDensity_smooth x d n S anchor hn Q i).sqrt
    (fun z hz => (originalDensity_pos x d n S anchor hn Q i z hz).ne')

theorem originalInverseHalfDensity_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalInverseHalfDensity x d n S anchor hn Q i)
      ((A).domain i) :=
  (originalHalfDensity_smooth x d n S anchor hn Q i).inv
    (fun z hz => (originalHalfDensity_pos x d n S anchor hn Q i z hz).ne')

theorem originalHalfDensity_sq (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) :
    originalHalfDensity x d n S anchor hn Q i z ^ 2 = ρ i z :=
  Real.sq_sqrt (originalDensity_pos x d n S anchor hn Q i z hz).le

theorem originalHalfDensity_mul_inverse (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) :
    originalHalfDensity x d n S anchor hn Q i z *
      originalInverseHalfDensity x d n S anchor hn Q i z = 1 :=
  mul_inv_cancel₀ (originalHalfDensity_pos x d n S anchor hn Q i z hz).ne'

theorem originalDensity_exact_order (i : (A).Chart) (z : E4) :
    ((A).order i : ℝ) * ρ i z =
      Real.sqrt (SourcePositiveMetricGram.metricGram e (Q.D8.metric.tensor i z)).det := by
  have horder : ((A).order i : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr ((A).order_pos i)).ne'
  simp only [Analytic.W04.originalDensity, ← mul_assoc, mul_inv_cancel₀ horder, one_mul]

theorem originalDensity_compact_lower_bound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c ≤ ρ i z :=
  positive_compact_lower_bound hK hKU
    (originalDensity_smooth x d n S anchor hn Q i).continuousOn
    (originalDensity_pos x d n S anchor hn Q i)

theorem originalHalfDensity_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (originalHalfDensity x d n S anchor hn Q i) z‖ ≤ C :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalHalfDensity_smooth x d n S anchor hn Q i) m

theorem originalInverseHalfDensity_finiteJetBound (i : (A).Chart)
    (K : Set E4) (hK : IsCompact K) (hKU : K ⊆ (A).domain i) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (originalInverseHalfDensity x d n S anchor hn Q i) z‖ ≤ C :=
  smooth_compact_finiteJetBound ((A).domain_open i) hK hKU
    (originalInverseHalfDensity_smooth x d n S anchor hn Q i) m

end Original4D
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038Geometry
