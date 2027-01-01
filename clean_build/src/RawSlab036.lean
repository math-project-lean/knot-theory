import EndControl036
import K036OutgoingMixed
import TailPlain036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 12900
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open MeasureTheory Set Filter Topology
namespace Knot036.Tail
open KnotHolonomy.ContractRevision20261117.SourceForward0306 Knot036.NativeGraph
open P036OriginalTargetDensity P043ChannelMeasureTransport P043NativeChannelCores
open NativePositiveWeights P053N12OriginalChannelDifferential

universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v})
  (B : NativeAdjointLaws D.atlas D.atlasLaws D.colour D.adjoint)

open scoped ContDiff
attribute [local instance] P043OriginalCompletionInstances.nativeSourceComplete
def smoothScalar (b : D.Base → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun z => b (D.atlas.projection i z)) (D.atlas.domain i)

variable (b : D.Base → ℝ) (hb : smoothScalar D b) (hpos : ∀ p, 0 ≤ b p)
def oneAdd : BaseWeight D.atlas where
  val p := b p + 1
  pos p := add_pos_of_nonneg_of_pos (hpos p) one_pos
  smooth i := (hb i).add contDiffOn_const

def times : D.SourceCore →ₗ[ℝ] D.SourceCore :=
  (liftSource D (oneAdd D b hb hpos)).toLinearMap - LinearMap.id

theorem times_val (s : D.SourceCore) (i : D.atlas.Chart) (z : D.atlas.Model) :
    (times D b hb hpos s).val i z = b (D.atlas.projection i z) • s.val i z := by
  change (b (D.atlas.projection i z) + 1) • s.val i z - s.val i z = _
  rw [add_smul,one_smul,add_sub_cancel_right]

def clip : D.SourceCore →ₗ[ℝ] D.SourceSpace 0 :=
  (sourceInsertionLinear D 0).comp (times D b hb hpos)

theorem times_energy (s : D.SourceCore) (p : D.Base) :
    sourceEnergy D 0 (times D b hb hpos s) p = (b p)^2 * sourceEnergy D 0 s p := by
  obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
  rw [Cutoff.source_zero_energy D _ i z hz, Cutoff.source_zero_energy D _ i z hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [times_val]
  let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
  change ‖b (D.atlas.projection i z) • s.val i z ![F j]‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos _), mul_pow]

private theorem compare_norm {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (e f : M → ℝ)
    (he : Integrable e μ) (hf : Integrable f μ)
    (hex : x ^ 2 = ∫ p, e p ∂μ) (hfy : y ^ 2 = ∫ p, f p ∂μ)
    (h : ∀ p, e p ≤ c ^ 2 * f p) : x ≤ c * y := by
  apply (sq_le_sq₀ hx (mul_nonneg hc hy)).mp
  calc
    x ^ 2 = ∫ p, e p ∂μ := hex
    _ ≤ ∫ p, c ^ 2 * f p ∂μ := integral_mono he (hf.const_mul (c ^ 2)) h
    _ = c ^ 2 * (∫ p, f p ∂μ) := integral_const_mul _ _
    _ = (c * y) ^ 2 := by rw [← hfy, mul_pow]



theorem clip_bound (w : BaseWeight D.atlas) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ p, b p * w.val p ≤ K) (s : D.SourceCore) :
    ‖clip D b hb hpos (liftSource D w s)‖ ≤ K * ‖D.sourceInsertion 0 s‖ := by
  refine compare_norm D.measure K _ _ hK (norm_nonneg _) (norm_nonneg _)
    (sourceEnergy D 0 (times D b hb hpos (liftSource D w s))) (sourceEnergy D 0 s)
    (sourceEnergy_integrable D 0 _) (sourceEnergy_integrable D 0 _)
    (source_norm_sq_integral D 0 _) (source_norm_sq_integral D 0 _) ?_
  intro p
  rw [times_energy]
  have hh : sourceEnergy D 0 (liftSource D w s) p = (w.val p)^2 * sourceEnergy D 0 s p := by
    obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
    rw [Cutoff.source_zero_energy D _ i z hz,Cutoff.source_zero_energy D _ i z hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
    change ‖w.val (D.atlas.projection i z) • s.val i z ![F j]‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (w.pos _), mul_pow]
  rw [hh,← mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (hpos p) (w.pos p).le) (h p) 2) ?_
  obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
  rw [Cutoff.source_zero_energy D _ i z hz]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem clip_sq (s : D.SourceCore) :
    ‖clip D b hb hpos s‖^2 = ∫ p, (b p)^2 * sourceEnergy D 0 s p ∂D.measure := by
  refine (source_norm_sq_integral D 0 (times D b hb hpos s)).trans ?_
  exact congrArg (fun f => ∫ p, f p ∂D.measure) (funext (times_energy D b hb hpos s))

#print axioms smoothScalar
#print axioms oneAdd
#print axioms times
#print axioms times_val
#print axioms clip
#print axioms times_energy
#print axioms clip_bound
#print axioms clip_sq
end Knot036.Tail
end
