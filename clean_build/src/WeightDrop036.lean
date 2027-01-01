import LowerGraph036
import ForceReading036
import WeightRead
import ZeroEnergy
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
  (w w' : BaseWeight D.atlas)

abbrev replaceWeight : OriginalNativeAnalyticChannel.{u,v} := { D with weight := w }

local notation "Dw" => replaceWeight D w
local notation "Dw'" => replaceWeight D w'
def liftSource : D.SourceCore ≃ₗ[ℝ] D.SourceCore :=
  coreEquiv (D.ordered 1).toNativeLinearTransport w
def liftTarget : D.TargetCore ≃ₗ[ℝ] D.TargetCore :=
  targetEquiv (D.ordered 0) D.alternating2 D.hodge w
def changeSource : D.SourceCore ≃ₗ[ℝ] D.SourceCore :=
  (liftSource D w).trans (liftSource D w').symm
def changeTarget : D.TargetCore ≃ₗ[ℝ] D.TargetCore :=
  (liftTarget D w).trans (liftTarget D w').symm

local notation "U₁" => changeSource D w w'
local notation "U₂" => changeTarget D w w'

theorem change_core (s : D.SourceCore) :
    nativeCore Dw' B (U₁ s) = U₂ (nativeCore Dw B s) := by
  apply (liftTarget D w').injective
  have h : liftSource D w' (U₁ s) = liftSource D w s :=
    (liftSource D w').apply_symm_apply _
  have h' (t : D.TargetCore) : liftTarget D w' (U₂ t) = liftTarget D w t :=
    (liftTarget D w').apply_symm_apply _
  refine (weight_read Dw' B (U₁ s)).symm.trans ?_
  exact (congrArg (plain D B) h).trans ((weight_read Dw B s).trans (h' _).symm)

private theorem sq_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : 0 ≤ r) (a : E) : ‖r • a‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]

local notation "f₀" => fun p : D.Base => (w'.val p)⁻¹ * w.val p

theorem source_ratio (s : D.SourceCore) (p : D.Base) :
    sourceEnergy Dw' 0 (U₁ s) p = ((f₀) p)^2 * sourceEnergy Dw 0 s p := by
  obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
  let p := D.atlas.projection i z
  let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
  refine (Cutoff.source_zero_energy Dw' (U₁ s) i z hz).trans ?_
  erw [Cutoff.source_zero_energy Dw s i z hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ‖(w'.val p)⁻¹ • w.val p • s.val i z ![F j]‖^2 = _
  rw [smul_smul]
  exact sq_scale _ (mul_pos (inv_pos.mpr (w'.pos p)) (w.pos p)).le _

theorem target_ratio (s : D.TargetCore) (p : D.Base) :
    targetEnergy Dw' 0 (U₂ s) p = ((f₀) p)^2 * targetEnergy Dw 0 s p := by
  obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
  let p := D.atlas.projection i z
  let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
  let r := (w'.val p)⁻¹ * w.val p
  have hr : 0 ≤ r := (mul_pos (inv_pos.mpr (w'.pos p)) (w.pos p)).le
  refine (Cutoff.target_zero_energy Dw' (U₂ s) i z hz).trans ?_
  erw [Cutoff.target_zero_energy Dw s i z hz,mul_add]
  apply congrArg₂ (· + ·)
  · change ‖(w'.val p)⁻¹ • w.val p • s.1.val i z Fin.elim0‖^2 = _
    rw [smul_smul]
    exact sq_scale _ hr _
  rw [mul_left_comm (((f₀) p) ^ 2)]
  apply congrArg (fun a : ℝ => (1/2:ℝ) * a)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ‖(w'.val p)⁻¹ • w.val p • s.2.val.val i z ![F (j 0), F (j 1)]‖^2 = _
  rw [smul_smul]
  exact sq_scale _ hr _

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


theorem rate_embedding (K : ℝ) (hK : 0 ≤ K)
    (hr : ∀ p, (w'.val p)⁻¹ * w.val p ≤ K) :
    let P := piece Dw B
    let Q := piece Dw' B
    ∃ F : P.X →L[ℝ] Q.X, ∃ G : P.Y →L[ℝ] Q.Y,
      (∀ s, F (P.src s) = Q.src (U₁ s)) ∧ (∀ t, G (P.tgt t) = Q.tgt (U₂ t)) ∧
      ∀ x, Q.D (F x) = G (P.D x) := by
  have hsq (p : D.Base) : ((w'.val p)⁻¹ * w.val p)^2 ≤ K^2 :=
    (sq_le_sq₀ (mul_pos (inv_pos.mpr (w'.pos p)) (w.pos p)).le hK).mpr (hr p)
  refine lower_graph (piece Dw B) (piece Dw' B) (U₁).toLinearMap (U₂).toLinearMap K hK
    ?_ ?_ (change_core D B w w')
  · intro s
    refine compare_norm D.measure K _ _ hK (norm_nonneg _) (norm_nonneg _)
      (sourceEnergy Dw' 0 (U₁ s)) (sourceEnergy Dw 0 s)
      (sourceEnergy_integrable Dw' 0 _) (sourceEnergy_integrable Dw 0 _)
      (source_norm_sq_integral Dw' 0 _) (source_norm_sq_integral Dw 0 _) ?_
    intro p
    rw [source_ratio]
    apply mul_le_mul_of_nonneg_right (hsq p)
    obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
    erw [Cutoff.source_zero_energy Dw s i z hz]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro t
    refine compare_norm D.measure K _ _ hK (norm_nonneg _) (norm_nonneg _)
      (targetEnergy Dw' 0 (U₂ t)) (targetEnergy Dw 0 t)
      (targetEnergy_integrable Dw' 0 _) (targetEnergy_integrable Dw 0 _)
      (target_norm_sq_integral Dw' 0 _) (target_norm_sq_integral Dw 0 _) ?_
    intro p
    rw [target_ratio]
    apply mul_le_mul_of_nonneg_right (hsq p)
    obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
    erw [Cutoff.target_zero_energy Dw t i z hz]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

#print axioms replaceWeight
#print axioms liftSource
#print axioms liftTarget
#print axioms changeSource
#print axioms changeTarget
#print axioms change_core
#print axioms source_ratio
#print axioms target_ratio
#print axioms rate_embedding
end Knot036.Tail
end
