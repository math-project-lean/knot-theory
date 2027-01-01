import Reparam710LengthEquality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
def affineTime (A B t : ℝ) := A+(B-A)*t
def timeScaledCurve (α : ℝ→M) (A B : ℝ) := α ∘ affineTime A B
theorem affineTime_mem {A B : ℝ} (hab : A≤B) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    affineTime A B t∈Icc A B := by
  dsimp [affineTime]
  constructor <;> nlinarith [ht.1,ht.2]
theorem affineTime_hasDeriv (A B t : ℝ) : HasDerivAt (affineTime A B) (B-A) t := by
  unfold affineTime
  have h : HasDerivAt (fun x : ℝ=>A+(B-A)*x) (0+(0*t+(B-A)*1)) t := by
    apply HasDerivAt.add
    · exact hasDerivAt_const t A
    · apply HasDerivAt.mul
      · exact hasDerivAt_const t (B-A)
      · exact hasDerivAt_id t
  simpa only [zero_mul,zero_add,mul_one] using h

theorem timeScaledCurve_regular (α : ℝ→M) (A B : ℝ) (hab : A≤B)
    (reg : ∀ t∈Icc A B,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) :
    ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 (timeScaledCurve α A B) t := by
  intro t ht
  have sc : ContDiff ℝ 1 (affineTime A B) := contDiff_const.add (contDiff_const.mul contDiff_id)
  exact (reg _ (affineTime_mem hab ht)).comp t (sc.contMDiff t)

theorem timeScaledCurve_velocity (α : ℝ→M) (A B : ℝ) (hab : A≤B)
    (reg : ∀ t∈Icc A B,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    mfderiv 𝓘(ℝ,ℝ) I (timeScaledCurve α A B) t 1 =
      (B-A) • mfderiv 𝓘(ℝ,ℝ) I α (affineTime A B t) 1 := by
  have sc : ContDiff ℝ 1 (affineTime A B) := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hc := mfderiv_comp t ((reg _ (affineTime_mem hab ht)).mdifferentiableAt (by simp))
    ((sc.contMDiff t).mdifferentiableAt (by simp))
  have d : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (affineTime A B) t 1=B-A := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (affineTime A B) t 1=_
    rw [fderiv_apply_one_eq_deriv]
    exact (affineTime_hasDeriv A B t).deriv
  have h := congrArg (fun L=>L 1) hc
  change mfderiv 𝓘(ℝ,ℝ) I (timeScaledCurve α A B) t 1 =
    mfderiv 𝓘(ℝ,ℝ) I α (affineTime A B t)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (affineTime A B) t 1) at h
  rw [d] at h
  rw [h]
  dsimp only [timeScaledCurve,Function.comp_def]
  rw [←map_smul]
  congr 1
  simp only [smul_eq_mul,mul_one]

theorem timeScaledCurve_physicalSpeed
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (α : ℝ→M) (A B : ℝ) (hab : A≤B)
    (reg : ∀ t∈Icc A B,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    ambientSpeed I G (timeScaledCurve α A B) t = (B-A)*ambientSpeed I G α (affineTime A B t) := by
  change Real.sqrt (G (α (affineTime A B t))
    (mfderiv 𝓘(ℝ,ℝ) I (timeScaledCurve α A B) t 1)
    (mfderiv 𝓘(ℝ,ℝ) I (timeScaledCurve α A B) t 1)) = _
  rw [timeScaledCurve_velocity I α A B hab reg t ht]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sub_nonneg.mpr hab)]
  rfl
#print axioms affineTime_mem
#print axioms affineTime_hasDeriv
#print axioms timeScaledCurve_regular
#print axioms timeScaledCurve_velocity
#print axioms timeScaledCurve_physicalSpeed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
