import Pro002Resume.ChartReselection

noncomputable section
open Set Function Bundle
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Pro002Resume.SignChartTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sign_mul_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

def signHomeomorph (b : Bool) : E ≃ₜ E where
  toFun := fun x => sign b • x
  invFun := fun x => sign b • x
  left_inv := by
    intro x
    change sign b • (sign b • x) = x
    rw [← mul_smul, sign_mul_self, one_smul]
  right_inv := by
    intro x
    change sign b • (sign b • x) = x
    rw [← mul_smul, sign_mul_self, one_smul]
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

def signChart (b : Bool) : OpenPartialHomeomorph E E :=
  (signHomeomorph b).toOpenPartialHomeomorph

@[simp] theorem signChart_apply (b : Bool) (x : E) : signChart b x = sign b • x := rfl
@[simp] theorem signChart_symm_apply (b : Bool) (x : E) : (signChart b).symm x = sign b • x := rfl
@[simp] theorem signChart_source (b : Bool) : (signChart (E := E) b).source = univ := rfl
@[simp] theorem signChart_target (b : Bool) : (signChart (E := E) b).target = univ := rfl
@[simp] theorem signChart_symm (b : Bool) : (signChart (E := E) b).symm = signChart b := rfl

theorem signChart_mem_groupoid (b : Bool) :
    signChart (E := E) b ∈ contDiffGroupoid ∞ 𝓘(ℝ,E) := by
  constructor <;>
    simpa [contDiffPregroupoid, signChart, signHomeomorph, Function.comp_def,
      Pi.smul_def', Function.id_def] using
      (contDiff_const.smul (contDiff_id : ContDiff ℝ ∞ (id : E → E))).contDiffOn

theorem signChart_mem_maximalAtlas (b : Bool) :
    signChart (E := E) b ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ E := by
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff]
  intro e he
  have heq : e = OpenPartialHomeomorph.refl E := by simpa using he
  subst e
  simpa using And.intro (signChart_mem_groupoid (E := E) b)
    (signChart_mem_groupoid (E := E) b)

/-- The same maximal atlas with an arbitrary Boolean choice at each point. -/
def signChartedSpace (s : E → Bool) : ChartedSpace E E :=
  Pro002Resume.ChartReselection.selectedCharts
    (fun q => signChart (s q)) (fun _ => mem_univ _)
    (fun q => signChart_mem_maximalAtlas (s q))

theorem signChartedSpace_isManifold (s : E → Bool) :
    letI := signChartedSpace s
    IsManifold 𝓘(ℝ,E) ∞ E :=
  Pro002Resume.ChartReselection.selectedCharts_isManifold
    (fun q => signChart (s q)) (fun _ => mem_univ _)
    (fun q => signChart_mem_maximalAtlas (s q))

/-- Exact tangent trivialization in the new charted structure, not a chosen
replacement frame. Arbitrary selector dependence appears as the sign product. -/
theorem fixed_tangent_readout (s : E → Bool) (a q : E) :
    letI := signChartedSpace s
    letI := signChartedSpace_isManifold s
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).continuousLinearMapAt ℝ q =
      (sign (s a) * sign (s q)) • ContinuousLinearMap.id ℝ E := by
  letI := signChartedSpace s
  letI := signChartedSpace_isManifold s
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (show q ∈ (chartAt E a).source from mem_univ _)]
  rw [tangentBundleCore_coordChange_achart]
  have hc : (extChartAt 𝓘(ℝ,E) a ∘ (extChartAt 𝓘(ℝ,E) q).symm) =
      fun x : E => (sign (s a) * sign (s q)) • x := by
    funext x
    change sign (s a) • (sign (s q) • x) = _
    rw [mul_smul]
  rw [hc]
  have hr : range 𝓘(ℝ,E) = (univ : Set E) := by simp
  rw [hr, fderivWithin_univ]
  exact ((hasFDerivAt_id _).const_smul (sign (s a) * sign (s q))).fderiv

theorem fixed_tangent_return (s : E → Bool) (a q : E) :
    letI := signChartedSpace s
    letI := signChartedSpace_isManifold s
    (trivializationAt E (TangentSpace 𝓘(ℝ,E)) a).symmL ℝ q =
      (sign (s q) * sign (s a)) • ContinuousLinearMap.id ℝ E := by
  letI := signChartedSpace s
  letI := signChartedSpace_isManifold s
  rw [TangentBundle.symmL_trivializationAt_eq_core
    (show q ∈ (chartAt E a).source from mem_univ _)]
  rw [tangentBundleCore_coordChange_achart]
  have hc : (extChartAt 𝓘(ℝ,E) q ∘ (extChartAt 𝓘(ℝ,E) a).symm) =
      fun x : E => (sign (s q) * sign (s a)) • x := by
    funext x
    change sign (s q) • (sign (s a) • x) = _
    rw [mul_smul]
  rw [hc]
  have hr : range 𝓘(ℝ,E) = (univ : Set E) := by simp
  rw [hr, fderivWithin_univ]
  exact ((hasFDerivAt_id _).const_smul (sign (s q) * sign (s a))).fderiv

end Pro002Resume.SignChartTangent
