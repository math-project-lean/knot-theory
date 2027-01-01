import KnotHolonomy.ContractRevision20261109.SourceCapAngularNormalDifferential

/-! A proved small punctured-neighborhood linearization: differentiability
with an actual invertible derivative supplies one radius on which the
straight homotopy to that derivative avoids zero for ALL homotopy times.
No radius estimate or nonzero-homotopy premise is passed to the caller. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceNormalLinearization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def normalLinearBlend (L : E≃L[ℝ]F) (f : E→F) (s : I) (w : E) : F :=
  L w+(s:ℝ)•(f w-L w)

theorem normalLinearBlend_zero (L : E≃L[ℝ]F) (f : E→F) (w : E) :
    normalLinearBlend L f 0 w=L w := by simp [normalLinearBlend]

theorem normalLinearBlend_one (L : E≃L[ℝ]F) (f : E→F) (w : E) :
    normalLinearBlend L f 1 w=f w := by simp [normalLinearBlend]

theorem exists_normalLinearization_radius (L : E≃L[ℝ]F) (f : E→F)
    (hf0 : f 0=0) (hf : HasFDerivAt f L.toContinuousLinearMap 0) :
    ∃ r:ℝ,0<r ∧ ∀ w:E,‖w‖≤r→w≠0→∀ s:I,normalLinearBlend L f s w≠0 := by
  let M:ℝ:=‖L.symm.toContinuousLinearMap‖+1
  have hM:0<M:=by dsimp [M];positivity
  have hop:‖L.symm.toContinuousLinearMap‖≤M:=by dsimp [M];linarith
  let c:ℝ:=(2*M)⁻¹
  have hc:0<c:=inv_pos.mpr (mul_pos (by norm_num) hM)
  have hMc:M*c=1/2:=by
    dsimp [c]
    field_simp [hM.ne']
    <;> ring
  obtain ⟨r,hr,hbound⟩:=Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hc)
  refine ⟨r/2,half_pos hr,?_⟩
  intro w hw hw0 s he
  have hsmall:dist w (0:E)<r:=by
    rw [dist_zero_right]
    exact hw.trans_lt (half_lt_self hr)
  have herr:‖f w-L w‖≤c*‖w‖:=by
    have hh:=hbound hsmall
    change ‖f w-f 0-L (w-0)‖≤c*‖w-0‖ at hh
    simpa only [hf0,sub_zero] using hh
  have hlin:L w=-((s:ℝ)•(f w-L w)):=eq_neg_of_add_eq_zero_left he
  have hnorm:‖L w‖≤‖f w-L w‖:=calc
    ‖L w‖=‖-((s:ℝ)•(f w-L w))‖:=congrArg norm hlin
    _=(s:ℝ)*‖f w-L w‖:=by
      rw [norm_neg,norm_smul,Real.norm_of_nonneg s.property.1]
    _≤‖f w-L w‖:=mul_le_of_le_one_left (norm_nonneg _) s.property.2
  have hinv:‖w‖≤‖L.symm.toContinuousLinearMap‖*‖L w‖:=by
    have h:=L.symm.toContinuousLinearMap.le_opNorm (L w)
    change ‖L.symm (L w)‖≤‖L.symm.toContinuousLinearMap‖*‖L w‖ at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  have hwbound:‖w‖≤(1/2:ℝ)*‖w‖:=calc
    ‖w‖≤‖L.symm.toContinuousLinearMap‖*‖L w‖:=hinv
    _≤M*‖L w‖:=mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    _≤M*‖f w-L w‖:=mul_le_mul_of_nonneg_left hnorm hM.le
    _≤M*(c*‖w‖):=mul_le_mul_of_nonneg_left herr hM.le
    _=(1/2:ℝ)*‖w‖:=by rw [←mul_assoc,hMc]
  linarith [norm_pos_iff.mpr hw0]

#print axioms exists_normalLinearization_radius
end KnotHolonomy.ContractRevision20261109.SourceNormalLinearization
