import KnotHolonomy.ContractRevision20261109.SourceSquareBoundaryPaths001

/-! The actual four-edge loop and the original positive clock, started at
the same lower-left corner, remain in a common strict half-plane on each
quarter. Hence their pointwise straight homotopy avoids the origin. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Convexity
open scoped Topology unitInterval BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceSquareClockGeometry001
open DifferentialGeometry.Topology SourceSquareBoundaryPaths001
open SourceCubeFacetCombinatorics001 KnotHolonomy.Topology.SingularLoopClass

theorem squareEdge_fixed_coordinates (i:Fin 4) (t:unitInterval) :
    (i=0 → (squareEdgePath i t).val.im=-1) ∧
    (i=1 → (squareEdgePath i t).val.re=1) ∧
    (i=2 → (squareEdgePath i t).val.im=1) ∧
    (i=3 → (squareEdgePath i t).val.re=-1) := by
  have hw:(oneSimplexHomeomorph.symm t).weights 0+
      (oneSimplexHomeomorph.symm t).weights 1=1 := by
    simpa [Fin.sum_univ_two] using (oneSimplexHomeomorph.symm t).total_of_fintype
  fin_cases i
  all_goals norm_num [squareEdgePath,squarePuncturedEdgeMap,squareComplexEdgeMap,
    affineSimplexMap,Fin.sum_univ_two,Function.comp_def,squareComplexVertex,squareEdgeBits,
    Complex.real_smul]
  all_goals linarith

theorem squareBoundaryLoop_bottom (t:I) (ht:(t:ℝ)≤1/4) :
    (squareBoundaryLoop t).val.im=-1 := by
  have ha:(t:ℝ)≤1/2 := by linarith
  have hb:2*(t:ℝ)≤1/2 := by linarith
  rw [squareBoundaryLoop,Path.trans_apply,dif_pos ha,Path.trans_apply,dif_pos hb]
  exact (squareEdge_fixed_coordinates 0 _).1 rfl

theorem squareBoundaryLoop_right (t:I) (ht:1/4<(t:ℝ)) (ht':(t:ℝ)≤1/2) :
    (squareBoundaryLoop t).val.re=1 := by
  have hb:¬2*(t:ℝ)≤1/2 := by linarith
  rw [squareBoundaryLoop,Path.trans_apply,dif_pos ht',Path.trans_apply,dif_neg hb]
  exact (squareEdge_fixed_coordinates 1 _).2.1 rfl

theorem squareBoundaryLoop_top (t:I) (ht:1/2<(t:ℝ)) (ht':(t:ℝ)≤3/4) :
    (squareBoundaryLoop t).val.im=1 := by
  have ha:¬(t:ℝ)≤1/2 := not_le.mpr ht
  have hb:2*(t:ℝ)-1≤1/2 := by linarith
  rw [squareBoundaryLoop,Path.trans_apply,dif_neg ha,Path.trans_apply,dif_pos hb,Path.symm_apply]
  exact (squareEdge_fixed_coordinates 2 _).2.2.1 rfl

theorem squareBoundaryLoop_left (t:I) (ht:3/4<(t:ℝ)) :
    (squareBoundaryLoop t).val.re=-1 := by
  have ha:¬(t:ℝ)≤1/2 := by linarith
  have hb:¬2*(t:ℝ)-1≤1/2 := by linarith
  rw [squareBoundaryLoop,Path.trans_apply,dif_neg ha,Path.trans_apply,dif_neg hb,Path.symm_apply]
  exact (squareEdge_fixed_coordinates 3 _).2.2.2 rfl

def cornerClock (r:ℝ) : ℂ := (-1-Complex.I)*(Circle.exp r:ℂ)

theorem cornerClock_re (r:ℝ) : (cornerClock r).re=Real.sin r-Real.cos r := by
  simp [cornerClock,Circle.coe_exp,Complex.mul_re,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  ring

theorem cornerClock_im (r:ℝ) : (cornerClock r).im=-(Real.cos r+Real.sin r) := by
  simp [cornerClock,Circle.coe_exp,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

theorem quarter_sin_cos_pos (r:ℝ) (h0:0≤r) (h1:r≤Real.pi/2) :
    0<Real.sin r+Real.cos r := by
  have hs:=Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc:=Real.cos_nonneg_of_mem_Icc (show r∈Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],h1⟩)
  by_contra h
  have hsin:Real.sin r=0 := by linarith
  have hcos:Real.cos r=0 := by linarith
  have hsq:=Real.sin_sq_add_cos_sq r
  rw [hsin,hcos] at hsq
  norm_num at hsq

theorem cornerClock_bottom (r:ℝ) (h0:0≤r) (h1:r≤Real.pi/2) :
    (cornerClock r).im<0 := by
  rw [cornerClock_im]
  linarith [quarter_sin_cos_pos r h0 h1]

theorem cornerClock_right (r:ℝ) (h0:Real.pi/2≤r) (h1:r≤Real.pi) :
    0<(cornerClock r).re := by
  have h:=quarter_sin_cos_pos (r-Real.pi/2) (by linarith) (by linarith)
  rw [cornerClock_re,show r=(r-Real.pi/2)+Real.pi/2 by ring,
    Real.sin_add_pi_div_two,Real.cos_add_pi_div_two]
  linarith

theorem cornerClock_top (r:ℝ) (h0:Real.pi≤r) (h1:r≤3*Real.pi/2) :
    0<(cornerClock r).im := by
  have h:=quarter_sin_cos_pos (r-Real.pi) (by linarith) (by linarith)
  rw [cornerClock_im,show r=(r-Real.pi)+Real.pi by ring,Real.sin_add_pi,Real.cos_add_pi]
  linarith

theorem cornerClock_left (r:ℝ) (h0:3*Real.pi/2≤r) (h1:r≤2*Real.pi) :
    (cornerClock r).re<0 := by
  have h:=quarter_sin_cos_pos (r-3*Real.pi/2) (by linarith) (by linarith)
  rw [cornerClock_re,show r=((r-3*Real.pi/2)+Real.pi)+Real.pi/2 by ring,
    Real.sin_add_pi_div_two,Real.cos_add_pi_div_two,Real.cos_add_pi,Real.sin_add_pi]
  linarith

def complexBlend (s:I) (z w:ℂ) : ℂ := (1-(s:ℝ)) • z+(s:ℝ) • w

theorem complexBlend_re (s:I) (z w:ℂ) :
    (complexBlend s z w).re=(1-(s:ℝ))*z.re+(s:ℝ)*w.re := by
  simp [complexBlend,Complex.real_smul]

theorem complexBlend_im (s:I) (z w:ℂ) :
    (complexBlend s z w).im=(1-(s:ℝ))*z.im+(s:ℝ)*w.im := by
  simp [complexBlend,Complex.real_smul]

theorem real_blend_neg (s:I) (a b:ℝ) (ha:a<0) (hb:b<0) :
    (1-(s:ℝ))*a+(s:ℝ)*b<0 := by
  by_cases hs:(s:ℝ)=0
  · simpa [hs] using ha
  have hs':0<(s:ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
  have hleft: (1-(s:ℝ))*a≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.property.2) ha.le
  have hright: (s:ℝ)*b<0 := mul_neg_of_pos_of_neg hs' hb
  linarith

theorem real_blend_pos (s:I) (a b:ℝ) (ha:0<a) (hb:0<b) :
    0<(1-(s:ℝ))*a+(s:ℝ)*b := by
  have h:=real_blend_neg s (-a) (-b) (by linarith) (by linarith)
  linarith

theorem squareClockBlend_ne_zero (s t:I) :
    complexBlend s (squareBoundaryLoop t).val (cornerClock (2*Real.pi*(t:ℝ)))≠0 := by
  intro he
  by_cases ht0:(t:ℝ)≤1/4
  · have hclock:=cornerClock_bottom (2*Real.pi*(t:ℝ))
      (by nlinarith [Real.pi_pos,t.property.1]) (by nlinarith [Real.pi_pos])
    have h:=congrArg Complex.im he
    rw [complexBlend_im,squareBoundaryLoop_bottom t ht0] at h
    have hn:=real_blend_neg s (-1) _ (by norm_num) hclock
    norm_num at h
    linarith
  by_cases ht1:(t:ℝ)≤1/2
  · have hclock:=cornerClock_right (2*Real.pi*(t:ℝ))
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h:=congrArg Complex.re he
    rw [complexBlend_re,squareBoundaryLoop_right t (not_le.mp ht0) ht1] at h
    have hn:=real_blend_pos s 1 _ (by norm_num) hclock
    norm_num at h
    linarith
  by_cases ht2:(t:ℝ)≤3/4
  · have hclock:=cornerClock_top (2*Real.pi*(t:ℝ))
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have h:=congrArg Complex.im he
    rw [complexBlend_im,squareBoundaryLoop_top t (not_le.mp ht1) ht2] at h
    have hn:=real_blend_pos s 1 _ (by norm_num) hclock
    norm_num at h
    linarith
  · have hclock:=cornerClock_left (2*Real.pi*(t:ℝ))
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos,t.property.2])
    have h:=congrArg Complex.re he
    rw [complexBlend_re,squareBoundaryLoop_left t (not_le.mp ht2)] at h
    have hn:=real_blend_neg s (-1) _ (by norm_num) hclock
    norm_num at h
    linarith

#print axioms squareClockBlend_ne_zero
end KnotHolonomy.ContractRevision20261109.SourceSquareClockGeometry001
