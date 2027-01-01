import Actual983Frame
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open GC03

def axis953Sign (a:ℝ) : ℝ := if a<0 then -1 else 1
def axis953Frame (a:ℝ) : Coord 4 ≃L[ℝ] Coord 4 :=
 if a<0 then axis953Reflection else ContinuousLinearEquiv.refl ℝ _

theorem axis953_frame_det (a:ℝ) : (axis953Frame a).toLinearMap.det=axis953Sign a := by
 by_cases h:a<0
 · simpa [axis953Frame,axis953Sign,h] using axis953_reflect_det
 · simp only [axis953Frame,axis953Sign,h,↓reduceIte]
   change LinearMap.det (LinearMap.id : Coord 4→ₗ[ℝ]Coord 4)=1
   exact LinearMap.det_id

theorem axis953_frame_symm_det (a:ℝ) : (axis953Frame a).symm.toLinearMap.det=axis953Sign a := by
 by_cases h:a<0
 · simp only [axis953Frame,axis953Sign,h,↓reduceIte]
   have he:axis953Reflection.symm.toLinearMap=axis953Reflection.toLinearMap:=by ext x i; rfl
   rw [he,axis953_reflect_det]
 · simp only [axis953Frame,axis953Sign,h,↓reduceIte]
   change LinearMap.det (LinearMap.id : Coord 4→ₗ[ℝ]Coord 4)=1
   exact LinearMap.det_id

theorem axis953_sign_sq (a:ℝ):axis953Sign a * axis953Sign a = 1:=by
 by_cases h:a<0 <;> simp [axis953Sign,h]

theorem axis953_sign_at_center {a:ℝ} (h:a≠0) : 0<axis953Sign a*a:=by
 by_cases hn:a<0
 · simp [axis953Sign,hn]
 · simpa [axis953Sign,hn] using (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm h))

/-- Shrink to an actual open sign component using continuity, without postulating a sign. -/
theorem axis953_open_positive_weight {A:Set (Coord 4)} {w:Coord 4→ℝ} {c:Coord 4}
 (hA:IsOpen A) (hc:c∈A) (hw:ContinuousOn w A) (hn:w c≠0):
 ∃ B:Set (Coord 4), IsOpen B ∧ c∈B ∧ B⊆A ∧ ∀ z∈B,0<axis953Sign (w c)*w z:=by
 have hcont : ContinuousAt (fun z=>axis953Sign (w c)*w z) c :=
   continuousAt_const.mul ((hw c hc).continuousAt (hA.mem_nhds hc))
 have hpos : {z | 0<axis953Sign (w c)*w z} ∈ 𝓝 c :=
   hcont (Ioi_mem_nhds (axis953_sign_at_center hn))
 obtain ⟨B,hsub,hopen,hmem⟩:=mem_nhds_iff.mp (Filter.inter_mem (hA.mem_nhds hc) hpos)
 exact ⟨B,hopen,hmem,fun _ h=>(hsub h).1,fun _ h=>(hsub h).2⟩

theorem axis953_raw_scalar {a b ws wt d:ℝ} (hs:0<axis953Sign a*ws)
 (ht:0<axis953Sign b*wt) (hp:0<wt*d/ws):0<axis953Sign b*d*axis953Sign a:=by
 have h:=mul_pos (div_pos hs ht) hp
 have hws:ws≠0:=by rintro rfl; simp at hs
 have hwt:wt≠0:=by rintro rfl; simp at ht
 have hsb:axis953Sign b≠0:=by intro h0; rw [h0,zero_mul] at ht; exact lt_irrefl _ ht
 have he:(axis953Sign a*ws/(axis953Sign b*wt))*(wt*d/ws)=axis953Sign b*d*axis953Sign a:=by
   field_simp
   rw [pow_two,axis953_sign_sq, mul_one]
 rwa [he] at h

theorem axis953_normalized_transition_det (a b:ℝ) (P:Coord 4→Coord 4) (x:Coord 4)
 (hp:DifferentiableAt ℝ P x):
 (fderiv ℝ (fun v=>axis953Frame b (P ((axis953Frame a).symm v))) (axis953Frame a x)).det =
 axis953Sign b*(fderiv ℝ P x).det*axis953Sign a:=by
 let e:=axis953Frame a
 let f:=axis953Frame b
 have hp0:HasFDerivAt P (fderiv ℝ P x) (e.symm (e x)):=by rw [e.symm_apply_apply];exact hp.hasFDerivAt
 have hh:=f.hasFDerivAt.comp (e x) (hp0.comp (e x) e.symm.hasFDerivAt)
 rw [show (fderiv ℝ (fun v=>axis953Frame b (P ((axis953Frame a).symm v))) (axis953Frame a x))=
   f.toContinuousLinearMap.comp ((fderiv ℝ P x).comp e.symm.toContinuousLinearMap) from hh.fderiv]
 change LinearMap.det (f.toLinearMap.comp ((fderiv ℝ P x).toLinearMap.comp e.symm.toLinearMap))=_
 rw [LinearMap.det_comp,LinearMap.det_comp,axis953_frame_det,axis953_frame_symm_det,mul_assoc]

theorem axis953_normalized_raw_positive (a b:ℝ) (P:Coord 4→Coord 4) (x:Coord 4)
 (hp:DifferentiableAt ℝ P x) {ws wt:ℝ} (hs:0<axis953Sign a*ws) (ht:0<axis953Sign b*wt)
 (hc:0<wt*(fderiv ℝ P x).det/ws):
 0<(fderiv ℝ (fun v=>axis953Frame b (P ((axis953Frame a).symm v))) (axis953Frame a x)).det:=by
 rw [axis953_normalized_transition_det a b P x hp]
 exact axis953_raw_scalar hs ht hc
#print axioms axis953_normalized_raw_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
