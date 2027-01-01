import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02UniformMesh
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def affineCurveCell (f : ℝ → Model 4) (a b s : ℝ) : Model 4 :=
  f a+(s-a) • actualChordVelocity f a b

theorem affineCurveCell_hasDerivAt (f : ℝ → Model 4) (a b s : ℝ) :
    HasDerivAt (affineCurveCell f a b) (actualChordVelocity f a b) s := by
  have h := (hasDerivAt_const s (f a)).add
    (((hasDerivAt_id s).sub_const a).smul_const (actualChordVelocity f a b))
  convert h using 1 <;> simp [affineCurveCell]
  rfl

theorem affineCurveCell_nativeSegment (f : ℝ → Model 4) (a b s : ℝ) :
    affineCurveCell f a b s=nativeSegment (f a) (f b) ((s-a)/(b-a)) := by
  unfold affineCurveCell actualChordVelocity nativeSegment
  simp only [div_eq_mul_inv,←smul_smul]
  module

def actualMeshPosition (f : ℝ → Model 4) (n : ℕ) (t : ℝ) : Model 4 :=
  affineCurveCell f (meshLeft n t) (meshRight n t) t

theorem actualMeshPosition_mem_ball (f : ℝ → Model 4) (c : Model 4) (r : ℝ)
    (hf : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r) (n : ℕ) (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
    actualMeshPosition f n t∈Metric.ball c r := by
  obtain ⟨ha0,hat,htb,hb1⟩ := actualMesh_bounds n t ht
  have hab : meshLeft n t<meshRight n t := lt_of_le_of_lt hat htb
  have hθ : (t-meshLeft n t)/(meshRight n t-meshLeft n t)∈Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hat) (sub_pos.mpr hab).le
    · exact (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  rw [actualMeshPosition,affineCurveCell_nativeSegment]
  exact nativeSegment_mem_ball c _ _ r (hf _ ⟨ha0,le_trans hat ht.2.le⟩)
    (hf _ ⟨le_trans ht.1 htb.le,hb1⟩) _ hθ

/-- Actual finite affine interpolation converges to the original smooth curve,
with the already proved actual chord velocity convergence. -/
theorem actualMeshPosition_tendsto (f v : ℝ → Model 4)
    (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s) (t : ℝ)
    (hv : ContinuousAt v t) (ht : t∈Ico (0:ℝ) 1) :
    Tendsto (fun n=>actualMeshPosition f n t) atTop (𝓝 (f t)) := by
  have ha := actualMesh_left_tendsto t ht
  have hp := (hf t ⟨ht.1,ht.2.le⟩).continuousAt.tendsto.comp ha
  have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hs := (hc.sub ha).smul (actualUniformMesh_chordVelocity_tendsto f v hf t hv ht)
  have h := hp.add hs
  simpa only [actualMeshPosition,affineCurveCell,Function.comp_def,sub_self,zero_smul,add_zero] using h

theorem actualMeshVelocity_uniform_bound (f v : ℝ → Model 4)
    (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) :
    ∃ C : ℝ, 0<C ∧ ∀n,∀t∈Ico (0:ℝ) 1,
      ‖actualChordVelocity f (meshLeft n t) (meshRight n t)‖≤C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine ⟨|C|+1,by positivity,?_⟩
  intro n t ht
  obtain ⟨ha0,hat,htb,hb1⟩ := actualMesh_bounds n t ht
  have hab : meshLeft n t<meshRight n t := lt_of_le_of_lt hat htb
  have h := actualChordVelocity_error f v 0 _ _ (|C|+1) hab
    (fun s hs=>hf s ⟨le_trans ha0 hs.1,le_trans hs.2 hb1⟩) (by
      intro s hs
      simpa only [sub_zero] using (hC s ⟨le_trans ha0 hs.1,le_trans hs.2 hb1⟩).trans
        (show C≤|C|+1 by linarith [le_abs_self C]))
  simpa only [sub_zero] using h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.affineCurveCell_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMeshPosition_tendsto
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMeshVelocity_uniform_bound
