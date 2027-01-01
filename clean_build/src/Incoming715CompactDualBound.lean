import Physical701HistoricalGG02CompactPhysicalDualBound
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] 

theorem compactSupportedPhysicalDualBound
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (L : ∀ q : M,TangentSpace I q →L[ℝ] ℝ)
    (cl : Continuous (fun z : TangentBundle I M=>L z.proj z.2))
    (C : Set M) (hc : IsCompact C) (outside : ∀ q∉C, L q=0) :
    ∃ K : ℝ,0<K ∧ ∀ q v, |L q v| ≤ K * Real.sqrt (G q v v) := by
  classical
  have loc (a : M) : ∃ U : Set M, IsOpen U ∧ a∈U ∧ ∃ K : ℝ,0<K ∧
      ∀ q∈U, ∀ v, |L q v| ≤ K * Real.sqrt (G q v v) := by
    let e := trivializationAt E (TangentSpace I) a
    have ha : a∈e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    obtain ⟨C,hC,ai,sub⟩ := exists_compact_subset e.open_baseSet ha
    let D := C ×ˢ Metric.sphere (0:E) 1
    have compact : IsCompact D := hC.prod (isCompact_sphere _ _)
    let F := fun z : M × E => (⟨z.1,e.symmL ℝ z.1 z.2⟩ : TangentBundle I M)
    have cf : ContinuousOn F D := by
      intro z hz
      have hq := sub hz.1
      have c := ((e.contMDiffOn_symm (IB:=I) (n:=∞)).contMDiffAt (e.open_target.mem_nhds (e.mem_target.mpr hq))).continuousAt
      apply (c.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hq)] with x hx
      change (⟨x.1,e.symmL ℝ x.1 x.2⟩ : TangentBundle I M)=_
      rw [e.symmL_apply hx]; exact e.mk_symm hx _
    let ratio := fun z : M × E=> |L (F z).proj (F z).2| / Real.sqrt (G (F z).proj (F z).2 (F z).2)
    have Gp (z : M × E) (hz : z∈D) : 0<G (F z).proj (F z).2 (F z).2 := by
      apply pos; intro h
      have hv := e.continuousLinearMapAt_symmL (R:=ℝ) (sub hz.1) z.2
      change e.symmL ℝ z.1 z.2=0 at h
      rw [h,map_zero] at hv
      have unit : ‖z.2‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hz.2
      simp [←hv] at unit
    have cr : ContinuousOn ratio D := ((cl.comp_continuousOn cf).abs).div
      (Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn cf)) (fun z hz=>(Real.sqrt_pos.mpr (Gp z hz)).ne')
    obtain ⟨B,hB⟩ := (compact.image_of_continuousOn cr).bddAbove
    let K := max B 1
    have hk : 0<K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨interior C,isOpen_interior,ai,K,hk,?_⟩
    intro q hq v
    have qc := interior_subset hq
    let w := e.continuousLinearMapAt ℝ q v
    have recover : e.symmL ℝ q w=v := e.symmL_continuousLinearMapAt (sub qc) v
    by_cases zero : w=0
    · have vz : v=0 := by simpa [zero] using recover.symm
      simp [vz]
    have hnorm := norm_pos_iff.mpr zero
    let u := ‖w‖⁻¹ • w
    have unit : ‖u‖=1 := by simp [u,norm_smul,hnorm.ne']
    have mem : (q,u)∈D := ⟨qc,by simpa [Metric.mem_sphere,dist_zero_right] using unit⟩
    have bound := (div_le_iff₀ (Real.sqrt_pos.mpr (Gp (q,u) mem))).mp (show ratio (q,u)≤K from (hB ⟨(q,u),mem,rfl⟩).trans (le_max_left _ _))
    let v₀ := e.symmL ℝ q u
    change |L q v₀| ≤ K*Real.sqrt (G q v₀ v₀) at bound
    have rep : v=‖w‖ • v₀ := by
      rw [←recover]; change _=‖w‖ • e.symmL ℝ q (‖w‖⁻¹ • w)
      rw [map_smul,smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
    rw [rep]; simp only [map_smul,smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
    change _ ≤ K * Real.sqrt (‖w‖ * (‖w‖ * G q v₀ v₀))
    rw [←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left bound (norm_nonneg w),show ‖w‖*(K*Real.sqrt (G q v₀ v₀))=K*(‖w‖*Real.sqrt (G q v₀ v₀)) by ring]
  choose U op cover k hk Lk using loc
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover U op (fun x _=>mem_iUnion.mpr ⟨x,cover x⟩)
  let K := 1+∑ a∈t,k a
  have total : 0≤∑ a∈t,k a := Finset.sum_nonneg fun a _=>(hk a).le
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro q v
  by_cases qc : q∈C
  · obtain ⟨a,h⟩ := mem_iUnion.mp (ht qc)
    obtain ⟨ha,hq⟩ := mem_iUnion.mp h
    have ka : k a≤∑ b∈t,k b := Finset.single_le_sum (fun b _=>(hk b).le) ha
    exact (Lk a q hq v).trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.sqrt_nonneg _))
  · rw [outside q qc]
    simp only [zero_apply,abs_zero]
    exact mul_nonneg (by dsimp [K]; linarith) (Real.sqrt_nonneg _)
#print axioms compactSupportedPhysicalDualBound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
