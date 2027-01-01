import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
open GC03 GC04 GC05 GC06 GC07

section Fiber
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)}
  {D : GC03Data g K I O} (B : GC05Data D)

lemma native_endpoint_first (z : Phase m) : (B.chart z).1 = z.1 := by
  rw [B.forward]
  rfl

lemma native_log_first (z : Phase m) (hz : z ∈ B.chart.target) :
    (B.chart.symm z).1 = z.1 := by
  have h := congrArg Prod.fst (B.chart.right_inv hz)
  rwa [native_endpoint_first] at h

/-- The literal GC05 endpoint chart restricted to one tangent fibre.
Its inverse is the original GC05 logarithm at the retained basepoint. -/
def nativeFiberChart (x : Coord m) : OpenPartialHomeomorph (Coord m) (Coord m) where
  toFun v := (B.chart (x,v)).2
  invFun y := (B.chart.symm (x,y)).2
  source := (fun v => (x,v)) ⁻¹' B.chart.source
  target := (fun y => (x,y)) ⁻¹' B.chart.target
  map_source' v hv := by
    have h := B.chart.map_source hv
    have he : B.chart (x,v) = (x,(B.chart (x,v)).2) :=
      Prod.ext (native_endpoint_first B _) rfl
    rwa [he] at h
  map_target' y hy := by
    have h := B.chart.map_target hy
    have he : B.chart.symm (x,y) = (x,(B.chart.symm (x,y)).2) :=
      Prod.ext (native_log_first B _ hy) rfl
    rwa [he] at h
  left_inv' v hv := by
    have h := congrArg Prod.snd (B.chart.left_inv hv)
    have he : B.chart (x,v) = (x,(B.chart (x,v)).2) :=
      Prod.ext (native_endpoint_first B _) rfl
    rwa [he] at h
  right_inv' y hy := by
    have h := congrArg Prod.snd (B.chart.right_inv hy)
    have he : B.chart.symm (x,y) = (x,(B.chart.symm (x,y)).2) :=
      Prod.ext (native_log_first B _ hy) rfl
    rwa [he] at h
  open_source := B.chart.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := B.chart.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    (B.chart.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => h)).snd
  continuousOn_invFun :=
    (B.chart.symm.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => h)).snd

lemma nativeFiber_source_smul (x v : Coord m)
    (hv : v ∈ (nativeFiberChart B x).source) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t • v ∈ (nativeFiberChart B x).source := by
  change (x,t • v) ∈ B.chart.source
  change (x,v) ∈ B.chart.source at hv
  rw [B.source_eq] at hv ⊢
  obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hv
  obtain ⟨k,hk,rfl⟩ := hz
  refine Metric.mem_thickening_iff.mpr ⟨(k,0),⟨k,hk,rfl⟩,?_⟩
  rw [Prod.dist_eq, dist_zero_right, max_lt_iff] at hd ⊢
  refine ⟨hd.1,?_⟩
  calc
    ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ < B.radius := by simpa using hd.2

lemma nativeFiber_source_zero (x v : Coord m)
    (hv : v ∈ (nativeFiberChart B x).source) :
    0 ∈ (nativeFiberChart B x).source := by
  simpa using nativeFiber_source_smul B x v hv 0 (by norm_num) (by norm_num)

lemma nativeFiber_zero (hIO : I ⊆ O) (x : Coord m)
    (hz : (0 : Coord m) ∈ (nativeFiberChart B x).source) :
    nativeFiberChart B x 0 = x := by
  have tub : (x,(0:Coord m)) ∈ Metric.thickening D.radius (phaseZero K) := by
    simpa using (B.tube_bound (x,0) hz).2
  have hb : D.time/2 ∈ Ioo (-D.time) D.time :=
    ⟨by linarith [D.time_pos], half_lt_self D.time_pos⟩
  have sc := congrArg Prod.fst
    (flow_scale D hIO x (0 : Coord m) 0 (by norm_num) tub (by simpa using tub) _ hb)
  change (B.chart (x,0)).2 = x
  rw [B.forward]
  simpa [endpointPair, normalizedExp, reparam, D.initial _ tub] using sc

lemma nativeFiber_log_self (hIO : I ⊆ O) (x : Coord m)
    (hx : (x,x) ∈ B.chart.target) :
    (nativeFiberChart B x).symm x = 0 := by
  have hv := (nativeFiberChart B x).map_target hx
  have hz := nativeFiber_source_zero B x _ hv
  have hi := (nativeFiberChart B x).left_inv hz
  rwa [nativeFiber_zero B hIO x hz] at hi

lemma native_normalPath_initial (z : Phase m) (hz : z ∈ B.chart.target) :
    normalPath B z 0 = (z.1,(B.chart.symm z).2) := by
  have tw := (B.tube_bound _ (B.chart.map_target hz)).2
  have base := native_log_first B z hz
  have hb : D.time/2 ≠ 0 := ne_of_gt (half_pos D.time_pos)
  simp only [normalPath, reparam, mul_zero, D.initial _ tw]
  simp only [smul_smul, mul_inv_cancel₀ hb, one_smul, base]

lemma native_normalPath_scaled_endpoint (hIO : I ⊆ O) (x y : Coord m)
    (hxy : (x,y) ∈ B.chart.target) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (normalPath B (x,y) t).1 =
      nativeFiberChart B x (t • (nativeFiberChart B x).symm y) := by
  let v := (B.chart.symm (x,y)).2
  let b := D.time/2
  have base : (B.chart.symm (x,y)).1 = x := native_log_first B _ hxy
  have hv : v ∈ (nativeFiberChart B x).source := (nativeFiberChart B x).map_target hxy
  have htv := nativeFiber_source_smul B x v hv t ht.1 ht.2
  have tub := (B.tube_bound (x,v) hv).2
  have tubs := (B.tube_bound (x,t • v) htv).2
  have tubs' : (x,t • (b⁻¹ • v)) ∈ Metric.thickening D.radius (phaseZero K) := by
    simpa only [b, smul_comm t] using tubs
  have hb : b ∈ Ioo (-D.time) D.time :=
    ⟨by dsimp [b]; linarith [D.time_pos],half_lt_self D.time_pos⟩
  have sc := congrArg Prod.fst
    (flow_scale D hIO x (b⁻¹ • v) t (by simpa only [abs_of_nonneg ht.1] using ht.2) tub tubs' b hb)
  change _ = (B.chart (x,t • v)).2
  rw [B.forward]
  simpa only [normalPath, reparam, endpointPair, normalizedExp, base, v, b,
    smul_comm t, mul_comm t] using sc.symm

end Fiber
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
