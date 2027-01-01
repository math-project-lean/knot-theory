import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04MixSpaceTime
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
theorem actual_joint_C_one {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hi : IsOpen inner) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (z : Phase m)
    (hz : z ∈ Metric.thickening D.radius (phaseZero K)) :
    ∃ a > 0, ∃ T > 0, ContDiffOn ℝ 1 (fun u : Phase m × ℝ => D.flow u.1 u.2)
      (Metric.ball z a ×ˢ Ioo (-T) T) := by
  obtain ⟨a,ha,T,hT,hTD,J,Jcont,H⟩ := actual_spatial_derivative D hi hio hs hn z hz
  obtain ⟨b,hb,d,hd,hjet⟩ := actual_jointly_continuous_jets D hio hs hn z hz
  let V := Metric.ball z (min a b) ×ˢ Ioo (-min T d) (min T d)
  let F := fun u : Phase m × ℝ => D.flow u.1 u.2
  let B := fun u => spray g (F u)
  have Vo : IsOpen V := Metric.isOpen_ball.prod isOpen_Ioo
  have hV (u : Phase m × ℝ) (hu : u ∈ V) :
      (u.1 ∈ Metric.ball z a ∧ u.2 ∈ Icc (-T) T) ∧
        u ∈ Metric.ball z b ×ˢ Ioo (-d) d :=
    ⟨⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hu.1).trans_le (min_le_left _ _)),
        (neg_le_neg (min_le_left _ _)).trans hu.2.1.le,hu.2.2.le.trans (min_le_left _ _)⟩,
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hu.1).trans_le (min_le_right _ _)),
        lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hu.2.1,hu.2.2.trans_le (min_le_right _ _)⟩
  have cF : ContinuousOn F V := by
    simpa only [iteratedDeriv_zero] using (hjet 0).mono (fun u hu => (hV u hu).2)
  have hj : ContinuousOn J V := Jcont.mono (fun u hu => (hV u hu).1)
  have inT (u : Phase m × ℝ) (hu : u ∈ V) : u.2 ∈ Icc (-D.time) D.time :=
    ⟨(neg_le_neg hTD.le).trans (hV u hu).1.2.1,(hV u hu).1.2.2.trans hTD.le⟩
  have sol (u : Phase m × ℝ) (hu : u ∈ V) := D.equation _ (H _ (hV u hu).1.1).1 _ (inT u hu)
  have cb : ContinuousOn B V := by
    intro u hu
    have hinner := D.chart_bound _ (H _ (hV u hu).1.1).1 _ (inT u hu)
    exact (spray_contDiffAt g _ (hs _ hinner) (hn _ hinner)).continuousAt.comp_continuousWithinAt
      (f := F) (cF u hu)
  let A := fun u => (J u).coprod (ContinuousLinearMap.toSpanSingleton ℝ (B u))
  have Der (u) (hu : u ∈ V) : HasFDerivAt F (A u) u :=
    mix_space_time F B u (J u) ((H _ (hV u hu).1.1).2.2 _ (hV u hu).1.2).1
      (cb.continuousAt (Vo.mem_nhds hu)) (Filter.mem_of_superset (Vo.mem_nhds hu) fun q hq => sol q hq)
  have Az : ContinuousOn A V := by
    let P := ContinuousLinearMap.fst ℝ (Phase m) ℝ
    let Q := ContinuousLinearMap.snd ℝ (Phase m) ℝ
    let L := ContinuousLinearMap.smulRightL ℝ (Phase m × ℝ) (Phase m) Q
    have c : ContinuousOn (fun u => (J u).comp P + L (B u)) V :=
      (hj.clm_comp continuousOn_const).add (L.continuous.comp_continuousOn cb)
    exact c.congr fun _ _ => by apply ContinuousLinearMap.ext; intro v; rfl
  refine ⟨min a b,lt_min ha hb,min T d,lt_min hT hd,?_⟩
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) Vo).mpr
  exact ⟨fun u hu => (Der u hu).differentiableAt.differentiableWithinAt,by simp,
    contDiffOn_zero.mpr (Az.congr fun u hu => (Der u hu).fderiv)⟩
#print axioms actual_joint_C_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
