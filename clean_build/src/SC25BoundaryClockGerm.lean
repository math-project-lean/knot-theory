import SC25OriginalCubeNormalization

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Topology CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

/-- The original clamp has no additional preimage of the marked center. -/
theorem originalUnitClamp_eq_zero_iff (t : ℝ) : PD06.unitClamp t = 0 ↔ t = 0 := by
  constructor
  · intro ht
    change max (-1) (min 1 t) = 0 at ht
    rcases max_choice (-1 : ℝ) (min 1 t) with h|h
    · have hh := h.symm.trans ht
      norm_num at hh
    · have hh := h.symm.trans ht
      rcases min_choice (1 : ℝ) t with h'|h'
      · have hh' := h'.symm.trans hh
        norm_num at hh'
      · exact h'.symm.trans hh
  · rintro rfl
    norm_num [PD06.unitClamp]

theorem originalUnitClamp_eq_of_abs_lt (t : ℝ) (ht : |t| < 1) : PD06.unitClamp t = t := by
  have h := abs_lt.mp ht
  simp [PD06.unitClamp,min_eq_right h.2.le,max_eq_right h.1.le]

theorem originalTanCube_eq_zero_iff (y : PD04.V 3) : PD06.tanCube y = 0 ↔ y = 0 := by
  constructor
  · intro h
    ext i
    apply (originalUnitClamp_eq_zero_iff (y.ofLp i)).mp
    exact congrFun h i
  · rintro rfl
    ext i
    exact (originalUnitClamp_eq_zero_iff 0).mpr rfl

theorem originalTanCube_germ :
    (fun y : PD04.V 3 => PD06.tanCube y) =ᶠ[𝓝 0] (fun y => y.ofLp) := by
  have hb : (WithLp.ofLp : PD04.V 3 → (Fin 3 → ℝ)) ⁻¹' Metric.ball 0 1 ∈ 𝓝 0 :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds 0 (by norm_num))
  filter_upwards [hb] with y hy
  funext i
  apply originalUnitClamp_eq_of_abs_lt
  have hi : dist (y.ofLp i) (0 : ℝ) ≤ dist y.ofLp 0 :=
    (dist_pi_le_iff (f:=y.ofLp) (g:=(0 : Fin 3 → ℝ)) dist_nonneg).mp le_rfl i
  have hh := lt_of_le_of_lt hi hy
  simpa only [Pi.zero_apply,Real.dist_eq,sub_zero] using hh

/-- Every retained original boundary clock is a genuine map of the
punctured pairs, independent of its irrelevant values away from a chart. -/
theorem boundaryClock_avoids {Y : Type} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y (Fin 3 → ℝ)) (p : Y) (f : C(PD04.V 3,Y))
    (r : ℝ) (hr : r ≠ 0)
    (hclock : ∀ y, e (f y) = e p + r • PD06.tanCube y) :
    MapsTo (⇑f) {0}ᶜ {p}ᶜ := by
  intro y hy hfp
  have hc := hclock y
  rw [mem_singleton_iff.mp hfp] at hc
  have hz : r • PD06.tanCube y = 0 := add_eq_left.mp hc.symm
  have hz' : PD06.tanCube y = 0 := (smul_eq_zero.mp hz).resolve_left hr
  exact hy ((originalTanCube_eq_zero_iff y).mp hz')

/-- Near zero the old clamped clock has exactly its positive affine
formula in the original boundary chart. -/
theorem boundaryClock_germ {Y : Type} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y (Fin 3 → ℝ)) (p : Y) (f : C(PD04.V 3,Y))
    (r : ℝ) (hclock : ∀ y, e (f y) = e p + r • PD06.tanCube y) :
    (fun y => e (f y)) =ᶠ[𝓝 0] (fun y => e p + r • y.ofLp) := by
  filter_upwards [originalTanCube_germ] with y hy
  rw [hclock,hy]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
