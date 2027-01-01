import SC25BoundaryClockGerm
import SC25LocalMapGerm
import SC25PositiveScalarLocal

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Filter Topology CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25

/-- The actual original boundary clocks, with any two positive radii,
induce the SAME integral local map. The proof uses their genuine chart
germs and the already proved positive-linear local degree. -/
theorem boundaryClock_localMap_eq {Y : Type} [TopologicalSpace Y] [T1Space Y]
    (e : OpenPartialHomeomorph Y (Fin 3 → ℝ)) (p : Y) (hp : p ∈ e.source)
    (f₁ f₂ : C(PD04.V 3,Y)) (h₁ : f₁ 0 = p) (h₂ : f₂ 0 = p)
    (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hc₁ : ∀ y, e (f₁ y) = e p + r₁ • PD06.tanCube y)
    (hc₂ : ∀ y, e (f₂ y) = e p + r₂ • PD06.tanCube y) :
    integralRelativeHomologyMap 3 f₁ (boundaryClock_avoids e p f₁ r₁ hr₁.ne' hc₁) =
      integralRelativeHomologyMap 3 f₂ (boundaryClock_avoids e p f₂ r₂ hr₂.ne' hc₂) := by
  let A := positiveScalarEquiv (E:=PD04.V 3) (r₁/r₂) (div_ne_zero hr₁.ne' hr₂.ne')
  let g : C(PD04.V 3,Y) := f₂.comp (A : C(PD04.V 3,PD04.V 3))
  have hAt : Tendsto (⇑A) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using A.continuous.tendsto 0
  have hf₁t : Tendsto (⇑f₁) (𝓝 0) (𝓝 p) := by
    simpa only [h₁] using f₁.continuous.tendsto 0
  have hf₂t : Tendsto (⇑f₂) (𝓝 0) (𝓝 p) := by
    simpa only [h₂] using f₂.continuous.tendsto 0
  have hgerm : (⇑f₁) =ᶠ[𝓝 0] (⇑g) := by
    filter_upwards [boundaryClock_germ e p f₁ r₁ hc₁,
      (boundaryClock_germ e p f₂ r₂ hc₂).comp_tendsto hAt,
      hf₁t (e.open_source.mem_nhds hp),
      (hf₂t.comp hAt) (e.open_source.mem_nhds hp)] with y hy₁ hy₂ hs₁ hs₂
    change f₁ y = f₂ (A y)
    apply e.injOn hs₁ hs₂
    change e (f₂ (A y)) = e p + r₂ • (A y).ofLp at hy₂
    change e (f₁ y) = e (f₂ (A y))
    rw [hy₁,hy₂]
    congr 1
    change r₁ • y.ofLp = r₂ • ((r₁/r₂) • y.ofLp)
    rw [smul_smul]
    congr 1
    field_simp
  obtain ⟨S,hS,hEq⟩ := hgerm.exists_mem
  obtain ⟨U,hUS,hU,h0⟩ := mem_nhds_iff.mp hS
  have ha := PD05.linearPreservesPuncture A
  have hf₁ := boundaryClock_avoids e p f₁ r₁ hr₁.ne' hc₁
  have hf₂ := boundaryClock_avoids e p f₂ r₂ hr₂.ne' hc₂
  calc
    integralRelativeHomologyMap 3 f₁ hf₁ = integralRelativeHomologyMap 3 g (hf₂.comp ha) :=
      localHomologyMap_germ 3 0 p f₁ g hf₁ (hf₂.comp ha) U hU h0 (fun y hy => hEq (hUS hy))
    _ = integralRelativeHomologyMap 3 f₂ hf₂ ∘ₗ integralRelativeHomologyMap 3
      (A : C(PD04.V 3,PD04.V 3)) ha := integralRelativeHomologyMap_comp 3 _ _ _ _
    _ = integralRelativeHomologyMap 3 f₂ hf₂ := by
      rw [positiveScalarEquiv_local_id (r₁/r₂) (div_pos hr₁ hr₂) 3 (by simp [PD04.V]),
        LinearMap.comp_id]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
