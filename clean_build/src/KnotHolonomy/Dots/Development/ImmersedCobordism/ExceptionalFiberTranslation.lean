import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSectionCharts

/-! # Genuine fiber-translation diffeomorphisms and embedded perturbed spheres

The maps are literal addition of εP(s)(1,0) in each actual line. No asserted
normal-bundle or Euler-class field is part of the construction.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem exceptionalTranslation_mem (ε : ℝ) (x : LocalBlowup) :
    (localBlowdown x + ε • exceptionalProjectorSection (localBlowupSphere x), localBlowupSphere x) ∈ localBlowupSet := by
  apply (localBlowup_mem_iff _).mpr
  have hx := (localBlowup_mem_iff x.val).mp x.property
  have hs := (localBlowup_mem_iff _).mp (exceptionalProjectorSection_scaled_fixed ε (localBlowupSphere x))
  dsimp only [localBlowdown, localBlowupSphere] at *
  constructor
  · simp only [Prod.fst_add, Prod.snd_add]
    linear_combination hx.1 + hs.1
  · simp only [Prod.fst_add, Prod.snd_add]
    linear_combination hx.2 + hs.2

/-- Actual translation inside the fiber over the unchanged sphere point. -/
def exceptionalTranslation (ε : ℝ) (x : LocalBlowup) : LocalBlowup :=
  ⟨(localBlowdown x + ε • exceptionalProjectorSection (localBlowupSphere x), localBlowupSphere x),
    exceptionalTranslation_mem ε x⟩

@[simp] theorem exceptionalTranslation_projection (ε : ℝ) (x : LocalBlowup) :
    localBlowupSphere (exceptionalTranslation ε x) = localBlowupSphere x := rfl

@[simp] theorem exceptionalTranslation_inverse (ε : ℝ) (x : LocalBlowup) :
    exceptionalTranslation (-ε) (exceptionalTranslation ε x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · change localBlowdown x + ε • exceptionalProjectorSection (localBlowupSphere x) +
      (-ε) • exceptionalProjectorSection (localBlowupSphere x) = localBlowdown x
    simp
  · rfl

theorem exceptionalTranslation_north_coordinates (ε : ℝ) (v : ℂ × ℂ) :
    northBlowupTo (exceptionalTranslation ε (northBlowupFrom v)) =
      (v.1, v.2 + northSectionFiber ε v.1) := by
  apply Prod.ext
  · exact northSlope_northSphere v.1
  · change v.2 + (ε • exceptionalProjectorSection (northSphere v.1)).1 = _
    exact congrArg (fun z : ℂ × ℂ => v.2 + z.2) (exceptionalPerturbation_north_coordinates ε v.1)

theorem exceptionalTranslation_south_coordinates (ε : ℝ) (v : ℂ × ℂ) :
    southBlowupTo (exceptionalTranslation ε (southBlowupFrom v)) =
      (v.1, v.2 + southSectionFiber ε v.1) := by
  apply Prod.ext
  · exact southSlope_southSphere v.1
  · change v.2 + (ε • exceptionalProjectorSection (southSphere v.1)).2 = _
    exact congrArg (fun z : ℂ × ℂ => v.2 + z.2) (exceptionalPerturbation_south_coordinates ε v.1)

theorem exceptionalTranslation_north (ε : ℝ) (v : ℂ × ℂ) :
    exceptionalTranslation ε (northBlowupFrom v) = northBlowupFrom (v.1, v.2 + northSectionFiber ε v.1) := by
  have h := northBlowupFrom_to (exceptionalTranslation ε (northBlowupFrom v)) (northSphere_height_ne_neg_one v.1)
  rw [exceptionalTranslation_north_coordinates] at h
  exact h.symm

theorem exceptionalTranslation_south (ε : ℝ) (v : ℂ × ℂ) :
    exceptionalTranslation ε (southBlowupFrom v) = southBlowupFrom (v.1, v.2 + southSectionFiber ε v.1) := by
  have h := southBlowupFrom_to (exceptionalTranslation ε (southBlowupFrom v)) (southSphere_height_ne_one v.1)
  rw [exceptionalTranslation_south_coordinates] at h
  exact h.symm

theorem exceptionalTranslation_smooth (ε : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (exceptionalTranslation ε) := by
  intro x
  rcases localBlowupCharts_cover x with hx | hx
  · have hc := contMDiffAt_of_mem_maximalAtlas northBlowupChart_mem_maximalAtlas hx
    have hp : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun v : ℂ × ℂ => northBlowupFrom (v.1, v.2 + northSectionFiber ε v.1)) :=
      northBlowupFrom_smooth.comp (contDiff_fst.prodMk
        (contDiff_snd.add ((northSectionFiber_smooth ε).comp contDiff_fst))).contMDiff
    apply ((hp (northBlowupTo x)).comp x hc).congr_of_eventuallyEq
    filter_upwards [northBlowupChart.open_source.mem_nhds hx] with y hy
    exact (congrArg (exceptionalTranslation ε) (northBlowupFrom_to y hy)).symm.trans
      (exceptionalTranslation_north ε (northBlowupTo y))
  · have hc := contMDiffAt_of_mem_maximalAtlas southBlowupChart_mem_maximalAtlas hx
    have hp : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun v : ℂ × ℂ => southBlowupFrom (v.1, v.2 + southSectionFiber ε v.1)) :=
      southBlowupFrom_smooth.comp (contDiff_fst.prodMk
        (contDiff_snd.add ((southSectionFiber_smooth ε).comp contDiff_fst))).contMDiff
    apply ((hp (southBlowupTo x)).comp x hc).congr_of_eventuallyEq
    filter_upwards [southBlowupChart.open_source.mem_nhds hx] with y hy
    exact (congrArg (exceptionalTranslation ε) (southBlowupFrom_to y hy)).symm.trans
      (exceptionalTranslation_south ε (southBlowupTo y))

/-- The inverse is actual translation by -ε, and both directions are proved smooth. -/
def exceptionalTranslationDiffeomorph (ε : ℝ) :
    Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) LocalBlowup LocalBlowup ∞ where
  toEquiv :=
    { toFun := exceptionalTranslation ε
      invFun := exceptionalTranslation (-ε)
      left_inv := exceptionalTranslation_inverse ε
      right_inv := fun x => by simpa only [neg_neg] using exceptionalTranslation_inverse (-ε) x }
  contMDiff_toFun := exceptionalTranslation_smooth ε
  contMDiff_invFun := exceptionalTranslation_smooth (-ε)

@[simp] theorem exceptionalTranslation_zero_section (ε : ℝ) (s : BlowupSphere) :
    exceptionalTranslation ε (exceptionalPoint s) = exceptionalPerturbation ε s := by
  apply Subtype.ext
  apply Prod.ext
  · change 0 + ε • exceptionalProjectorSection s = _
    exact zero_add _
  · rfl

/-- A genuine smooth embedding of the perturbed sphere, via an actual ambient diffeomorphism. -/
theorem exceptionalPerturbation_isSmoothEmbedding (ε : ℝ) :
    IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (exceptionalPerturbation ε) := by
  refine ⟨?_, (exceptionalPerturbation_isClosedEmbedding ε).isEmbedding⟩
  have h := exceptionalPoint_isImmersion.comp_diffeomorph (exceptionalTranslationDiffeomorph ε)
  apply h.congr
  funext s
  exact exceptionalTranslation_zero_section ε s

end KnotHolonomy.Dots.Development.ImmersedCobordism
