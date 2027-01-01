import I07ConstructedFrameRegularity

/-! Full smoothness of the same inverse target frame from the explicit
ambient readout and the original smooth Hodge projection and density. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConstructedInverseSmoothness
open I07I06FibreMaps NativeChartLocalization I07SameTargetFrameInverse

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
  (D : I06Data A V B H g)

theorem projectedFrozen_contDiffAt (i : A.Chart) (x₀ : A.domain i) :
    ContDiffAt ℝ ∞ (projectedFrozen D i x₀) x₀ := by
  apply (columnEquiv (D.targetDimension i)).comp_contDiffAt_iff.mp
  apply contDiffAt_pi.mpr
  intro j
  have hp : ContDiffAt ℝ ∞ (I06956.positiveProjection H i) x₀ :=
    (I06956.positiveProjection_smooth H i).contDiffAt
      ((A.domain_open i).mem_nhds x₀.property)
  exact contDiffAt_const.prodMk (hp.clm_apply contDiffAt_const)

theorem readout_contDiffAt_of_ambient
    (i : A.Chart) (x₀ : A.domain i)
    (R : A.Model → RawTarget (V := V) i →L[ℝ] TargetCoordinates D i)
    (hR : ContDiffAt ℝ ∞ R x₀)
    (hframe : ∀ (y : A.domain i) (v : genuineTargetFibre H g B i y),
      D.targetFrame i y v = R y (forgetTarget (H := H) (g := g) (B := B) i y v)) :
    ContDiffAt ℝ ∞ (readout D i x₀) x₀ := by
  have hs : ContDiffAt ℝ ∞
      (fun y => (R y).comp (projectedFrozen D i x₀ y)) x₀ :=
    hR.clm_comp (projectedFrozen_contDiffAt D i x₀)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(A.domain_open i).mem_nhds x₀.property] with y hy
  rw [show readout D i x₀ y = readoutAt D i x₀ ⟨y, hy⟩ from
    readout_on_chart D i x₀ ⟨y, hy⟩]
  apply ContinuousLinearMap.ext
  intro v
  change D.targetFrame i ⟨y, hy⟩ (projectedTarget D i x₀ ⟨y, hy⟩ v) =
    R y (projectedFrozen D i x₀ y v)
  rw [hframe]
  rfl

theorem targetInverse_contDiffAt_of_ambient
    (i : A.Chart) (x₀ : A.domain i)
    (R : A.Model → RawTarget (V := V) i →L[ℝ] TargetCoordinates D i)
    (hR : ContDiffAt ℝ ∞ R x₀)
    (hframe : ∀ (y : A.domain i) (v : genuineTargetFibre H g B i y),
      D.targetFrame i y v = R y (forgetTarget (H := H) (g := g) (B := B) i y v)) :
    ContDiffAt ℝ ∞ (targetInverse D i) x₀ := by
  let : IsBoundedSMul ℝ (TargetCoordinates D i →L[ℝ] RawTarget (V := V) i) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := TargetCoordinates D i →L[ℝ] RawTarget (V := V) i)
  have hm := readout_contDiffAt_of_ambient D i x₀ R hR hframe
  have hu₀ : IsUnit (readout D i x₀ x₀) := by
    rw [readout_base]
    exact isUnit_one
  have hnear : ∀ᶠ y in 𝓝 (x₀ : A.Model), IsUnit (readout D i x₀ y) :=
    hm.continuousAt.eventually (Units.isOpen.mem_nhds hu₀)
  have hρ : ContDiffAt ℝ ∞ (I06.density D i) x₀ :=
    (I06956.metricDensity_smooth g i).contDiffAt
      ((A.domain_open i).mem_nhds x₀.property)
  have hρpos : 0 < I06.density D i x₀ :=
    I06956.metricDensity_positive g i x₀ x₀.property
  have hρinv : ContDiffAt ℝ ∞
      (fun y => (Real.sqrt (I06.density D i y))⁻¹) x₀ :=
    (hρ.sqrt (ne_of_gt hρpos)).inv (ne_of_gt (Real.sqrt_pos.mpr hρpos))
  have hinv : ContDiffAt ℝ ∞ Ring.inverse (readout D i x₀ x₀) := by
    rw [readout_base]
    exact contDiffAt_ringInverse ℝ (1 : (TargetCoordinates D i →L[ℝ] TargetCoordinates D i)ˣ)
  have hr : ContDiffAt ℝ ∞ (reconstructedInverse D i x₀) x₀ :=
    hρinv.smul ((projectedFrozen_contDiffAt D i x₀).clm_comp (hinv.comp (x₀ : A.Model) hm))
  apply hr.congr_of_eventuallyEq
  filter_upwards [(A.domain_open i).mem_nhds x₀.property, hnear] with y hy hu
  exact targetInverse_reconstruct_on_chart D i x₀ ⟨y,hy⟩ hu

theorem targetInverse_contDiffOn_of_fixed_readout
    (i : A.Chart)
    (R : RawTarget (V := V) i →L[ℝ] TargetCoordinates D i)
    (hframe : ∀ (y : A.domain i) (v : genuineTargetFibre H g B i y),
      D.targetFrame i y v = R (forgetTarget (H := H) (g := g) (B := B) i y v)) :
    ContDiffOn ℝ ∞ (targetInverse D i) (A.domain i) := by
  intro x hx
  exact (targetInverse_contDiffAt_of_ambient D i ⟨x,hx⟩ (fun _ => R)
    contDiffAt_const hframe).contDiffWithinAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConstructedInverseSmoothness
