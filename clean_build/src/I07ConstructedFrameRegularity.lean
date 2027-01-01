import I07SameTargetFrameInverse

/-!
Regularity of the exact I06 frame when that frame is the restriction of an
explicit ambient readout.  The dependent self-dual fibre is handled by its
original smooth Hodge projection; no differentiability of an arbitrary
pointwise equivalence is inferred.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConstructedFrameRegularity
open I07I06FibreMaps NativeChartLocalization I07SameTargetFrameInverse

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
  (D : I06Data A V B H g)

/-- A smooth ambient readout supplies regularity for the very same target
frame obtained by its restriction to the actual self-dual target fibre. -/
theorem readout_differentiableAt_of_ambient
    (i : A.Chart) (x₀ : A.domain i)
    (R : A.Model → RawTarget (V := V) i →L[ℝ] TargetCoordinates D i)
    (hR : DifferentiableAt ℝ R x₀)
    (hframe : ∀ (y : A.domain i) (v : genuineTargetFibre H g B i y),
      D.targetFrame i y v = R y (forgetTarget (H := H) (g := g) (B := B) i y v)) :
    DifferentiableAt ℝ (readout D i x₀) x₀ := by
  have hs : DifferentiableAt ℝ
      (fun y => (R y).comp (projectedFrozen D i x₀ y)) x₀ :=
    hR.clm_comp (projectedFrozen_differentiableAt D i x₀)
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

/-- The finite columns required by CP11 are consequences of the explicit
ambient readout formula, rather than additional frame regularity assumptions. -/
theorem columns_of_ambient
    (i : A.Chart) (x₀ : A.domain i)
    (R : A.Model → RawTarget (V := V) i →L[ℝ] TargetCoordinates D i)
    (hR : DifferentiableAt ℝ R x₀)
    (hframe : ∀ (y : A.domain i) (v : genuineTargetFibre H g B i y),
      D.targetFrame i y v = R y (forgetTarget (H := H) (g := g) (B := B) i y v))
    (j : Fin (D.targetDimension i)) :
    DifferentiableAt ℝ
      (fun y => readout D i x₀ y (coordinateVector (D.targetDimension i) j)) x₀ :=
  (readout_differentiableAt_of_ambient D i x₀ R hR hframe).clm_apply
    (differentiableAt_const _)

/-- A fixed ambient coordinate projection is sufficient. -/
theorem columns_of_fixed_readout
    (i : A.Chart) (x₀ : A.domain i)
    (R : RawTarget (V := V) i →L[ℝ] TargetCoordinates D i)
    (hframe : ∀ (y : A.domain i) (v : genuineTargetFibre H g B i y),
      D.targetFrame i y v = R (forgetTarget (H := H) (g := g) (B := B) i y v))
    (j : Fin (D.targetDimension i)) :
    DifferentiableAt ℝ
      (fun y => readout D i x₀ y (coordinateVector (D.targetDimension i) j)) x₀ :=
  columns_of_ambient D i x₀ (fun _ => R) (differentiableAt_const _) hframe j

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07ConstructedFrameRegularity
