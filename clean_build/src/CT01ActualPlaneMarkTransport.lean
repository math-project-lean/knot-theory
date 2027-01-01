import CT01ActualPlaneCubeMark
noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualPlaneMarkTransport
open CT01ActualOrientationChartSeed CT01ActualPlaneCubeMark
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem chartShift_comp (p q c : E) :
    (chartShift q c).comp (chartShift p q) = chartShift p c := by
  unfold chartShift
  rw [←integralRelativeHomologyMap_comp]
  let i : C(E,E) := (Homeomorph.addRight (q-p) : E ≃ₜ E)
  let j : C(E,E) := (Homeomorph.addRight (c-q) : E ≃ₜ E)
  let k : C(E,E) := (Homeomorph.addRight (c-p) : E ≃ₜ E)
  have h : j.comp i = k := by
    apply ContinuousMap.ext
    intro z
    change (z+(q-p))+(c-q) = z+(c-p)
    abel
  have go {f g : C(E,E)} (hf : MapsTo f ({p}:Set E)ᶜ ({c}:Set E)ᶜ)
      (hg : MapsTo g ({p}:Set E)ᶜ ({c}:Set E)ᶜ) (he : f=g) :
      integralRelativeHomologyMap 2 f hf = integralRelativeHomologyMap 2 g hg := by
    subst g
    rfl
  exact go _ _ h

/-- Reading the very same original positive cube at an arbitrary chart center. -/
def positivePlaneCenterMark (c : E) : integralLocalHomology 2 c :=
  chartShift 0 c literalPlaneTwo

theorem positivePlaneCenterMark_normalized (c : E) :
    orientedPlaneClock (chartShift c 0 (positivePlaneCenterMark c)) = 1 := by
  have h := DFunLike.congr_fun (chartShift_comp 0 c 0) literalPlaneTwo
  change chartShift c 0 (positivePlaneCenterMark c) = chartShift 0 0 literalPlaneTwo at h
  rw [h]
  have hh : chartShift (0:E) 0 = LinearMap.id := by
    unfold chartShift
    let f : C(E,E) := (Homeomorph.addRight ((0:E) - 0) : E ≃ₜ E)
    have hf : f = ContinuousMap.id E := by
      apply ContinuousMap.ext
      intro z
      change z + ((0:E) - 0) = z
      simp
    have read (g : C(E,E)) (hg : MapsTo g ({(0:E)}:Set E)ᶜ ({(0:E)}:Set E)ᶜ)
        (h : g = ContinuousMap.id E) :
        integralRelativeHomologyMap 2 g hg = LinearMap.id := by
      subst g
      exact integralRelativeHomologyMap_id 2 _
    exact read f _ hf
  rw [hh]
  exact literal_plane_cube_positive

#print axioms chartShift_comp
#print axioms positivePlaneCenterMark_normalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualPlaneMarkTransport
