import Physical701HistoricalR013
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
def chartSegment (e : OpenPartialHomeomorph M E) (u v : E) (t : ℝ) : M :=
  e.symm (u+t • (v-u))

theorem modelSegment_derivative (u v : E) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ=>u+t • (v-u)) t 1 = v-u := by
  have h : HasDerivAt (fun t : ℝ=>u+t • (v-u)) (v-u) t := by
    simpa using ((hasDerivAt_id t).smul_const (v-u)).const_add u
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ=>u+t • (v-u)) t 1 = v-u
  rw [fderiv_apply_one_eq_deriv]
  exact h.deriv

theorem chartSegment_endpoints (e : OpenPartialHomeomorph M E) (u v : E) :
    chartSegment e u v 0=e.symm u ∧ chartSegment e u v 1=e.symm v := by
  simp [chartSegment]

theorem chartSegment_carrier (e : OpenPartialHomeomorph M E) {C : Set E}
    (cv : Convex ℝ C) (sub : C⊆e.target) {u v : E} (hu : u∈C) (hv : v∈C) :
    MapsTo (chartSegment e u v) (Icc (0:ℝ) 1) e.source := by
  intro t ht
  exact e.map_target (sub (cv.add_smul_sub_mem hu hv ht))

theorem chartSegment_smooth (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target) {C : Set E}
    (cv : Convex ℝ C) (sub : C⊆e.target) {u v : E} (hu : u∈C) (hv : v∈C) :
    ∀ t∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 (chartSegment e u v) t := by
  intro t ht
  have mem := sub (cv.add_smul_sub_mem hu hv ht)
  have si := (hi.contMDiffAt (e.open_target.mem_nhds mem)).of_le (by simp : (1:ℕ∞ω)≤∞)
  have sl : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (fun t : ℝ=>u+t • (v-u)) t :=
    contMDiffAt_const.add (contMDiffAt_id.smul contMDiffAt_const)
  exact si.comp t sl

theorem chartSegment_velocity (e : OpenPartialHomeomorph M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target) {C : Set E}
    (cv : Convex ℝ C) (sub : C⊆e.target) {u v : E} (hu : u∈C) (hv : v∈C)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    mfderiv 𝓘(ℝ,ℝ) I (chartSegment e u v) t 1 =
      mfderiv 𝓘(ℝ,E) I e.symm (u+t • (v-u)) (v-u) := by
  have mem := sub (cv.add_smul_sub_mem hu hv ht)
  have si := (hi.contMDiffAt (e.open_target.mem_nhds mem)).mdifferentiableAt (by simp)
  have sl : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 (fun t : ℝ=>u+t • (v-u)) t :=
    contMDiffAt_const.add (contMDiffAt_id.smul contMDiffAt_const)
  have h := congrArg (fun L=>L 1) (mfderiv_comp t si (sl.mdifferentiableAt (by simp)))
  change mfderiv 𝓘(ℝ,ℝ) I (chartSegment e u v) t 1 = _
  change mfderiv 𝓘(ℝ,ℝ) I (chartSegment e u v) t 1 = mfderiv 𝓘(ℝ,E) I e.symm (u+t • (v-u)) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ=>u+t • (v-u)) t 1) at h
  rw [modelSegment_derivative] at h
  exact h
#print axioms modelSegment_derivative
#print axioms chartSegment_endpoints
#print axioms chartSegment_carrier
#print axioms chartSegment_smooth
#print axioms chartSegment_velocity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
