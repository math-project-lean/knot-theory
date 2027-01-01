import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualChartPairTransition
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Original signed chart law + the two actual chart calibration determinants
force positivity of the recalibrated ACTUAL overlap. The proof identifies the
transition on an open germ before taking the Fréchet derivative. -/
theorem form_calibrated_overlap_positive
    (e f c d : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (_hf : p ∈ f.source) (hc : p ∈ c.source) (_hd : p ∈ d.source)
    (u v : E → E) (hu : ∀ q, c q = u (e q)) (hv : ∀ q, d q = v (f q))
    (du : DifferentiableAt ℝ u (e p)) (dv : DifferentiableAt ℝ v (f p))
    (de : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (dc : DifferentiableAt ℝ (actualRelativeChartOverlap c d) (c p))
    (α β : ℝ)
    (a : 0 < (fderiv ℝ u (e p)).det * α) (b : 0 < (fderiv ℝ v (f p)).det * β)
    (o : α = β * (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).det) :
    0 < (fderiv ℝ (actualRelativeChartOverlap c d) (c p)).det := by
  let L := actualRelativeChartOverlap e f
  let M := actualRelativeChartOverlap c d
  have l0 : L (e p) = f p := congrArg f (e.left_inv he)
  have psrc : e p ∈ e.target ∩ e.symm ⁻¹' c.source :=
    ⟨e.map_source he,by change e.symm (e p) ∈ c.source; rwa [e.left_inv he]⟩
  have openG : IsOpen (e.target ∩ e.symm ⁻¹' c.source) :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target c.open_source
  have eg : (fun x => M (u x)) =ᶠ[𝓝 (e p)] (fun x => v (L x)) := by
    filter_upwards [openG.mem_nhds psrc] with x hx
    have a1 : u x = c (e.symm x) := by
      rw [hu,e.right_inv hx.1]
    rw [a1]
    change d (c.symm (c (e.symm x))) = v (f (e.symm x))
    rw [c.left_inv hx.2,hv]
  have hL : HasFDerivAt L (fderiv ℝ L (e p)) (e p) := de.hasFDerivAt
  have hM : HasFDerivAt M (fderiv ℝ M (c p)) (u (e p)) := (hu p) ▸ dc.hasFDerivAt
  have hV : HasFDerivAt v (fderiv ℝ v (f p)) (L (e p)) := l0.symm ▸ dv.hasFDerivAt
  have h1 := (hM.comp (e p) du.hasFDerivAt).congr_of_eventuallyEq eg.symm
  have h2 := hV.comp (e p) hL
  have lin := h1.unique h2
  have detEq := congrArg ContinuousLinearMap.det lin
  change LinearMap.det ((fderiv ℝ M (c p)).toLinearMap.comp (fderiv ℝ u (e p)).toLinearMap) =
    LinearMap.det ((fderiv ℝ v (f p)).toLinearMap.comp (fderiv ℝ L (e p)).toLinearMap) at detEq
  rw [LinearMap.det_comp,LinearMap.det_comp] at detEq
  let A := (fderiv ℝ u (e p)).det
  let B := (fderiv ℝ v (f p)).det
  let C := (fderiv ℝ L (e p)).det
  let D := (fderiv ℝ M (c p)).det
  change D * A = B * C at detEq
  change α = β * C at o
  have cn : C ≠ 0 := by
    intro h;rw [o,h,mul_zero,mul_zero] at a;exact (lt_irrefl _ a)
  have hpos := mul_pos b (sq_pos_of_ne_zero cn)
  change 0 < (B*β)*C^2 at hpos
  have zz : D*(A*α) = (B*β)*C^2 := by rw [o];linear_combination (β*C)*detEq
  rw [←zz] at hpos
  exact pos_of_mul_pos_left hpos (le_of_lt a)
#print axioms form_calibrated_overlap_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
