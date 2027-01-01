import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarHalfspaceSign
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarLocalInverse
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The actual local inverse restricts BOTH ways to the positive halfspace.
This is proved by strict normal-sign readback, not by arbitrary restriction
of a local homeomorphism that might cross the native boundary. -/
theorem collarCoordinateFlow4_positiveLocalInverse
    (v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    {K : NNReal} (hv : LipschitzWith K v) (hv1 : ContDiff ℝ 1 v)
    (q : EuclideanSpace ℝ (Fin 4)) (hq : q.ofLp 0 = 0)
    (hw : 0 < (v q).ofLp 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) = collarCoordinateFlow4 v hv ∧
      q ∈ e.source ∧ q ∈ e.target ∧
      (∀ z ∈ e.source, (0 ≤ (e z).ofLp 0 ↔ 0 ≤ z.ofLp 0) ∧
        ((e z).ofLp 0 = 0 ↔ z.ofLp 0 = 0)) ∧
      (∀ z ∈ e.target, (0 ≤ (e.symm z).ofLp 0 ↔ 0 ≤ z.ofLp 0) ∧
        ((e.symm z).ofLp 0 = 0 ↔ z.ofLp 0 = 0)) := by
  obtain ⟨H,hH,hqH,hqt⟩ := collarCoordinateFlow4_localHomeomorph v hv hv1 q hq hw.ne'
  obtain ⟨U,hU,hqU,hsign⟩ := collarCoordinateFlow4_halfspace_sign v hv hv1 q hq hw
  let e := H.restr U
  have he : (e : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      collarCoordinateFlow4 v hv := hH
  have hsource : q ∈ e.source := by
    rw [H.restr_source,hU.interior_eq]
    exact ⟨hqH,hqU⟩
  have hP : normalProjection4 q = 0 := by
    change q.ofLp 0 • normalUnit4 = 0
    rw [hq,zero_smul]
  have hfix : e q = q := by
    rw [he]
    simp only [collarCoordinateFlow4,hP,hq,sub_zero,ODE.globalSolution_zero]
  have htarget : q ∈ e.target := by
    rw [←hfix]
    exact e.map_source hsource
  have hf : ∀ z ∈ e.source, (0 ≤ (e z).ofLp 0 ↔ 0 ≤ z.ofLp 0) ∧
      ((e z).ofLp 0 = 0 ↔ z.ofLp 0 = 0) := by
    intro z hz
    rw [H.restr_source,hU.interior_eq] at hz
    rw [he]
    exact hsign z hz.2
  refine ⟨e,he,hsource,htarget,hf,?_⟩
  intro z hz
  have h := hf (e.symm z) (e.map_target hz)
  rw [e.right_inv hz] at h
  exact ⟨h.1.symm,h.2.symm⟩

#print axioms collarCoordinateFlow4_positiveLocalInverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
