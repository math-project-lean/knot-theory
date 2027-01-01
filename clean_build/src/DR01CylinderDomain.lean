import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
The actual source time cylinder has unique derivatives, including its time
endpoints and the manifold boundary.  This does not assert unique derivatives
of a boundary face viewed as a lower-dimensional subset of its ambient space.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Manifold
open scoped Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

/-- A relatively open part of a domain retains density of the domain's
interior.  Only continuity on the domain is required. -/
theorem domain_preimage_open_subset_closure_interior
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Set X} (hR : R ⊆ closure (interior R)) {f : X → Y}
    (hf : ContinuousOn f R) {V : Set Y} (hV : IsOpen V) :
    R ∩ f ⁻¹' V ⊆ closure (interior (R ∩ f ⁻¹' V)) := by
  intro x hx
  have hpre : f ⁻¹' V ∈ nhdsWithin x R :=
    (hf x hx.1).preimage_mem_nhdsWithin (hV.mem_nhds hx.2)
  obtain ⟨u, hu, hxu, husub⟩ := mem_nhdsWithin.mp hpre
  have hsub : u ∩ R ⊆ R ∩ f ⁻¹' V := fun _ hy => ⟨hy.2, husub hy⟩
  apply closure_mono (interior_mono hsub)
  simpa only [interior_inter, hu.interior_eq] using
    hu.inter_closure (show x ∈ u ∩ closure (interior R) from ⟨hxu, hR hx.1⟩)

theorem timeCylinder_subset_closure_interior {M : Type*} [TopologicalSpace M] :
    Icc (0 : ℝ) 1 ×ˢ (univ : Set M) ⊆
      closure (interior (Icc (0 : ℝ) 1 ×ˢ (univ : Set M))) := by
  intro q hq
  simpa only [interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
    closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), closure_univ] using hq

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

theorem timeCylinder_uniqueMDiffOn :
    UniqueMDiffOn (𝓘(ℝ, ℝ).prod I) (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) := by
  exact uniqueDiffOn_Icc_zero_one.uniqueMDiffOn.prod (uniqueMDiffOn_univ (I := I))

theorem timeCylinder_uniqueMDiffWithinAt (q : ℝ × M) (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    UniqueMDiffWithinAt (𝓘(ℝ, ℝ).prod I)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) q :=
  timeCylinder_uniqueMDiffOn I q ⟨hq, mem_univ q.2⟩

theorem timeCylinder_openPart_uniqueMDiffOn {V : Set M} (hV : IsOpen V) :
    UniqueMDiffOn (𝓘(ℝ, ℝ).prod I) (Icc (0 : ℝ) 1 ×ˢ V) :=
  uniqueDiffOn_Icc_zero_one.uniqueMDiffOn.prod (hV.uniqueMDiffOn (I := I))

#print axioms timeCylinder_uniqueMDiffOn
#print axioms timeCylinder_uniqueMDiffWithinAt
#print axioms timeCylinder_openPart_uniqueMDiffOn
#print axioms timeCylinder_subset_closure_interior
#print axioms domain_preimage_open_subset_closure_interior

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
