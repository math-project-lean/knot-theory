import KnotHolonomy.FullContracts20261013.ASDSetup
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A local smooth section of the original adjoint bundle has an original
global smooth representative of the same germ. The representative is obtained
from the supplied smooth bundle, a closed neighborhood, and the stock smooth
partition of unity. No extension or connection-regularity hypothesis is added.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- Preserve the actual germ, rather than only the value, of a local smooth
section in the original adjoint bundle. -/
theorem exists_originalRegularSmoothSection_germ
    (σ : ASDAdjoint.Section S.bundle)
    (U : Set (ASDGeometry.Complement S.completion)) (hU : IsOpen U)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ U)
    (hσ : letI := S.completion.ambientCharts
      letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
        (fun y => (⟨y, σ y⟩ : TotalSpace ASDAdjoint.AdjointModel
          (ASDAdjoint.Fiber S.bundle))) U) :
    ∃ T : ASDAdjoint.Section S.bundle,
      ASDAdjoint.SmoothSection S.bundle S.adjoint T ∧ ∀ᶠ y in 𝓝 q, T y = σ y := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : LocallyCompactSpace (ASDGeometry.Complement S.completion) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement S.completion)
  classical
  obtain ⟨C, hCq, hCclosed, hCU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hq)
  let t : ∀ y : ASDGeometry.Complement S.completion, Set (ASDAdjoint.Fiber S.bundle y) :=
    fun y => if y ∈ C then {σ y} else univ
  have ht (y : ASDGeometry.Complement S.completion) : Convex ℝ (t y) := by
    dsimp [t]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
  have hloc : ∀ x : ASDGeometry.Complement S.completion,
      ∃ V ∈ 𝓝 x, ∃ T : ASDAdjoint.Section S.bundle,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
          (fun y => (⟨y, T y⟩ : TotalSpace ASDAdjoint.AdjointModel
            (ASDAdjoint.Fiber S.bundle))) V ∧
        ∀ y ∈ V, T y ∈ t y := by
    intro x
    by_cases hx : x ∈ C
    · refine ⟨U, hU.mem_nhds (hCU hx), σ, hσ, ?_⟩
      intro y _
      by_cases hy : y ∈ C <;> simp [t, hy]
    · refine ⟨Cᶜ, hCclosed.isOpen_compl.mem_nhds hx, (fun _ => 0),
        (contMDiff_zeroSection ℝ (ASDAdjoint.Fiber S.bundle)).contMDiffOn, ?_⟩
      intro y hy
      simp only [mem_compl_iff] at hy
      simp [t, hy]
  obtain ⟨T, hT⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 4)
    (F_fiber := ASDAdjoint.AdjointModel) (n := ⊤) (ASDAdjoint.Fiber S.bundle) t ht hloc
  refine ⟨T, T.contMDiff, ?_⟩
  filter_upwards [hCq] with y hy
  simpa [t, hy] using hT y

#print axioms exists_originalRegularSmoothSection_germ

end KnotHolonomy.P002I02
