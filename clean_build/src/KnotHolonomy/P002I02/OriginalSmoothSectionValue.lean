import KnotHolonomy.P002I02.OriginalCoverArrows
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Actual smooth sections realize arbitrary values in the original adjoint
fiber. The construction uses the supplied original smooth vector bundle and
the stock smooth partition-of-unity theorem. Evaluation surjectivity is an
output, not an input assumption. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem exists_originalSmoothSection_value
    (q : ASDGeometry.Complement S.completion) (a : ASDAdjoint.Fiber S.bundle q) :
    ∃ T : ASDAdjoint.Section S.bundle,
      ASDAdjoint.SmoothSection S.bundle S.adjoint T ∧ T q = a := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : LocallyCompactSpace (ASDGeometry.Complement S.completion) :=
    ChartedSpace.locallyCompactSpace (Model 4) (ASDGeometry.Complement S.completion)
  classical
  let t : ∀ y : ASDGeometry.Complement S.completion, Set (ASDAdjoint.Fiber S.bundle y) :=
    fun y => if h : y = q then {h.symm ▸ a} else univ
  have ht (y : ASDGeometry.Complement S.completion) : Convex ℝ (t y) := by
    dsimp [t]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
  have hloc : ∀ x : ASDGeometry.Complement S.completion,
      ∃ U ∈ 𝓝 x, ∃ T : ASDAdjoint.Section S.bundle,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞
          (fun y => (⟨y, T y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) U ∧
        ∀ y ∈ U, T y ∈ t y := by
    intro x
    by_cases hx : x = q
    · subst x
      obtain ⟨U, hU, hs⟩ := FiberBundle.exists_contMDiffOn_extend
        (k := ∞) (𝓡 4) ASDAdjoint.AdjointModel a
      refine ⟨U, hU, FiberBundle.extend ASDAdjoint.AdjointModel a, hs, ?_⟩
      intro y hy
      by_cases h : y = q
      · subst y
        simp [t]
      · simp [t, h]
    · refine ⟨{q}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hx),
        (fun _ => 0), (contMDiff_zeroSection ℝ (ASDAdjoint.Fiber S.bundle)).contMDiffOn, ?_⟩
      intro y hy
      have h : y ≠ q := by simpa using hy
      simp [t, h]
  obtain ⟨T, hT⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 4)
    (F_fiber := ASDAdjoint.AdjointModel) (n := ⊤) (ASDAdjoint.Fiber S.bundle) t ht hloc
  refine ⟨T, T.contMDiff, ?_⟩
  simpa [t] using hT q

/-- Every actual model-fiber value is attained by an original global smooth
adjoint section in this exact original off-axis cover frame. -/
theorem exists_originalSmoothSection_lift_value
    (p : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (a : ASDAdjoint.AdjointModel) :
    ∃ T : ASDAdjoint.Section S.bundle,
      ASDAdjoint.SmoothSection S.bundle S.adjoint T ∧
        ASDAdjoint.localLift S.bundle (S.atlas.charts p) T z.val = a := by
  obtain ⟨T, hT, hvalue⟩ := exists_originalSmoothSection_value S
    (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z)
    (((S.atlas.charts p).fiberIsometry z).symm a)
  refine ⟨T, hT, ?_⟩
  simp [ASDAdjoint.localLift, z.property, hvalue]

#print axioms exists_originalSmoothSection_value
#print axioms exists_originalSmoothSection_lift_value

end KnotHolonomy.P002I02
