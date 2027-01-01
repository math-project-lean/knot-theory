import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReference
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndChart

/-! Same current original S: genuine global smooth rank-two test sections with
a prescribed constant ORIGINAL end coefficient germ. The old unavailable
NativeEndAdjointConnection is not assumed/imported; its elementary bump argument
is matched directly to the current original framed bundle. No solution, rate,
completed flat frame or new SOURCE input is chosen. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameTests
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndParameterGeometry PositiveWeightSupply NativeCurvatureUniqueness
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actual_globalEndFrameConstant (side : Bool)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) (v : SU2Model) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ s : OriginalSection S.bundle, SmoothOriginalSection S.bundle s ∧
      ∀ᶠ x in 𝓝 q, ASDReference.endCoefficient S.bundle side x (s x) = v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := originalSmoothBundle S.bundle
  letI := endTrivialization_memAtlas S.bundle side
  let e := endTrivialization S.bundle side
  have hlocal : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun x => (⟨x,e.symm x v⟩ : TotalSpace SU2Model S.bundle.Fiber)) e.baseSet := by
    intro x hx
    rw [e.contMDiffWithinAt_section _ hx]
    have hc : ContMDiffWithinAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞
        (fun _ : ASDGeometry.Complement S.completion => v) e.baseSet x :=
      contMDiffWithinAt_const
    apply hc.congr
    · intro y hy
      exact congrArg (fun t : ASDGeometry.Complement S.completion × SU2Model => t.2)
        (e.apply_mk_symm hy v)
    · exact congrArg (fun t : ASDGeometry.Complement S.completion × SU2Model => t.2)
        (e.apply_mk_symm hx v)
  obtain ⟨psi,_,hpsi⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
      (e.open_baseSet.mem_nhds (endOpen_mem_endTrivialization S.bundle side q hq))
  let s : OriginalSection S.bundle :=
    (psi : ASDGeometry.Complement S.completion → ℝ) • (fun x => e.symm x v)
  have hs : SmoothOriginalSection S.bundle s :=
    ContMDiffOn.smul_section_of_tsupport psi.contMDiff.contMDiffOn e.open_baseSet hpsi hlocal
  have heq : ∀ᶠ x in 𝓝 q, s x = e.symm x v := by
    filter_upwards [psi.eventuallyEq_one] with x hx
    simp only [s,Pi.smul_apply',hx,Pi.one_apply,one_smul]
  refine ⟨s,hs,?_⟩
  filter_upwards [heq,e.open_baseSet.mem_nhds
    (endOpen_mem_endTrivialization S.bundle side q hq)] with x hx hxbase
  rw [hx,← endTrivialization_apply S.bundle side x (e.symm x v)]
  exact congrArg (fun t : ASDGeometry.Complement S.completion × SU2Model => t.2)
    (e.apply_mk_symm hxbase v)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameTests
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndFrameTests.actual_globalEndFrameConstant
