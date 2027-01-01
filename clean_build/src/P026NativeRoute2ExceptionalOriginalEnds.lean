import P026NativeRoute2ActualExceptional

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDReference
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261025.NativeOriginalEndMetricCutoff
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeAmbientSection
open KnotHolonomy.ContractRevision20261026.NativeActualFramedEndProjectors

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- A single globally smooth section of the literal original ambient bundle,
nonzero on every exceptional sphere and preserving the exact original first
frame vector on both original closed ends (including their zero-clock seams). -/
theorem exists_nonzero_on_actualExceptionalSpheres_originalEnds
    (E : FramedSU2Bundle.{u} d G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∃ s : (x : Completion.Ambient d) → E.AmbientFiber x,
      SmoothAmbientSection E s ∧
      (∀ x ∈ originalClosedEnd d true, s x = actualFrameFirstVector E.bundle E.outer x) ∧
      (∀ x ∈ originalClosedEnd d false, s x = actualFrameFirstVector E.bundle E.inner x) ∧
      (∀ x ∈ originalClosedEnd d true ∪ originalClosedEnd d false, s x ≠ 0) ∧
      ∀ y : ActualDoublePoint d, ∀ q : BlowupSphere,
        s (Completion.ambientCore d (globalExceptionalMap d y q)) ≠ 0 := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI : ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.bundle.Fiber) :=
    FiberBundle.chartedSpace
  obtain ⟨s, hs, hso, hsi⟩ := exists_actualAmbientSection_originalEnds G E
  let D : Set (Completion.Ambient d) := originalClosedEnd d true ∪ originalClosedEnd d false
  have hD : IsClosed D := (originalClosedEnd_isClosed d true).union
    (originalClosedEnd_isClosed d false)
  have hnzD : ∀ x ∈ D, s x ≠ 0 := by
    intro x hx
    rcases hx with hx | hx
    · rw [hso x hx]
      apply actualFrameFirstVector_ne_zero E.bundle E.outer
      rw [originalClosedEnd_eq_range] at hx
      obtain ⟨p, rfl⟩ := hx
      exact E.outer_end ⟨p, rfl⟩
    · rw [hsi x hx]
      apply actualFrameFirstVector_ne_zero E.bundle E.inner
      rw [originalClosedEnd_eq_range] at hx
      obtain ⟨p, rfl⟩ := hx
      exact E.inner_end ⟨p, rfl⟩
  obtain ⟨s', hs', heq, hex⟩ :=
    exists_nonzero_on_actualExceptionalSpheres G E.bundle s hs D hD hnzD
  refine ⟨s', hs', ?_, ?_, ?_, hex⟩
  · intro x hx
    exact (heq x (Or.inl hx)).trans (hso x hx)
  · intro x hx
    exact (heq x (Or.inr hx)).trans (hsi x hx)
  · intro x hx
    rw [heq x hx]
    exact hnzD x hx

#print axioms exists_nonzero_on_actualExceptionalSpheres_originalEnds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
