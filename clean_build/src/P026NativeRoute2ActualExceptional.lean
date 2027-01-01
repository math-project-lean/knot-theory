import P026NativeRoute2ExceptionalNonzero

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
/-- A genuine smooth section of the supplied original ambient SU2 bundle,
nonzero on every literal exceptional sphere, with prescribed original closed
nonzero data preserved pointwise. -/
theorem exists_nonzero_on_actualExceptionalSpheres :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (B : NativeSU2Bundle.{u} (Completion.Ambient d)),
    letI := B.totalTopology
    letI := B.fiberBundle
    letI := B.realVectorBundle
    letI := B.smoothVectorBundle
    letI : ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model B.Fiber) :=
      FiberBundle.chartedSpace
    ∀ (s : (x : Completion.Ambient d) → B.Fiber x)
    (hs : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, s x⟩ : TotalSpace SU2Model B.Fiber)))
    (D : Set (Completion.Ambient d)) (hD : IsClosed D)
    (hsD : ∀ x ∈ D, s x ≠ 0),
    ∃ s' : (x : Completion.Ambient d) → B.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, s' x⟩ : TotalSpace SU2Model B.Fiber)) ∧
      (∀ x ∈ D, s' x = s x) ∧
      ∀ y : ActualDoublePoint d, ∀ q : BlowupSphere,
        s' (Completion.ambientCore d (globalExceptionalMap d y q)) ≠ 0 := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) _
  intro B
  letI := B.totalTopology
  letI := B.fiberBundle
  letI := B.realVectorBundle
  letI := B.smoothVectorBundle
  letI : ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model B.Fiber) :=
    FiberBundle.chartedSpace
  intro s hs D hD hsD
  letI : Fintype (ActualDoublePoint d) := Fintype.ofFinite _
  exact exists_nonzero_on_blowupSphere_images B
    (fun y q => Completion.ambientCore d (globalExceptionalMap d y q))
    (fun y => G.ambientCore_smooth.comp (globalExceptionalMap_smooth d y)) s hs D hD hsD

#print axioms exists_nonzero_on_actualExceptionalSpheres
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026NativeRoute2
end
