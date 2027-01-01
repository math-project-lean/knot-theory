import KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
import KnotHolonomy.ContractRevision20261020.NativeOriginalSolutionCurvature

namespace Knot036.ReferenceFields

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType

set_option autoImplicit false
set_option maxRecDepth 8192

universe u

set_option linter.unusedVariables false in
/-- The represented reference curvature carried by an original solution.
The parameters match the original solution interface. -/
abbrev OriginalSolution {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
    {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ) : Type u :=
  {F : ASDClosedGraph.TwoForm E // ASDClosedGraph.CurvatureRepresents E Aref.val.val F}

abbrev Solution {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) : Type u :=
  OriginalSolution S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint S.order

section ReferenceCurvature

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)

def referenceCurvature (u : OriginalSolution E J atlas g μ Aref Dref m) :
    ASDClosedGraph.TwoForm E :=
  u.val

theorem referenceCurvature_represents (u : OriginalSolution E J atlas g μ Aref Dref m) :
    ASDClosedGraph.CurvatureRepresents E Aref.val.val
      (referenceCurvature E J atlas g μ Aref Dref m u) :=
  u.property

theorem referenceCurvature_independent_solution
    (u v : OriginalSolution E J atlas g μ Aref Dref m) :
    referenceCurvature E J atlas g μ Aref Dref m u =
      referenceCurvature E J atlas g μ Aref Dref m v :=
  KnotHolonomy.ContractRevision20261020.NativeCurvatureUniqueness.curvatureRepresents_unique
    E Aref.val.val _ _ u.property v.property

end ReferenceCurvature

/-- Extract the existing reference curvature of the actual E21 solution. -/
noncomputable def ofActual {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) : Solution S :=
  ⟨KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature.referenceCurvature S a,
    KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature.referenceCurvature_represents S a⟩

theorem referenceCurvature_ofActual {K : Representative} {d : ImmersedDisk K}
    {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference
      S.nativeAdjoint S.order (ofActual S a) =
      KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature.referenceCurvature S a :=
  rfl

end Knot036.ReferenceFields
