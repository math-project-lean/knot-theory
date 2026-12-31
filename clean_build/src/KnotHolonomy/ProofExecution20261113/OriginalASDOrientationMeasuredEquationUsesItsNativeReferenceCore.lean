import KnotHolonomy.ProofExecution20261113.OriginalASDCoreGraphEqualsItsSameWeakPhysicalEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDOrientationSignGivesItsNativeSelfDualProjection

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped Topology ContDiff Manifold BigOperators ENNReal Pointwise
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

set_option autoImplicit false
set_option linter.unusedVariables false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrientationMeasuredEquationUsesItsNativeReferenceCore

universe u

open private alternatingPair from
  KnotHolonomy.ProofExecution20261113.OriginalASDCoreGraphEqualsItsSameWeakPhysicalEquation

/-- The increment of each actual connection-core row has the exact affine Cartan action at
the given reference curvature. The diagonal identity packages the increment as a two-form. -/
private theorem core_row_at_actual_reference :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let m := S.order;
  let TForm := ASDClosedGraph.TwoForm E;
  let Core1 := ASDClosedGraph.ConnectionCore E J S.atlas g μ S.reference Dref m;
  let T := TangentSpace (𝓡 4) (M := P);
  ∀ (Fref : TForm), ASDClosedGraph.CurvatureRepresents E Aref Fref →
  ∀ a : Core1, ∃ Fa : TForm,
    ASDClosedGraph.CurvatureRepresents E
      (ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) a) Fa ∧
    ∀ (q : P) (v w : T q) (s : E.Fiber q),
      let aa := a.val.val q;
      let da := CovariantSobolev.jetAt ad g Dref.val a.val.val 1 q;
      ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![v,w]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (da ![v,w] - da ![w,v]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (aa ![v])
        (ASDAdjoint.AdjointFiber.toEnd _ (aa ![w]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (aa ![w])
        (ASDAdjoint.AdjointFiber.toEnd _ (aa ![v]) s) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hGeom m TForm Core1 T Fref hRef a
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref
  have hX (p k : ℕ) : (X p k : Set (ASDDomains.JetSpace μ p k)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref p k
  let aCore := ASDDomains.ofCore E J S.atlas g μ Aref Dref 1 (m-1) a
  let x : X 1 (m-1) := ⟨aCore.val, by
    rw [show aCore.val ∈ X 1 (m-1) ↔ aCore.val ∈ (X 1 (m-1) : Set _) from Iff.rfl, hX]
    exact aCore.property⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hIncCore, _⟩ :=
    OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment
      S hGeom X hX
  obtain ⟨c, _, hC⟩ := hIncCore a x rfl
  obtain ⟨Fstandard, _, hUnique, hCartan⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action
      S
  have hSame : Fref = Fstandard := hUnique Fref hRef
  rw [← hSame] at hCartan
  have hDiag (q : P) (v : T q) : c.val.val q ![v,v] = 0 := by
    rw [hC q v v]
    simp only [sub_self, zero_add]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    change ASDAdjoint.AdjointFiber.toEnd _
      (originalAdjointCommutator (E.Fiber q) (a.val.val q ![v]) (a.val.val q ![v])) s = 0
    rw [original_adjoint_commutator_toEnd_apply, sub_self]
  let Fa : TForm := fun q => Fref q + alternatingPair (c.val.val q) (hDiag q)
  have hExact (q : P) (v w : T q) (s : E.Fiber q) :
      let aa := a.val.val q
      let da := CovariantSobolev.jetAt ad g Dref.val a.val.val 1 q
      ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![v,w]) s =
        ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (da ![v,w] - da ![w,v]) s +
        ASDAdjoint.AdjointFiber.toEnd _ (aa ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (aa ![w]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (aa ![w])
          (ASDAdjoint.AdjointFiber.toEnd _ (aa ![v]) s) := by
    let da := CovariantSobolev.jetAt ad g Dref.val a.val.val 1 q
    have hRow : c.val.val q ![v,w] = da ![v,w] - da ![w,v] +
        originalAdjointCommutator (E.Fiber q) (a.val.val q ![v]) (a.val.val q ![w]) :=
      hC q v w
    have hEndAdd (r t : ASDAdjoint.Fiber E q) :
        ASDAdjoint.AdjointFiber.toEnd _ (r+t) s =
          ASDAdjoint.AdjointFiber.toEnd _ r s + ASDAdjoint.AdjointFiber.toEnd _ t s := rfl
    change ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + c.val.val q ![v,w]) s = _
    rw [hRow, hEndAdd, hEndAdd, original_adjoint_commutator_toEnd_apply]
    abel
  refine ⟨Fa, ?_, hExact⟩
  intro V W s hV hW hs q
  have hConn : ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) a =
      ASDAdjoint.addToConnection E Aref a.val.val := by
    change ASDAdjoint.addToConnection E Aref (fun q => (1 : ℝ) • a.val.val q) = _
    simp only [one_smul]
  rw [hConn, hCartan a.val.val a.val.property.1 V W s hV hW hs q]
  exact (hExact q (V q) (W q) (s q)).symm

/-- The measured orientation sign and the actual reference core give the original
closed nonlinear graph, its native core action, and the matching weak ASD equation. -/
theorem the_orientation_measured_native_reference_core_gives_its_original_pde_agreement :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  0 < ν → S.GeometryConditions → S.BoundaryIsFlat →
  AEMeasurable (fun q : P =>
    if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then (1 : ℝ) else -1) μ →
  let m := S.order;
  let Y := ASDClosedGraph.EquationSpace E J S.atlas g μ S.reference Dref m;
  let Core1 := ASDClosedGraph.ConnectionCore E J S.atlas g μ S.reference Dref m;
  let Core2 := ASDClosedGraph.EquationCore E J S.atlas g μ S.reference Dref m;
  let inj1 := ASDDomains.ofCore E J S.atlas g μ Aref Dref 1 (m-1);
  let inj2 := ASDDomains.ofCore E J S.atlas g μ Aref Dref 2 (m-2);
  let TForm := ASDClosedGraph.TwoForm E;
  let readSelfDual := fun (F : TForm) (q : P) =>
    (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap;
  let Phys := fun (y : Y) (F : TForm) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 2 (m-2) (fun _ => 1) y (readSelfDual F);
  ∀ (Fref : TForm) (bref : Core2),
    ASDClosedGraph.CurvatureRepresents E Aref Fref →
    (∀ q, bref.val.val q = readSelfDual Fref q) →
  ∃ Φ : S.Configuration → Y,
    Continuous Φ ∧
    (∀ (x : S.Configuration) (y : Y),
      (x,y) ∈ ASDClosedGraph.OriginalNonlinearGraph E J S.atlas g μ S.reference Dref m ↔ Φ x = y) ∧
    (∀ a : Core1, ∃ (b : Core2) (F : ASDClosedGraph.TwoForm E),
      Φ (inj1 a) = inj2 b ∧
      ASDClosedGraph.CurvatureRepresents E
        (ASDClosedGraph.coreConnection E J S.atlas g μ S.reference Dref m (fun _ => 1) a) F ∧
      ∀ q : P, b.val.val q = (ASDClosedGraph.selfDualPart E g F q).toContinuousMultilinearMap) ∧
    (∀ x : S.Configuration, ∃ F : TForm,
      ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref m x F ∧ Phys (Φ x) F) ∧
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference Dref m (fun _ => 1) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hν hGeom hFlat hOrientation m Y Core1 Core2 inj1 inj2 TForm
    readSelfDual Phys Fref bref hRef hBref
  let X := AdjointCoreSubspace.sobolevSubmodule E J S.atlas g μ Aref Dref
  have hX : (X 2 (m-2) : Set (ASDDomains.JetSpace μ 2 (m-2))) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 2 (m-2) :=
    AdjointCoreSubspace.sobolevSubmodule_carrier E J S.atlas g μ Aref Dref 2 (m-2)
  obtain ⟨proj, _, hProjCore, hProjPhys⟩ :=
    OriginalASDOrientationSignGivesItsNativeSelfDualProjection.the_orientation_sign_gives_the_same_bounded_native_selfdual_projection
      S hν hGeom hOrientation (X 2 (m-2)) hX
  exact OriginalASDCoreGraphEqualsItsSameWeakPhysicalEquation.the_same_original_affine_quadratic_curvature_gives_its_closed_graph_and_weak_equation
    S hν hGeom hFlat Fref bref hRef hBref (core_row_at_actual_reference S hGeom Fref hRef)
    proj hProjCore hProjPhys

#print axioms the_orientation_measured_native_reference_core_gives_its_original_pde_agreement

end KnotHolonomy.ProofExecution20261113.OriginalASDOrientationMeasuredEquationUsesItsNativeReferenceCore
