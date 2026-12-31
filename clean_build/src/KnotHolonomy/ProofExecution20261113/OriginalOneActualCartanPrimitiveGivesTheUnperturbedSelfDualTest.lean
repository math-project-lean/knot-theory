import KnotHolonomy.ProofExecution20261113.OriginalTheActualCartanCurvatureAndItsPositivePartHaveOneUnitAxis
import KnotHolonomy.ProofExecution20261113.OriginalAnySmoothConnectionAndItsParallelDirectionDifferentiateTheScalarPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothInvariantLineGivesTheActualUnitParallelTensor

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators Classical
open scoped Matrix InnerProductSpace
open private operator_difference from KnotHolonomy.ProofExecution20261113.OriginalAnySmoothConnectionAndItsParallelDirectionDifferentiateTheScalarPerturbation
open private parallelPolynomial from KnotHolonomy.ProofExecution20261113.OriginalOneSmoothInvariantLineGivesTheActualUnitParallelTensor

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualCartanPrimitiveGivesTheUnperturbedSelfDualTest

universe u

/-- The real action used in the connection is the action of the same
complex polynomial that defines the unit generator. -/
private theorem actionOfAxis
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (q : ASDGeometry.Complement G) (P : E.Fiber q →L[ℂ] E.Fiber q)
    (j : ASDAdjoint.Fiber E q)
    (hj : ASDAdjoint.AdjointFiber.toEnd _ j =
      Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ (E.Fiber q))) :
    ∀ x : E.Fiber q, ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) j x =
      Complex.I • ((2 : ℂ) • P x - x) := by
  intro x
  change ASDAdjoint.AdjointFiber.toEnd _ j x = _
  rw [hj]
  rfl

/-- Projection commutes with the scalar correction on the real fibre.
Keep the outer real multiple separate from the two complex multiples. -/
private theorem projectionAction
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (q : ASDGeometry.Complement G) (P : E.Fiber q →L[ℂ] E.Fiber q)
    (j : ASDAdjoint.Fiber E q)
    (hj : ASDAdjoint.AdjointFiber.toEnd _ j =
      Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ (E.Fiber q))) :
    let T := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) j
    ∀ (t : ℝ) (x : E.Fiber q), t • T (P x) = P (t • T x) := by
  intro T t x
  have hcomm : T (P x) = P (T x) := by
    have h : ∀ y, T y = Complex.I • ((2 : ℂ) • P y - y) :=
      actionOfAxis E q P j hj
    rw [h, h, map_smul, map_sub, map_smul]
  rw [hcomm]
  exact ((P.restrictScalars ℝ).map_smul t (T x)).symm

/-- Evaluate the actual affine correction on arbitrary sections. This
identity can also be used for a section obtained by differentiating. -/
private theorem affineAction
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (A U : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Q := ASDGeometry.Complement G
    let Tan := TangentSpace (𝓡 4) (M := Q)
    ∀ (j : ∀ q : Q, ASDAdjoint.Fiber E q)
      (w : ∀ p : Q, Tan p →L[ℝ] ℝ)
      (v : ASDAdjoint.CovariantTensor E 1),
      (∀ q X, v q ![X] = w q X • j q) →
      U.val.val = ASDAdjoint.addToConnection E A.val.val v →
      ∀ (s : ASDAdjoint.OriginalSection E) (q : Q) (d : Tan q),
        U.val.val s q d = A.val.val s q d +
          w q d • ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (j q) (s q) := by
  intro Q Tan j w v hvw hU s q d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  have hslot : R (v q ![d]) (s q) = w q d • R (j q) (s q) := by
    rw [hvw, map_smul, _root_.smul_apply]
  have hd : (![d] : Fin 1 → Tan q) = fun _ => d := by
    funext i
    fin_cases i
    rfl
  rw [hd] at hslot
  rw [hU, ASDAdjoint.addToConnection_apply]
  exact congrArg (fun z : E.Fiber q => A.val.val s q d + z) hslot

/-- Antisymmetrization on smooth tests gives a representative for the
corrected curvature with the same sign as the scalar exterior derivative. -/
private theorem scalarCurvature
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G)
    (A U : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let Q := ASDGeometry.Complement G
    let Tan := TangentSpace (𝓡 4) (M := Q)
    ∀ (B : ASDClosedGraph.TwoForm E)
      (j : ∀ q : Q, ASDAdjoint.Fiber E q)
      (w : ∀ p : Q, Tan p →L[ℝ] ℝ)
      (c : ∀ q : Q, Tan q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q : Q => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (j q)
    ASDClosedGraph.CurvatureRepresents E A.val.val B →
    (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
      ASDAdjoint.SmoothOriginalSection E (fun p => T p (s p)) ∧
      ∀ (q : Q) (d : Tan q), A.val.val (fun p => T p (s p)) q d = T q (A.val.val s q d)) →
    (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
    (∀ X Y : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : Q, c q ![X q,Y q] =
        mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
        w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) →
    (∀ (s : ASDAdjoint.OriginalSection E) (q : Q) (d : Tan q),
      U.val.val s q d = A.val.val s q d + w q d • T q (s q)) →
    ASDClosedGraph.CurvatureRepresents E U.val.val (fun q => B q + (c q).smulRight (j q)) := by
  intro Q Tan B j w c T hB hpar hw hc hact X Y s hX hY hs q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have h := operator_difference E A U T w hpar hw hact X Y s hX hY hs q
  rw [hB X Y s hX hY hs q, ← hc X Y hX hY q] at h
  let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  let d : Fin 2 → Tan q := ![X q,Y q]
  change ASDClosedGraph.nativeCurvatureAction E U.val.val X Y s q =
    R ((B q + (c q).smulRight (j q)) d) (s q)
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
    map_add, _root_.add_apply, map_smul, _root_.smul_apply]
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h

theorem one_actual_cartan_primitive_gives_the_unperturbed_self_dual_test :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Q := ASDGeometry.Complement G
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    0 < nu →
    S.GeometryConditions →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
        Aref (fun p => p₀ p.val (s p)) q v = p₀ q.val (Aref s q v)) →
    ∀ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
      (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
      let N := S.normalReduction.neighborhood
      ∃ (B : ASDClosedGraph.TwoForm E)
        (b : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
        (j : ∀ q : Q, ASDAdjoint.Fiber E q),
          (∀ q, ‖j q‖ = 1 ∧ ∀ x : E.Fiber q,
            ASDAdjoint.AdjointFiber.toEnd _ (j q) x =
              Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val x) - x)) ∧
          (B = fun q => (b q).smulRight (j q)) ∧
          ASDClosedGraph.CurvatureRepresents E Aref B ∧
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              let q := ASDGeometry.endPoint G side p hp
              B q = 0 ∧ b q = 0) ∧
          (∀ a : ASDGeometry.Complement G,
            let c := extChartAt (𝓡 4) a
            let φ := c.symm
            let dφ := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
            let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) := fun z : Model 4 =>
              (b (φ z)).compContinuousLinearMap (dφ z)
            ∃ W : Set (Model 4), IsOpen W ∧ c a ∈ W ∧ W ⊆ c.target ∧
              ContDiffOn ℝ ∞ α W ∧ ∀ z ∈ W, extDeriv α z = 0) ∧
          (∀ s : Completion.Surface disk,
            let C := S.atlas.charts s
            let U := ASDGeometry.uniformizingSource G nu C.chart
            let UN := U ∩ ASDGeometry.uniformizingMap G nu C.chart ⁻¹' (N : Set (Completion.Ambient disk))
            IsOpen UN ∧
            ∃ f : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
              ContDiffOn ℝ ∞ f U ∧
              (∀ (z : ASDAdjoint.OffAxisSource nu C.chart),
                (ASDAdjoint.coverPoint nu C.chart z).val ∈ N →
                ∀ v : Fin 2 → Model 4,
                  f z.val v = b (ASDAdjoint.coverPoint nu C.chart z)
                    (fun i => ASDAdjoint.coverTangent nu C.chart z (v i))) ∧
              (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                f (ASDAdjoint.deckCoordinates nu k z)
                  (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates nu k) z (v i)) = f z v) ∧
              ∀ z ∈ UN, extDeriv f z = 0) ∧
          let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              bplus (ASDGeometry.endPoint G side p hp) = 0) ∧
          ∀ (w : ∀ p : Q, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
            (c : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
            (v : ASDAdjoint.CovariantTensor E 1),
            (∀ q X, v q ![X] = w q X • j q) →
            CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v →
            (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
            (∀ X Y : ASDConfiguration.VectorField (G := G),
              ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
              ∀ q : Q, c q ![X q,Y q] =
                mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
                mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
                w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) →
            let Z : ASDClosedGraph.TwoForm E := fun q => B q + (c q).smulRight (j q)
            ∃ U : ASDConfiguration.SmoothSU2Connection E,
              U.val.val = ASDAdjoint.addToConnection E Aref v ∧
              (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
                ∀ (q : Q) (X : TangentSpace (𝓡 4) q),
                  U.val.val (fun p => p₀ p.val (s p)) q X = p₀ q.val (U.val.val s q X)) ∧
              ASDClosedGraph.CurvatureRepresents E U.val.val Z ∧
              (ASDClosedGraph.selfDualPart E g Z = 0 ↔
                ∀ q, (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q) := by
  classical
  intro K disk nu omega S G E g Aref Q p₀ hNu hGeom hAbelian hKeeps L e hSplit hNormal _N
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨P, hP, _, _, _, B, b, hB, _, _, hEnd, hRegular, hCover,
      j, hj, _, hBScalar, _, _, _, hPlusEnd, hTest⟩ :=
    OriginalTheActualCartanCurvatureAndItsPositivePartHaveOneUnitAxis.the_actual_cartan_curvature_and_its_positive_part_have_one_unit_axis
      S hNu hGeom hAbelian hKeeps L e hSplit hNormal
  let T (q : Q) := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (j q)
  let Tan := TangentSpace (𝓡 4) (M := Q)
  have hT (q : Q) (x : E.Fiber q) :
      T q x = Complex.I • ((2 : ℂ) • P q x - x) :=
    actionOfAxis E q (P q) (j q) (hj q).1 x
  have hAxis (q : Q) :
      ‖j q‖ = 1 ∧ ∀ x : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (j q) x =
          Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val x) - x) := by
    refine ⟨(hj q).2, ?_⟩
    intro x
    change T q x = _
    rw [hT, hP]
  refine ⟨B, b, j, hAxis, hBScalar, hB, hEnd, hRegular, hCover, hPlusEnd, ?_⟩

  -- Identify the polynomial action as a section before differentiating.
  have hPsec (s : ASDAdjoint.OriginalSection E) :
      (fun p : Q => P p (s p)) = (fun p : Q => (show E.Fiber p from p₀ p.val (s p))) := by
    funext p
    exact hP p (s p)
  have hSmooth (s : ASDAdjoint.OriginalSection E)
      (hs : ASDAdjoint.SmoothOriginalSection E s) :
      ASDAdjoint.SmoothOriginalSection E (fun p => P p (s p)) := by
    rw [hPsec s]
    exact (hKeeps s hs).1
  have hPreserve (s : ASDAdjoint.OriginalSection E)
      (hs : ASDAdjoint.SmoothOriginalSection E s) (q : Q) (d : Tan q) :
      Aref (fun p => P p (s p)) q d = P q (Aref s q d) := by
    rw [hPsec s, hP]
    exact (hKeeps s hs).2 q d
  have hpar (s : ASDAdjoint.OriginalSection E)
      (hs : ASDAdjoint.SmoothOriginalSection E s) :
      ASDAdjoint.SmoothOriginalSection E (fun p => T p (s p)) ∧
        ∀ (q : Q) (d : Tan q),
          Aref (fun p => T p (s p)) q d = T q (Aref s q d) := by
    have hr : (fun p => T p (s p)) =
        (fun p => Complex.I • ((2 : ℂ) • P p (s p) - s p)) := by
      funext p
      exact hT p (s p)
    obtain ⟨ha, hd⟩ := parallelPolynomial E S.reference P hSmooth hPreserve s hs
    rw [hr]
    refine ⟨ha, ?_⟩
    intro q d
    rw [hT]
    exact hd q d

  -- Choose the actual affine connection, and keep it fixed in all tests.
  intro w c v hvw hv hw hc Z
  obtain ⟨U, _, _, hU, _, _, _, _⟩ :=
    OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature.the_same_smooth_adjoint_correction_has_its_actual_native_curvature
      S v hv
  have hact (s : ASDAdjoint.OriginalSection E) (q : Q) (d : Tan q) :
      U.val.val s q d = Aref s q d + w q d • T q (s q) :=
    affineAction E S.reference U j w v hvw hU s q d
  have hKeepP (s : ASDAdjoint.OriginalSection E)
      (hs : ASDAdjoint.SmoothOriginalSection E s) (q : Q) (d : Tan q) :
      U.val.val (fun p => P p (s p)) q d = P q (U.val.val s q d) := by
    have hcomm : w q d • T q (P q (s q)) = P q (w q d • T q (s q)) :=
      projectionAction E q (P q) (j q) (hj q).1 (w q d) (s q)
    rw [hact, hact, hPreserve s hs q d, map_add, hcomm]
  have hZ : ASDClosedGraph.CurvatureRepresents E U.val.val Z :=
    scalarCurvature E S.reference U B j w c hB hpar hw hc hact
  refine ⟨U, hU, ?_, hZ, hTest c⟩
  intro s hs q X
  have h := hKeepP s hs q X
  rw [hPsec s, hP] at h
  exact h

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Q := ASDGeometry.Complement G
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    0 < nu →
    S.GeometryConditions →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
        Aref (fun p => p₀ p.val (s p)) q v = p₀ q.val (Aref s q v)) →
    ∀ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
      (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
      let N := S.normalReduction.neighborhood
      ∃ (B : ASDClosedGraph.TwoForm E)
        (b : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
        (j : ∀ q : Q, ASDAdjoint.Fiber E q),
          (∀ q, ‖j q‖ = 1 ∧ ∀ x : E.Fiber q,
            ASDAdjoint.AdjointFiber.toEnd _ (j q) x =
              Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val x) - x)) ∧
          (B = fun q => (b q).smulRight (j q)) ∧
          ASDClosedGraph.CurvatureRepresents E Aref B ∧
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              let q := ASDGeometry.endPoint G side p hp
              B q = 0 ∧ b q = 0) ∧
          (∀ a : ASDGeometry.Complement G,
            let c := extChartAt (𝓡 4) a
            let φ := c.symm
            let dφ := fun z : Model 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) φ z
            let α : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ) := fun z : Model 4 =>
              (b (φ z)).compContinuousLinearMap (dφ z)
            ∃ W : Set (Model 4), IsOpen W ∧ c a ∈ W ∧ W ⊆ c.target ∧
              ContDiffOn ℝ ∞ α W ∧ ∀ z ∈ W, extDeriv α z = 0) ∧
          (∀ s : Completion.Surface disk,
            let C := S.atlas.charts s
            let U := ASDGeometry.uniformizingSource G nu C.chart
            let UN := U ∩ ASDGeometry.uniformizingMap G nu C.chart ⁻¹' (N : Set (Completion.Ambient disk))
            IsOpen UN ∧
            ∃ f : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
              ContDiffOn ℝ ∞ f U ∧
              (∀ (z : ASDAdjoint.OffAxisSource nu C.chart),
                (ASDAdjoint.coverPoint nu C.chart z).val ∈ N →
                ∀ v : Fin 2 → Model 4,
                  f z.val v = b (ASDAdjoint.coverPoint nu C.chart z)
                    (fun i => ASDAdjoint.coverTangent nu C.chart z (v i))) ∧
              (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
                f (ASDAdjoint.deckCoordinates nu k z)
                  (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates nu k) z (v i)) = f z v) ∧
              ∀ z ∈ UN, extDeriv f z = 0) ∧
          let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              bplus (ASDGeometry.endPoint G side p hp) = 0) ∧
          ∀ (w : ∀ p : Q, TangentSpace (𝓡 4) p →L[ℝ] ℝ)
            (c : ∀ q : Q, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
            (v : ASDAdjoint.CovariantTensor E 1),
            (∀ q X, v q ![X] = w q X • j q) →
            CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v →
            (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
              ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
            (∀ X Y : ASDConfiguration.VectorField (G := G),
              ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
              ∀ q : Q, c q ![X q,Y q] =
                mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
                mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
                w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) →
            let Z : ASDClosedGraph.TwoForm E := fun q => B q + (c q).smulRight (j q)
            ∃ U : ASDConfiguration.SmoothSU2Connection E,
              U.val.val = ASDAdjoint.addToConnection E Aref v ∧
              (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
                ∀ (q : Q) (X : TangentSpace (𝓡 4) q),
                  U.val.val (fun p => p₀ p.val (s p)) q X = p₀ q.val (U.val.val s q X)) ∧
              ASDClosedGraph.CurvatureRepresents E U.val.val Z ∧
              (ASDClosedGraph.selfDualPart E g Z = 0 ↔
                ∀ q, (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q) := one_actual_cartan_primitive_gives_the_unperturbed_self_dual_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualCartanPrimitiveGivesTheUnperturbedSelfDualTest
