import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsSameClosedScalarAndFlatEnds
import KnotHolonomy.FullContracts20261013.ASDSectorModels
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualReferenceDerivative

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompatibleSectorHasItsActualParallelReference

universe u

def ExpectedOriginalCompatibleSectorHasItsActualParallelReference : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega)
    (n : IntegerClass disk) (L : LineSector.{u} disk S.completion n)
    (e : SplitBundleIso S.completion L.toFramedLine S.bundle),
    let G := S.completion
    let E := S.bundle
    let adj := S.adjoint
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let D := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := adj.fiberBundle
    letI := adj.vectorBundle
    letI := adj.smoothBundle
    0 < nu →
    S.GeometryConditions →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    ∀ R : ℝ, 1 ≤ R →
    (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
      e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
    let N := S.normalReduction.neighborhood
    ∃ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ (q : ASDGeometry.Complement G) (w : E.Fiber q),
        P q w = e.val q.val (((e.val q.val).symm w).1, 0)) ∧
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) ∧
      (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) ∧
      (∀ q v, (X q v).adjoint = X q v ∧ (X q v).comp (P q) + (P q).comp (X q v) = X q v) ∧
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref.toFun (fun p => P p (s p)) q v - P q (Aref.toFun s q v) = X q v (s q)) ∧
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) ∧
      let J := fun q : ASDGeometry.Complement G =>
        Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
      ∃ (a0 : ASDAdjoint.CovariantTensor E 1) (A : ASDConfiguration.SmoothSU2Connection E)
        (Fref B : ASDClosedGraph.TwoForm E),
        let A0 := ASDAdjoint.addToConnection E Aref a0
        A.val.val = A0 ∧
        (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
          ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
            A.val.val (fun p => e.val p.val (((e.val p.val).symm (s p)).1, 0)) q v =
              e.val q.val (((e.val q.val).symm (A.val.val s q v)).1, 0)) ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a0 ∧
        (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (a0 q (fun _ => v)) =
          (P q).comp (X q v) - (X q v).comp (P q)) ∧
        (∀ (s : ASDAdjoint.OriginalSection E) (W : ASDConfiguration.VectorField (G := G)),
          ASDAdjoint.SmoothOriginalSection E s → ASDConfiguration.SmoothVectorField W →
          ASDAdjoint.SmoothOriginalSection E (fun q => A0 s q (W q))) ∧
        (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
          ∀ q v, A0 (fun p => J p (s p)) q v = J q (A0 s q v)) ∧
        ASDClosedGraph.CurvatureRepresents E Aref Fref ∧
        ASDClosedGraph.CurvatureRepresents E A0 B ∧
        (∀ B' : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E A0 B' → B' = B) ∧
        (∀ (U V : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
          ASDConfiguration.SmoothVectorField U →
          ASDConfiguration.SmoothVectorField V →
          ASDAdjoint.SmoothOriginalSection E s → ∀ q : ASDGeometry.Complement G,
            let tU := a0 q ![U q]
            let tV := a0 q ![V q]
            let dt := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a0 1 q ![U q,V q] -
              CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val a0 1 q ![V q,U q]
            ASDAdjoint.AdjointFiber.toEnd _ (B q ![U q,V q]) (s q) =
              ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![U q,V q]) (s q) +
                ASDAdjoint.AdjointFiber.toEnd _ dt (s q) +
                ASDAdjoint.AdjointFiber.toEnd _ tU (ASDAdjoint.AdjointFiber.toEnd _ tV (s q)) -
                ASDAdjoint.AdjointFiber.toEnd _ tV (ASDAdjoint.AdjointFiber.toEnd _ tU (s q))) ∧
        (∃! b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
          ∀ q v,
            let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
            b q v = -(LinearMap.trace ℂ (E.Fiber q) ((J q).comp F).toLinearMap).re / 2 ∧
            F = (b q v : ℂ) • J q) ∧
        (∀ q, (∀ v, X q v = 0) → a0 q = 0 ∧
          ∀ (s : ASDAdjoint.OriginalSection E) v, A0 s q v = Aref s q v) ∧
        (∀ (q : ASDGeometry.Complement G), q.val ∈ N → a0 q = 0) ∧
        (∀ (b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ q v,
            let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
            b q v = -(LinearMap.trace ℂ (E.Fiber q) ((J q).comp F).toLinearMap).re / 2 ∧
            F = (b q v : ℂ) • J q) →
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), R < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              let q := ASDGeometry.endPoint G side p hp
              a0 q = 0 ∧ B q = 0 ∧ b q = 0) ∧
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
              ∀ z ∈ UN, extDeriv f z = 0))


set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
set_option linter.style.haveILetI false in
/-- Construct the same corrected reference from the actual split derivative. -/
private theorem actualParallelReferenceFromActualDerivative
    (hActualB2233 : OriginalCompatibleSplitHasItsActualReferenceDerivative.ExpectedOriginalCompatibleSplitHasItsActualReferenceDerivative.{u}) :
    ExpectedOriginalCompatibleSectorHasItsActualParallelReference.{u} := by
  intro K disk nu omega S n L e
  dsimp only
  let G := S.completion
  let E := S.bundle
  let Aref := S.reference.val.val
  let N := S.normalReduction.neighborhood
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hNu hGeom hAbelian R hR hCompatible
  obtain ⟨P, X, hReadSplit, hProj, hRank, hNormal, hDiff, hPSmooth, hReadN, hReadEnds⟩ :=
    hActualB2233 S L.toFramedLine e hCompatible
  obtain ⟨a0, A, Fref, B, hA, hSmooth, hRead, hDirectional, hParallel, hFref, hB, hBUnique,
    hJets, hScalarUnique, hZero, hZeroN, hEndAndCharts⟩ :=
    OriginalCorrectedReferenceHasItsSameClosedScalarAndFlatEnds.the_same_corrected_reference_has_its_same_closed_scalar_and_flat_ends
      S hNu hGeom hAbelian R hR N S.normalReduction.contains_surface subset_rfl P X
      hProj hRank hNormal hPSmooth hDiff hReadN (fun side p _ hp => hReadEnds side p hp)
  have hParallelP (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
      A.val.val (fun p => P p (s p)) q v = P q (A.val.val s q v) := by
    rw [hA]
    simp only [ASDAdjoint.addToConnection_apply, hRead, map_add]
    let C := (P q).comp (X q v) - (X q v).comp (P q)
    have hCommutator := OriginalASDProjectionRepairsItsSameReferenceConnection.the_projection_commutator_corrects_its_same_endomorphisms
      (E.Fiber q) (P q) (X q v) (hProj q).1 (hProj q).2 (hNormal q v).1 (hNormal q v).2
    have hCancel : C (P q (s q)) - P q (C (s q)) = -(X q v (s q)) :=
      congrArg (fun f : E.Fiber q →L[ℂ] E.Fiber q => f (s q)) hCommutator.2.2.1
    apply sub_eq_zero.mp
    calc
      _ = (Aref (fun p => P p (s p)) q v - P q (Aref s q v)) +
          (C (P q (s q)) - P q (C (s q))) := by
        change (Aref (fun p => P p (s p)) q v + C (P q (s q))) -
            (P q (Aref s q v) + P q (C (s q))) = _
        abel
      _ = 0 := by rw [hDiff s hs q v, hCancel, add_neg_cancel]
  refine ⟨P, X, hReadSplit, hProj, hRank, hNormal, hDiff, hPSmooth, a0, A, Fref, B,
    hA, ?_, hSmooth, hRead, hDirectional, hParallel, hFref, hB, hBUnique, hJets, hScalarUnique,
    hZero, hZeroN, hEndAndCharts⟩
  intro s hs q v
  have hSection : (fun p : ASDGeometry.Complement G =>
      e.val p.val (((e.val p.val).symm (s p)).1, 0)) = (fun p => P p (s p)) := by
    funext p
    exact (hReadSplit p (s p)).symm
  rw [hSection, hParallelP s hs q v]
  exact hReadSplit q (A.val.val s q v)

/-- The same corrected reference is parallel for the original compatible sector. -/
theorem the_same_compatible_sector_has_its_actual_parallel_reference :
    ExpectedOriginalCompatibleSectorHasItsActualParallelReference.{u} :=
  actualParallelReferenceFromActualDerivative
    OriginalCompatibleSplitHasItsActualReferenceDerivative.the_same_original_compatible_split_has_its_actual_reference_derivative.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCompatibleSectorHasItsActualParallelReference
