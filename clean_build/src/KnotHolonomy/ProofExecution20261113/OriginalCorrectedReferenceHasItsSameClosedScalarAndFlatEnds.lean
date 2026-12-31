import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceScalarIsClosedOnItsActualRegularAndNormalCharts
import KnotHolonomy.ProofExecution20261113.OriginalAbelianReferencePreservesItsActualEndFirstLine
import KnotHolonomy.ProofExecution20261113.OriginalAdjointCorrectionKeepsItsActualFlatTailCurvature

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsSameClosedScalarAndFlatEnds

universe u

def ExpectedOriginalCorrectedReferenceHasItsSameClosedScalarAndFlatEnds : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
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
    ∀ (N : TopologicalSpace.Opens (Completion.Ambient disk)),
      Set.range (Completion.surfaceMap disk) ⊆ N →
      ∀ hN : (N : Set (Completion.Ambient disk)) ⊆ S.normalReduction.neighborhood,
    ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (X : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q)),
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) →
      (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) →
      (∀ q v, (X q v).adjoint = X q v ∧ (X q v).comp (P q) + (P q).comp (X q v) = X q v) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (fun q => P q (s q))) →
      (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ∀ q v, Aref (fun p => P p (s p)) q v - P q (Aref s q v) = X q v (s q)) →
      (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ N) (w : E.Fiber q),
        P q w = S.normalReduction.projection ⟨q.val,hN hq⟩ w) →
      (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), R < p.2.val →
        ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
          let q := ASDGeometry.endPoint G side p hp
          ∀ w : E.Fiber q,
            ASDReference.endCoefficient E side q (P q w) =
              WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then ASDReference.endCoefficient E side q w 0 else 0)) →
      let J := fun q : ASDGeometry.Complement G =>
        Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
      ∃ (a0 : ASDAdjoint.CovariantTensor E 1) (A : ASDConfiguration.SmoothSU2Connection E)
        (Fref B : ASDClosedGraph.TwoForm E),
        let A0 := ASDAdjoint.addToConnection E Aref a0
        A.val.val = A0 ∧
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


open KnotHolonomy.ProofExecution20261113

set_option linter.style.haveILetI false in
/-- The same corrected connection retains its closed scalar curvature and has zero
correction, curvature, and scalar form on both prescribed flat end tails. -/
theorem the_same_corrected_reference_has_its_same_closed_scalar_and_flat_ends :
    ExpectedOriginalCorrectedReferenceHasItsSameClosedScalarAndFlatEnds.{u} := by
  intro K disk nu omega S
  dsimp only
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hnu hGeom hAbelian R hR N hSurface hN P X hProj hRank hNormal hPSmooth hDiff hReadN hReadP
  obtain ⟨a0, A, Fref, B, hA, hSmooth, hRead, hDirectional, hParallel, hFref, hB,
    hBUnique, hJets, hScalarUnique, hZero, hZeroN, hCharts⟩ :=
    OriginalCorrectedReferenceScalarIsClosedOnItsActualRegularAndNormalCharts.the_same_corrected_reference_scalar_is_closed_on_its_actual_regular_and_normal_charts
      S hnu hGeom N hSurface hN P X hProj hRank hNormal hPSmooth hDiff hReadN
  have hXEnd :=
    OriginalAbelianReferencePreservesItsActualEndFirstLine.the_original_abelian_reference_preserves_its_actual_end_first_line
      S hGeom hAbelian R hR P X hPSmooth hDiff hReadP
  have hZeroEnd (side : Bool) (p : UnitS3 × Completion.PositiveTime) (hpLate : R < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
      a0 (ASDGeometry.endPoint G side p hp) = 0 :=
    (hZero (ASDGeometry.endPoint G side p hp) (hXEnd side p hpLate hp)).1
  have hBOnA : ASDClosedGraph.CurvatureRepresents E A.val.val B := by
    rw [hA]
    exact hB
  have hFlat : S.BoundaryIsFlat := fun side => (hAbelian side).1
  have hEnds := hGeom.ends
  have hCurvatureEnds :=
    (OriginalAdjointCorrectionKeepsItsActualFlatTailCurvature.the_original_adjoint_correction_keeps_its_actual_flat_tail_curvature
      S a0 A Fref B hA hFref hBOnA).2
  have hTail := hCurvatureEnds hFlat hEnds R hR hZeroEnd
  let J (q : ASDGeometry.Complement G) :=
    Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
  refine ⟨a0, A, Fref, B, hA, hSmooth, hRead, hDirectional, hParallel, hFref, hB,
    hBUnique, hJets, hScalarUnique, hZero, hZeroN, ?_⟩
  intro b hb
  refine ⟨?_, hCharts b hb⟩
  intro side p hpLate hp
  exact ⟨hZeroEnd side p hpLate hp,
    hTail J b (fun q v => (hb q v).1) side p hpLate hp⟩

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsSameClosedScalarAndFlatEnds
