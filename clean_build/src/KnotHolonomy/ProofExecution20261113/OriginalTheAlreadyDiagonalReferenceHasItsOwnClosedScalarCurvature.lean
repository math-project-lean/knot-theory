import KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualFirstLineProjection
import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferenceHasItsSameClosedScalarAndFlatEnds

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
open scoped Bundle
open KnotHolonomy.ProofExecution20261113
set_option maxRecDepth 32000
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 50000000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAlreadyDiagonalReferenceHasItsOwnClosedScalarCurvature

universe u

theorem the_already_diagonal_reference_has_its_own_closed_scalar_curvature :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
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
    0 < nu →
    S.GeometryConditions →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
        Aref (fun p => p₀ p.val (s p)) q v = p₀ q.val (Aref s q v)) →
    ∀ (L : ASDSectors.FramedLine.{u} disk G)
      (e : ASDSectors.SplitBundleIso G L E),
      (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
      (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
      let N := S.normalReduction.neighborhood
      ∃ P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q,
        (∀ q (w : E.Fiber q), P q w = p₀ q.val w) ∧
        (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) ∧
        (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) ∧
        let J := fun q : ASDGeometry.Complement G =>
          Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
        (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
          ∀ q v, Aref (fun p => J p (s p)) q v = J q (Aref s q v)) ∧
        ∃ (B : ASDClosedGraph.TwoForm E)
          (b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          ASDClosedGraph.CurvatureRepresents E Aref B ∧
          (∀ B' : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E Aref B' → B' = B) ∧
          (∀ q v,
            let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
            b q v = -(LinearMap.trace ℂ (E.Fiber q) ((J q).comp F).toLinearMap).re / 2 ∧
            F = (b q v : ℂ) • J q) ∧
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
              ∀ z ∈ UN, extDeriv f z = 0) := by
  intro K disk nu omega S
  dsimp only
  let G := S.completion
  let E := S.bundle
  let Aref := S.reference.val.val
  let N := S.normalReduction.neighborhood
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hNu hGeom hAbelian hKeeps L e hSplit hNormal
  obtain ⟨P, hRead, hProj, hRank, hSmooth, hAxis, hEnds⟩ :=
    OriginalCompatibleSplitHasItsActualFirstLineProjection.the_same_original_compatible_split_has_its_actual_first_line_projection
      S L e hNormal
  have hP (q : ASDGeometry.Complement G) (w : E.Fiber q) :=
    (hRead q w).trans (hSplit q.val w)
  let X (q : ASDGeometry.Complement G) :
      TangentSpace (𝓡 4) q →L[ℝ] (E.Fiber q →L[ℂ] E.Fiber q) := 0
  have hTangent (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
      (X q v).adjoint = X q v ∧ (X q v).comp (P q) + (P q).comp (X q v) = X q v := by
    simp [X]
  have hDiff (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) :
      Aref (fun p => P p (s p)) q v - P q (Aref s q v) = X q v (s q) := by
    change _ - _ = (0 : E.Fiber q)
    apply sub_eq_zero.mpr
    rw [funext (fun p => hP p (s p)), hP q]
    exact (hKeeps s hs).2 q v
  obtain ⟨a0, _A, _Fref, B, _hA, _hSmooth, _hRead, _hDirectional, hParallel,
      _hFref, hB, hUnique, _hJets, hScalar, hZero, _hZeroN, hCharts⟩ :=
    OriginalCorrectedReferenceHasItsSameClosedScalarAndFlatEnds.the_same_corrected_reference_has_its_same_closed_scalar_and_flat_ends
      S hNu hGeom hAbelian 1 le_rfl N S.normalReduction.contains_surface subset_rfl
      P X hProj hRank hTangent hSmooth hDiff hAxis (fun side p _ hp => hEnds side p hp)
  have hA0 : ASDAdjoint.addToConnection E Aref a0 = Aref := by
    apply CovariantDerivative.ext
    funext s q
    apply ContinuousLinearMap.ext
    intro v
    exact (hZero q (fun _ => rfl)).2 s v
  rw [hA0] at hParallel hB hUnique
  obtain ⟨b, hb, _hbUnique⟩ := hScalar
  obtain ⟨hEnd, hRegular, hCover⟩ := hCharts b hb
  refine ⟨P, hP, hProj, hRank, hParallel, B, b, hB, hUnique, hb, ?_, hRegular, hCover⟩
  intro side p hpLate hp
  exact (hEnd side p hpLate hp).2

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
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
    0 < nu →
    S.GeometryConditions →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : Q) (v : TangentSpace (𝓡 4) q),
        Aref (fun p => p₀ p.val (s p)) q v = p₀ q.val (Aref s q v)) →
    ∀ (L : ASDSectors.FramedLine.{u} disk G)
      (e : ASDSectors.SplitBundleIso G L E),
      (∀ q (w : E.AmbientFiber q), e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
      (∀ (q : S.normalReduction.neighborhood) (w : E.AmbientFiber q.val),
        e.val q.val (((e.val q.val).symm w).1, 0) = S.normalReduction.projection q w) →
      let N := S.normalReduction.neighborhood
      ∃ P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q,
        (∀ q (w : E.Fiber q), P q w = p₀ q.val w) ∧
        (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) ∧
        (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧ LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) ∧
        let J := fun q : ASDGeometry.Complement G =>
          Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
        (∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
          ∀ q v, Aref (fun p => J p (s p)) q v = J q (Aref s q v)) ∧
        ∃ (B : ASDClosedGraph.TwoForm E)
          (b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
          ASDClosedGraph.CurvatureRepresents E Aref B ∧
          (∀ B' : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E Aref B' → B' = B) ∧
          (∀ q v,
            let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
            b q v = -(LinearMap.trace ℂ (E.Fiber q) ((J q).comp F).toLinearMap).re / 2 ∧
            F = (b q v : ℂ) • J q) ∧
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
              ∀ z ∈ UN, extDeriv f z = 0) := the_already_diagonal_reference_has_its_own_closed_scalar_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheAlreadyDiagonalReferenceHasItsOwnClosedScalarCurvature
