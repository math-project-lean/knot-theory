import KnotHolonomy.ProofExecution20261113.OriginalTheAlreadyDiagonalReferenceHasItsOwnClosedScalarCurvature
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing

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
open private unitActualCartan actualHodgeAt_smulRight from
  KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCartanCurvatureAndItsPositivePartHaveOneUnitAxis

universe u

private theorem hodgeAt_add {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    ∀ (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      ASDGeometry.hodgeAt G g q (A + B) =
        ASDGeometry.hodgeAt G g q A + ASDGeometry.hodgeAt G g q B := by
  let _ := G.ambientCharts
  intro A B
  have raised (i j : Fin 4) :
      ASDGeometry.raisedCoefficient G g q (A + B) i j =
        ASDGeometry.raisedCoefficient G g q A i j + ASDGeometry.raisedCoefficient G g q B i j := by
    simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.add_apply,
      smul_add, Finset.sum_add_distrib]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
    raised, smul_eq_mul, mul_add, Finset.sum_add_distrib]

theorem the_actual_cartan_curvature_and_its_positive_part_have_one_unit_axis :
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
              ∀ z ∈ UN, extDeriv f z = 0) ∧
          ∃ j : ∀ q : ASDGeometry.Complement G, ASDAdjoint.Fiber E q,
            (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (j q) = J q ∧ ‖j q‖ = 1) ∧
            (∀ c : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              ASDClosedGraph.selfDualPart E g (fun q => (c q).smulRight (j q)) =
                fun q => ((1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q))).smulRight (j q)) ∧
            let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
            (B = fun q => (b q).smulRight (j q)) ∧
            ASDClosedGraph.selfDualPart E g B = (fun q => (bplus q).smulRight (j q)) ∧
            (ASDClosedGraph.selfDualPart E g B = 0 ↔ ∀ q, bplus q = 0) ∧
            (∀ q v, ‖B q v‖ = |b q v| ∧ ‖ASDClosedGraph.selfDualPart E g B q v‖ = |bplus q v|) ∧
            (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
              ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
                bplus (ASDGeometry.endPoint G side p hp) = 0) ∧
            ∀ c : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              ASDClosedGraph.selfDualPart E g (fun q => B q + (c q).smulRight (j q)) = 0 ↔
                ∀ q, (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q := by
  classical
  intro K disk nu omega S
  dsimp only
  let G := S.completion
  let E := S.bundle
  let g := S.metricData.metric
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hNu hGeom hAbelian hKeeps L e hSplit hNormal
  obtain ⟨P, hP, hProj, hRank, hParallel, B, b, hB, hUnique, hb, hEnd, hRegular, hCover⟩ :=
    OriginalTheAlreadyDiagonalReferenceHasItsOwnClosedScalarCurvature.the_already_diagonal_reference_has_its_own_closed_scalar_curvature
      S hNu hGeom hAbelian hKeeps L.toFramedLine e hSplit hNormal
  let J (q : ASDGeometry.Complement G) : E.Fiber q →L[ℂ] E.Fiber q :=
    Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
  have hUnit (q : ASDGeometry.Complement G) :
      ∃ j : ASDAdjoint.Fiber E q, ASDAdjoint.AdjointFiber.toEnd _ j = J q ∧ ‖j‖ = 1 := by
    obtain ⟨hSkew, hTrace, hSquare, _⟩ :=
      OriginalCorrectedReferencePreservesItsSameCartanGenerator.the_actual_cartan_generator_of_projection
        (E.Fiber q) (P q) (hProj q).1 (hProj q).2 (hRank q).1 (hRank q).2
    exact unitActualCartan (J q) hSkew hTrace hSquare (hRank q).1
  choose j hj using hUnit
  have hSelfDual
      (c : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) :
      ASDClosedGraph.selfDualPart E g (fun q => (c q).smulRight (j q)) =
        fun q => ((1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q))).smulRight (j q) := by
    funext q
    change (1 / 2 : ℝ) • ((c q).smulRight (j q) + ASDGeometry.hodgeAt G g q ((c q).smulRight (j q))) = _
    rw [actualHodgeAt_smulRight G g q]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smulRight_apply, ← add_smul, smul_smul, smul_eq_mul]
  let bplus (q : ASDGeometry.Complement G) := (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
  have hBScalar : B = fun q => (b q).smulRight (j q) := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro v
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ (B q v) =
      (b q v : ℂ) • ASDAdjoint.AdjointFiber.toEnd _ (j q)
    rw [(hj q).1]
    exact (hb q v).2
  have hPlusScalar : ASDClosedGraph.selfDualPart E g B = fun q => (bplus q).smulRight (j q) := by
    rw [hBScalar]
    exact hSelfDual b
  have hScalarNorm
      (c : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ)
      (q : ASDGeometry.Complement G) (v : Fin 2 → TangentSpace (𝓡 4) q) :
      ‖(c q).smulRight (j q) v‖ = |c q v| := by
    rw [ContinuousAlternatingMap.smulRight_apply, norm_smul, (hj q).2, mul_one, Real.norm_eq_abs]
  have hScalarZero
      (t : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) :
      (fun q => (t q).smulRight (j q)) = (0 : ASDClosedGraph.TwoForm E) ↔ ∀ q, t q = 0 := by
    constructor
    · intro hz q
      apply ContinuousAlternatingMap.ext
      intro v
      change t q v = 0
      have h := congrArg (fun W : ASDClosedGraph.TwoForm E => ‖W q v‖) hz
      change ‖((t q).smulRight (j q)) v‖ = ‖(0 : ASDAdjoint.Fiber E q)‖ at h
      rw [hScalarNorm t q v, norm_zero, abs_eq_zero] at h
      exact h
    · intro hz
      funext q
      change (t q).smulRight (j q) = 0
      have hzq : t q = 0 := hz q
      rw [hzq]
      apply ContinuousAlternatingMap.ext
      intro v
      change (0 : ℝ) • j q = 0
      exact zero_smul ℝ (j q)
  refine ⟨P, hP, hProj, hRank, hParallel, B, b, hB, hUnique, hb, hEnd, hRegular, hCover,
    j, hj, hSelfDual, hBScalar, hPlusScalar, ?_, ?_, ?_, ?_⟩
  · rw [hPlusScalar]
    exact hScalarZero bplus
  · intro q v
    constructor
    · rw [hBScalar]
      exact hScalarNorm b q v
    · rw [hPlusScalar]
      exact hScalarNorm bplus q v
  · intro side p hpLate hp
    let q := ASDGeometry.endPoint G side p hp
    have hZeroAtEnd : b q = 0 := (hEnd side p hpLate hp).2
    have hHodgeZero : ASDGeometry.hodgeAt G g q
        (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smulRight_apply]
    change bplus q = 0
    simp [bplus, hZeroAtEnd, hHodgeZero]
  · intro c
    let t (q : ASDGeometry.Complement G) := c q + b q
    have hSum : (fun q => B q + (c q).smulRight (j q)) =
        (fun q => (t q).smulRight (j q)) := by
      rw [hBScalar]
      funext q
      apply ContinuousAlternatingMap.ext
      intro v
      change b q v • j q + c q v • j q = (c q v + b q v) • j q
      rw [add_smul, add_comm (b q v • j q) (c q v • j q)]
    rw [hSum, hSelfDual t,
      hScalarZero (fun q => (1 / 2 : ℝ) • (t q + ASDGeometry.hodgeAt G g q (t q)))]
    apply forall_congr'
    intro q
    change (1 / 2 : ℝ) • ((c q + b q) + ASDGeometry.hodgeAt G g q (c q + b q)) = 0 ↔
      (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q
    rw [hodgeAt_add G g q, add_add_add_comm (c q) (b q), smul_add, eq_neg_iff_add_eq_zero]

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
              ∀ z ∈ UN, extDeriv f z = 0) ∧
          ∃ j : ∀ q : ASDGeometry.Complement G, ASDAdjoint.Fiber E q,
            (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (j q) = J q ∧ ‖j q‖ = 1) ∧
            (∀ c : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              ASDClosedGraph.selfDualPart E g (fun q => (c q).smulRight (j q)) =
                fun q => ((1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q))).smulRight (j q)) ∧
            let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
            (B = fun q => (b q).smulRight (j q)) ∧
            ASDClosedGraph.selfDualPart E g B = (fun q => (bplus q).smulRight (j q)) ∧
            (ASDClosedGraph.selfDualPart E g B = 0 ↔ ∀ q, bplus q = 0) ∧
            (∀ q v, ‖B q v‖ = |b q v| ∧ ‖ASDClosedGraph.selfDualPart E g B q v‖ = |bplus q v|) ∧
            (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
              ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
                bplus (ASDGeometry.endPoint G side p hp) = 0) ∧
            ∀ c : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
              ASDClosedGraph.selfDualPart E g (fun q => B q + (c q).smulRight (j q)) = 0 ↔
                ∀ q, (1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q)) = -bplus q := the_actual_cartan_curvature_and_its_positive_part_have_one_unit_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCartanCurvatureAndItsPositivePartHaveOneUnitAxis
