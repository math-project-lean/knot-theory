import KnotHolonomy.ProofExecution20261113.OriginalCompatibleSectorHasItsActualParallelReference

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

namespace KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing

universe u

def ExpectedOriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing : Prop :=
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
              ∀ z ∈ UN, extDeriv f z = 0)) ∧
        ∃ j : ∀ q : ASDGeometry.Complement G, ASDAdjoint.Fiber E q,
          (∀ q, ASDAdjoint.AdjointFiber.toEnd _ (j q) = J q ∧ ‖j q‖ = 1) ∧
          (∀ c : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
            ASDClosedGraph.selfDualPart E g (fun q => (c q).smulRight (j q)) =
              fun q => ((1 / 2 : ℝ) • (c q + ASDGeometry.hodgeAt G g q (c q))).smulRight (j q)) ∧
          ∀ b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
            (∀ q v,
              let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
              b q v = -(LinearMap.trace ℂ (E.Fiber q) ((J q).comp F).toLinearMap).re / 2 ∧
              F = (b q v : ℂ) • J q) →
            let bplus := fun q => (1 / 2 : ℝ) • (b q + ASDGeometry.hodgeAt G g q (b q))
            (B = fun q => (b q).smulRight (j q)) ∧
            ASDClosedGraph.selfDualPart E g B = (fun q => (bplus q).smulRight (j q)) ∧
            (ASDClosedGraph.selfDualPart E g B = 0 ↔ ∀ q, bplus q = 0) ∧
            (∀ q v, ‖B q v‖ = |b q v| ∧ ‖ASDClosedGraph.selfDualPart E g B q v‖ = |bplus q v|) ∧
            (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), R < p.2.val →
              ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
                bplus (ASDGeometry.endPoint G side p hp) = 0)


/-- The same rank-two Cartan endomorphism as a unit vector of the actual adjoint fiber. -/
private theorem unitActualCartan {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] (J : V →L[ℂ] V)
    (hSkew : J.adjoint = -J) (hTrace : LinearMap.trace ℂ V J.toLinearMap = 0)
    (hSquare : J.comp J = -(ContinuousLinearMap.id ℂ V))
    (hDim : Module.finrank ℂ V = 2) :
    ∃ j : ASDAdjoint.AdjointFiber V, ASDAdjoint.AdjointFiber.toEnd V j = J ∧ ‖j‖ = 1 := by
  have hMem : (J : ASDAdjoint.FrobeniusEnd V) ∈ ASDAdjoint.adjointSubmodule V := by
    exact ⟨hSkew, hTrace⟩
  let j : ASDAdjoint.AdjointFiber V := ⟨J, hMem⟩
  have hProd : J.adjoint.comp J = ContinuousLinearMap.id ℂ V := by
    rw [hSkew, ContinuousLinearMap.neg_comp, hSquare, neg_neg]
  have hTraceId : LinearMap.trace ℂ V (ContinuousLinearMap.id ℂ V).toLinearMap = 2 := by
    change LinearMap.trace ℂ V LinearMap.id = 2
    simp [LinearMap.trace_id, hDim]
  have hNormSq := ASDAdjoint.AdjointFiber.norm_sq_trace V j
  change ‖j‖ ^ 2 = (1 / 2 : ℝ) * (LinearMap.trace ℂ V (J.adjoint.comp J).toLinearMap).re at hNormSq
  rw [hProd, hTraceId] at hNormSq
  norm_num at hNormSq
  change ‖j‖ = 1 ∨ ‖j‖ = -1 at hNormSq
  refine ⟨j, rfl, ?_⟩
  rcases hNormSq with h | h
  · exact h
  · linarith [norm_nonneg j]

/-- The original metric Hodge map commutes with the constant coefficient map r ↦ r • j. -/
private theorem actualHodgeAt_smulRight {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    letI := G.ambientCharts
    ∀ (c : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) (j : F),
      ASDGeometry.hodgeAt G g q (c.smulRight j) =
        (ASDGeometry.hodgeAt G g q c).smulRight j := by
  let _ := G.ambientCharts
  intro c j
  have hRaised (i k : Fin 4) :
      ASDGeometry.raisedCoefficient G g q (c.smulRight j) i k =
        ASDGeometry.raisedCoefficient G g q c i k • j := by
    simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.smulRight_apply,
      Finset.sum_smul, smul_smul, smul_eq_mul]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, hRaised, Finset.sum_smul, smul_smul, smul_eq_mul]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
set_option linter.style.haveILetI false in
private theorem scalarForcingFromActualParallelReference
    (hActualParallel :
      OriginalCompatibleSectorHasItsActualParallelReference.ExpectedOriginalCompatibleSectorHasItsActualParallelReference.{u}) :
    ExpectedOriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing.{u} := by
  classical
  intro K disk nu omega S n L e
  dsimp only
  let G := S.completion
  let E := S.bundle
  let g := S.metricData.metric
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hNu hGeom hAbelian R hR hCompatible
  obtain ⟨P, X, hReadSplit, hProj, hRank, hNormal, hDiff, hPSmooth, a0, A, Fref, B, hA, hParallelSplit,
    hSmooth, hRead, hDirectional, hParallel, hFref, hB, hBUnique, hJets, hScalarUnique,
    hZero, hZeroN, hEndAndCharts⟩ :=
    hActualParallel S n L e hNu hGeom hAbelian R hR hCompatible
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
  refine ⟨P, X, hReadSplit, hProj, hRank, hNormal, hDiff, hPSmooth, a0, A, Fref, B,
    hA, hParallelSplit, hSmooth, hRead, hDirectional, hParallel, hFref, hB, hBUnique, hJets,
    hScalarUnique, hZero, hZeroN, hEndAndCharts, j, hj, hSelfDual, ?_⟩
  intro b hb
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
  refine ⟨hBScalar, hPlusScalar, ?_, ?_, ?_⟩
  · rw [hPlusScalar]
    constructor
    · intro hz q
      apply ContinuousAlternatingMap.ext
      intro v
      change bplus q v = 0
      have h := congrArg (fun W : ASDClosedGraph.TwoForm E => ‖W q v‖) hz
      change ‖((bplus q).smulRight (j q)) v‖ = ‖(0 : ASDAdjoint.Fiber E q)‖ at h
      rw [hScalarNorm bplus q v, norm_zero, abs_eq_zero] at h
      exact h
    · intro hz
      funext q
      change (bplus q).smulRight (j q) = 0
      have hzq : bplus q = 0 := hz q
      rw [hzq]
      apply ContinuousAlternatingMap.ext
      intro v
      change (0 : ℝ) • j q = 0
      exact zero_smul ℝ (j q)
  · intro q v
    constructor
    · rw [hBScalar]
      exact hScalarNorm b q v
    · rw [hPlusScalar]
      exact hScalarNorm bplus q v
  · intro side p hpLate hp
    let q := ASDGeometry.endPoint G side p hp
    have hZeroAtEnd : b q = 0 := ((hEndAndCharts b hb).1 side p hpLate hp).2.2
    have hHodgeZero : ASDGeometry.hodgeAt G g q
        (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smulRight_apply]
    change bplus q = 0
    simp [bplus, hZeroAtEnd, hHodgeZero]

/-- The actual self-dual forcing of the same parallel corrected reference is scalar. -/
theorem the_same_compatible_parallel_reference_has_its_actual_scalar_self_dual_forcing :
    ExpectedOriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing.{u} :=
  scalarForcingFromActualParallelReference
    OriginalCompatibleSectorHasItsActualParallelReference.the_same_compatible_sector_has_its_actual_parallel_reference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalCompatibleParallelReferenceHasItsActualScalarSelfDualForcing
