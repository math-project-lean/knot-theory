import KnotHolonomy.ProofExecution20261113.OriginalAdjointCorrectionKeepsItsActualFlatTailCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

noncomputable section
open Set Filter Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCorrectedCartanScalarHasItsActualNormalCoverLift
universe u

def ExpectedOriginalCorrectedCartanScalarHasItsActualNormalCoverLift : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let R := S.normalReduction
    letI := G.ambientCharts
    letI := G.ambientManifold
    S.GeometryConditions →
    ∀ (N : TopologicalSpace.Opens (Completion.Ambient disk)),
      Set.range (Completion.surfaceMap disk) ⊆ N →
      ∀ hN : (N : Set (Completion.Ambient disk)) ⊆ R.neighborhood,
      ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
        (a0 : ASDAdjoint.CovariantTensor E 1) (A : ASDConfiguration.SmoothSU2Connection E)
        (Fref B : ASDClosedGraph.TwoForm E)
        (b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      A.val.val = ASDAdjoint.addToConnection E S.reference.val.val a0 →
      ASDClosedGraph.CurvatureRepresents E S.reference.val.val Fref →
      ASDClosedGraph.CurvatureRepresents E A.val.val B →
      (∀ q : ASDGeometry.Complement G, q.val ∈ N → a0 q = 0) →
      (∀ (q : ASDGeometry.Complement G) (hq : q.val ∈ N) (w : E.Fiber q),
        P q w = R.projection ⟨q.val,hN hq⟩ w) →
      (∀ (q : ASDGeometry.Complement G) (v : Fin 2 → TangentSpace (𝓡 4) q),
        ASDAdjoint.AdjointFiber.toEnd _ (B q v) =
          (b q v : ℂ) • (Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q)))) →
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν C.chart
        let UN := U ∩ ASDGeometry.uniformizingMap G ν C.chart ⁻¹' (N : Set (Completion.Ambient disk))
        IsOpen UN ∧
        ∃ f : Model 4 → (Model 4 [⋀^Fin 2]→L[ℝ] ℝ),
          ContDiffOn ℝ ∞ f U ∧
          (∀ (z : ASDAdjoint.OffAxisSource ν C.chart),
            (ASDAdjoint.coverPoint ν C.chart z).val ∈ N →
            ∀ v : Fin 2 → Model 4,
              f z.val v = b (ASDAdjoint.coverPoint ν C.chart z)
                (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) ∧
          (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : Fin 2 → Model 4,
            f (ASDAdjoint.deckCoordinates ν k z)
              (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) = f z v)


open scoped BigOperators Matrix
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113

set_option synthInstance.maxHeartbeats 250000

open private original_curvature_has_smooth_cover_lift
  from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private smooth_native_cover_read_is_actual_deck_equivariant
  actual_off_axis_source_dense_in_uniformizing_source
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

local notation "V" => Model 4
local notation "AdModel" => ASDAdjoint.AdjointModel
local notation "AltTwo" => V [⋀^Fin 2]→L[ℝ] ℝ

private def firstFrameVector : SU2Model := EuclideanSpace.single 0 1

/-- The imaginary entry in the first complex coordinate of the actual adjoint model. -/
private def modelCartanRead : AdModel →L[ℝ] ℝ :=
  let eval : ASDAdjoint.EndModel →L[ℂ] ℂ :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).comp (ContinuousLinearMap.apply ℂ SU2Model firstFrameVector)
  Complex.imCLM.comp ((eval.restrictScalars ℝ).comp (ASDAdjoint.AdjointFiber.endInclusion SU2Model))

private theorem modelCartanRead_apply (T : AdModel) :
    modelCartanRead T = (ASDAdjoint.AdjointFiber.toEnd _ T firstFrameVector 0).im := rfl

private def firstDeckPhase (ν ell : ℕ) (k : ℤ) : Circle := ((ASDAdjoint.deckCircle ν k) ^ ell)⁻¹

private theorem firstDeckPhase_neg (ν ell : ℕ) (k : ℤ) :
    firstDeckPhase ν ell (-k) = (firstDeckPhase ν ell k)⁻¹ := by
  have hCircle : ASDAdjoint.deckCircle ν (-k) = (ASDAdjoint.deckCircle ν k)⁻¹ := by
    unfold ASDAdjoint.deckCircle
    have hArg : 2 * Real.pi * ((-k : ℤ) : ℝ) / (ν : ℝ) = -(2 * Real.pi * (k : ℝ) / (ν : ℝ)) := by
      rw [Int.cast_neg]
      ring
    rw [hArg, Circle.exp_neg]
  unfold firstDeckPhase
  rw [hCircle, inv_pow]

private theorem deckActionCoordinates (ν ell : ℕ) (k : ℤ) (v : SU2Model) :
    ASDAdjoint.deckUnitaryAction ν ell k v 0 = (firstDeckPhase ν ell k : ℂ) * v 0 ∧
    ASDAdjoint.deckUnitaryAction ν ell k v 1 = (firstDeckPhase ν ell k : ℂ)⁻¹ * v 1 := by
  have hM : (CompatibleCover.deckGauge ell (ASDAdjoint.deckCircle ν k) :
      KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) =
      !![(firstDeckPhase ν ell k : ℂ), 0; 0, (firstDeckPhase ν ell k : ℂ)⁻¹] :=
    CompatibleCover.circleDiagonal_coe _
  constructor <;> simp [ASDAdjoint.deckUnitaryAction, hM, Fin.sum_univ_two]

private theorem deckActionFirstFrameVector (ν ell : ℕ) (k : ℤ) :
    ASDAdjoint.deckUnitaryAction ν ell k firstFrameVector =
      (firstDeckPhase ν ell k : ℂ) • firstFrameVector := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change ASDAdjoint.deckUnitaryAction ν ell k firstFrameVector 0 =
      (firstDeckPhase ν ell k : ℂ) * firstFrameVector 0
    exact (deckActionCoordinates ν ell k firstFrameVector).1
  · change ASDAdjoint.deckUnitaryAction ν ell k firstFrameVector 1 =
      (firstDeckPhase ν ell k : ℂ) * firstFrameVector 1
    rw [(deckActionCoordinates ν ell k firstFrameVector).2]
    simp [firstFrameVector]

private theorem cartanReadPreservedByActualDeck
    {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} {ν : ℕ} {omega : ℝ}
    {E : FramedSU2Bundle.{u} d G} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (k : ℤ) (T : AdModel) : modelCartanRead (C.isotropy k T) = modelCartanRead T := by
  have hPhase : (firstDeckPhase ν C.ell k : ℂ) * (firstDeckPhase ν C.ell (-k) : ℂ) = 1 := by
    rw [← Circle.coe_mul, firstDeckPhase_neg, mul_inv_cancel, Circle.coe_one]
  rw [modelCartanRead_apply, modelCartanRead_apply, C.isotropy_actual,
    (deckActionCoordinates ν C.ell k _).1, deckActionFirstFrameVector, map_smul]
  change ((firstDeckPhase ν C.ell k : ℂ) *
    ((firstDeckPhase ν C.ell (-k) : ℂ) * (ASDAdjoint.AdjointFiber.toEnd _ T firstFrameVector 0))).im = _
  rw [← mul_assoc, hPhase, one_mul]

/-- Pair evaluations in the given model basis recover the normed alternating two-form. -/
private theorem smoothFromModelPairEvaluations (U : Set V) (f : V → AltTwo)
    (h : ∀ v w : V, ContDiffOn ℝ ∞ (fun z => f z ![v,w]) U) : ContDiffOn ℝ ∞ f U := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let L : AltTwo →L[ℝ] (Fin 4 × Fin 4 → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousAlternatingMap.apply ℝ V ℝ ![e i.1,e i.2]
  have hInjective : Function.Injective L := by
    intro K₁ K₂ hK
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply e.ext_alternating
    intro i _
    have hPair : K₁ ![e (i 0),e (i 1)] = K₂ ![e (i 0),e (i 1)] := congrFun hK (i 0,i 1)
    have hArgs : ![e (i 0),e (i 1)] = fun j => e (i j) := by
      funext j
      fin_cases j <;> rfl
    rw [hArgs] at hPair
    exact hPair
  let R : (Fin 4 × Fin 4 → ℝ) →L[ℝ] AltTwo := L.toLinearMap.leftInverse.toContinuousLinearMap
  have hRecover (v : AltTwo) : R (L v) = v :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hInjective) v
  have hPairs : ContDiffOn ℝ ∞ (fun z => L (f z)) U := by
    apply contDiffOn_pi.mpr
    intro i
    exact h (e i.1) (e i.2)
  refine (R.contDiff.comp_contDiffOn hPairs).congr ?_
  intro z _
  exact (hRecover (f z)).symm

private def scalarTwoFormOfCover (θ : V [×2]→L[ℝ] AdModel)
    (hθ : ∀ v, θ ![v,v] = 0) : AltTwo where
  toContinuousMultilinearMap := modelCartanRead.compContinuousMultilinearMap θ
  map_eq_zero_of_eq' := by
    intro w i j heq hne
    have h01 : w 0 = w 1 := by
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact heq
      · exact heq.symm
      · exact (hne rfl).elim
    have hw : w = ![w 0,w 0] := by
      funext l
      fin_cases l
      · rfl
      · exact h01.symm
    change modelCartanRead (θ w) = 0
    rw [hw, hθ, map_zero]

private theorem scalarCoverForm_smooth (U : Set V) (θ : V → (V [×2]→L[ℝ] AdModel))
    (hθ : ContDiffOn ℝ ∞ θ U) (hAlt : ∀ x v, θ x ![v,v] = 0) :
    ContDiffOn ℝ ∞ (fun x => scalarTwoFormOfCover (θ x) (hAlt x)) U := by
  apply smoothFromModelPairEvaluations
  intro v w
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V) AdModel ![v,w]
  have hEval : ContDiffOn ℝ ∞ (ev ∘ θ) U := ev.contDiff.comp_contDiffOn hθ
  change ContDiffOn ℝ ∞ (modelCartanRead ∘ (ev ∘ θ)) U
  exact modelCartanRead.contDiff.comp_contDiffOn hEval

/-- The first-coordinate read recovers the same scalar coefficient when the actual frame
identifies the original projection with the span of its first vector. -/
private theorem firstFrameReadOnCartan
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (e : W ≃ₗᵢ[ℂ] SU2Model) (P : W →L[ℂ] W) (r : ℝ)
    (hP : e (P (e.symm firstFrameVector)) 0 = 1) :
    (e (((r : ℂ) • (Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ W))) (e.symm firstFrameVector)) 0).im = r := by
  have hV : e (e.symm firstFrameVector) 0 = 1 := by
    rw [e.apply_symm_apply]
    simp [firstFrameVector]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    map_smul, map_sub]
  change ((r : ℂ) * (Complex.I * ((2 : ℂ) * (e (P (e.symm firstFrameVector)) 0) -
    (e (e.symm firstFrameVector) 0)))).im = r
  rw [hP, hV]
  norm_num [Complex.mul_im]

set_option linter.style.haveILetI false in
theorem the_same_corrected_cartan_scalar_has_its_actual_normal_cover_lift :
    ExpectedOriginalCorrectedCartanScalarHasItsActualNormalCoverLift.{u} := by
  intro K disk ν omega S
  dsimp only
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro hGeom N _ hN P a0 A Fref B b hA hFref hB hZero hProj hScalar s
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  have hMap : ContinuousOn (ASDGeometry.uniformizingMap G ν C.chart) U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hz => hz)
  refine ⟨hMap.isOpen_inter_preimage C.uniformizing_open N.isOpen, ?_⟩
  have hCompare :=
    (OriginalAdjointCorrectionKeepsItsActualFlatTailCurvature.the_original_adjoint_correction_keeps_its_actual_flat_tail_curvature
      S a0 A Fref B hA hFref hB).1
  have hAgree (q : ASDGeometry.Complement G) (hq : q.val ∈ N) : B q = Fref q := by
    apply hCompare q
    let Z : Set (ASDGeometry.Complement G) := {p | p.val ∈ N}
    have hZ : IsOpen Z := N.isOpen.preimage continuous_subtype_val
    have hqZ : q ∈ Z := hq
    filter_upwards [hZ.mem_nhds hqZ] with p hp
    exact hZero p hp
  obtain ⟨Γ,gc,hΓ,hMetric,_⟩ :=
    OriginalASDDataToCoulombQuotient.same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
  obtain ⟨θ,hθ,hθAlt,hθRead⟩ :=
    original_curvature_has_smooth_cover_lift E J g gc S.reference S.nativeAdjoint Fref hFref C Γ hΓ hMetric
  let T : ASDAdjoint.CovariantTensor E 2 := fun q => (Fref q).toContinuousMultilinearMap
  obtain ⟨ψ,hψ,hψRead,hψDeck⟩ :=
    smooth_native_cover_read_is_actual_deck_equivariant E C 2 T θ hθ hθRead
  let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  have hReadEq : Set.EqOn θ ψ O := by
    intro x hx
    apply ContinuousMultilinearMap.ext
    intro v
    exact (hθRead ⟨x,hx⟩ v).trans (hψRead ⟨x,hx⟩ v).symm
  have hLiftEq : Set.EqOn θ ψ U := fun x hx =>
    hReadEq.of_subset_closure hθ.continuousOn hψ.continuousOn (fun _ hz => hz.1)
      (actual_off_axis_source_dense_in_uniformizing_source C.chart) hx
  let f : V → AltTwo := fun x => scalarTwoFormOfCover (θ x) (hθAlt x)
  refine ⟨f, scalarCoverForm_smooth U θ hθ hθAlt, ?_, ?_⟩
  · intro z hz v
    let q := ASDAdjoint.coverPoint ν C.chart z
    let w : Fin 2 → TangentSpace (𝓡 4) q := fun i => ASDAdjoint.coverTangent ν C.chart z (v i)
    let e := C.unitaryFrame z
    let eBack := e.symm firstFrameVector
    have hP0 : e (P q eBack) 0 = 1 := by
      rw [hProj q hz eBack, hGeom.atlasReduction.2 s z (hN hz) eBack]
      change (if (0 : Fin 2) = 0 then e eBack 0 else 0) = 1
      rw [ite_eq_left rfl]
      change e (e.symm firstFrameVector) 0 = 1
      rw [e.apply_symm_apply]
      simp [firstFrameVector]
    change modelCartanRead (θ z.val v) = b q w
    rw [hθRead z v, modelCartanRead_apply]
    change (ASDAdjoint.AdjointFiber.toEnd _ (C.fiberIsometry z (Fref q w)) firstFrameVector 0).im = b q w
    rw [← hAgree q hz, C.frame_conjugation]
    change (e (ASDAdjoint.AdjointFiber.toEnd _ (B q w) eBack) 0).im = b q w
    rw [hScalar q w]
    exact firstFrameReadOnCartan e (P q) (b q w) hP0
  · intro k z hz v
    let z' := ASDAdjoint.deckCoordinates ν k z
    let v' := fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)
    change modelCartanRead (θ z' v') = modelCartanRead (θ z v)
    have hz' : z' ∈ U := C.deck_source k z hz
    rw [hLiftEq hz', hLiftEq hz]
    change modelCartanRead (ψ (ASDAdjoint.deckCoordinates ν k z)
      (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i))) = modelCartanRead (ψ z v)
    rw [hψDeck k z hz v]
    exact cartanReadPreservedByActualDeck C k (ψ z v)

end KnotHolonomy.ProofExecution20261113.OriginalCorrectedCartanScalarHasItsActualNormalCoverLift
