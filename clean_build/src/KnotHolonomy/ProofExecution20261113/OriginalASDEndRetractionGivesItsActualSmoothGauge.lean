import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

open KnotHolonomy.FullContracts20261013.ASDSectors

open Bundle Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold
namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
universe u

private def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := ASDGeometry.Complement G;
  let E := S.bundle;
  let H := S.endGeometry;
  let V := SU2Model;
  let X := ASDWeightedGauge.EndModel;
  let Y := ASDWeightedGauge.EndFiber E;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q;
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q;
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q;
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q;
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q;
  letI : ∀ q : M, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q;
  let op := ASDAdjoint.FrobeniusEnd.toEnd V;
  let ofOp := (ASDAdjoint.FrobeniusEnd.operatorEquiv V).symm;
  let I : X := ofOp (ContinuousLinearMap.id ℂ V);
  let adj := fun a : X => ofOp (op a).adjoint;
  let trace := ASDAdjoint.FrobeniusEnd.trace V;
  let skew := fun a : X => (1/2 : ℝ) • (a - adj a);
  let removeTrace := fun a : X => a - (((trace a) / 2 : ℂ) • I);
  let conj := fun (U : V ≃ₗᵢ[ℂ] V) (a : X) =>
    ofOp (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((op a).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap));
  let frame := fun (a : M) => trivializationAt X Y a;
  let read := fun (a q : M) (hq : q ∈ (frame a).baseSet) => (frame a).continuousLinearEquivAt ℝ q hq;
  ∃ (P : X →L[ℝ] X) (R : X → X) (proj : ∀ q, Y q → Y q) (ret : ∀ q, Y q → Y q),
    (∀ a, P a = ((trace a).re / 2) • I + removeTrace (skew a)) ∧
    (∀ a, R a = (‖P a‖)⁻¹ • P a) ∧
    ContDiffOn ℝ ∞ R {a : X | P a ≠ 0} ∧
    (∀ (U : V ≃ₗᵢ[ℂ] V) (a : X), P (conj U a) = conj U (P a) ∧ R (conj U a) = conj U (R a)) ∧
    (∀ (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q),
      read a q h (proj q t) = P (read a q h t) ∧
      read a q h (ret q t) = R (read a q h t)) ∧
    ∀ (T : ∀ q, Y q), ASDWeightedGauge.SmoothEndSection E H T →
      (∀ q, proj q (T q) ≠ 0) →
      ∃ u : ASDConfiguration.SmoothGauge E,
        (∀ q, (u.map q).toContinuousLinearMap =
          ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (ret q (T q))) ∧
        (∀ q, (u.map q).symm.toContinuousLinearMap =
          (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q) (ret q (T q))).adjoint) ∧
        ((∀ s : Completion.Surface disk,
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          ∃ f : Model 4 → X, ContDiffOn ℝ ∞ f U ∧
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : V),
              op (f z.val) v = C.unitaryFrame z
                (ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber (ASDAdjoint.coverPoint ν C.chart z))
                  (T (ASDAdjoint.coverPoint ν C.chart z)) ((C.unitaryFrame z).symm v))) ∧
            (∀ z ∈ U, P (f z) ≠ 0) ∧
            (∀ (k : ℤ) (z : Model 4), z ∈ U → ∀ v : V,
              op (f (ASDAdjoint.deckCoordinates ν k z)) v =
                ASDAdjoint.deckUnitaryAction ν C.ell k
                  (op (f z) (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v)))) →
          ASDWeightedGauge.OrbifoldSmoothGauge E S.atlas u)

open scoped Matrix ComplexConjugate

open private project retract project_formula retract_smooth retract_on_nonzero OriginalSU2
  determinantPair adjointEnd adjointReal op_ofOp op_adjoint
  conjugation conjugation_value conjugation_real_smul conj_identity conj_trace conjugation_mul
  matrix matrix_adjoint operatorMatrix operatorMatrix_comp inner_trace trace_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction

open private originalDeckUnitaryAction_hasLiteralEquivalence from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

private abbrev ModelEnd := ASDWeightedGauge.EndModel
private abbrev modelOp := ASDAdjoint.FrobeniusEnd.toEnd SU2Model
private abbrev modelEquiv := ASDAdjoint.FrobeniusEnd.operatorEquiv SU2Model

private theorem adjoint_in_unitary_frame {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (e : W ≃ₗᵢ[ℂ] SU2Model)
    (A : W →L[ℂ] W) :
    e.conjStarAlgEquiv A.adjoint = (e.conjStarAlgEquiv A).adjoint := by
  simpa only [ContinuousLinearMap.star_eq_adjoint] using map_star e.conjStarAlgEquiv A

private theorem model_adjoint_commutes (U : SU2Model ≃ₗᵢ[ℂ] SU2Model) (a : ModelEnd) :
    adjointEnd (conjugation U.toContinuousLinearEquiv a) =
      conjugation U.toContinuousLinearEquiv (adjointEnd a) := by
  apply modelEquiv.injective
  change modelOp _ = modelOp _
  simp only [op_adjoint,conjugation_value,op_ofOp]
  exact (adjoint_in_unitary_frame U (modelOp a)).symm

private theorem model_norm_commutes (U : SU2Model ≃ₗᵢ[ℂ] SU2Model) (a : ModelEnd) :
    ‖conjugation U.toContinuousLinearEquiv a‖ = ‖a‖ := by
  let L := U.toContinuousLinearEquiv
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_trace, inner_trace]
  have h : ((matrix (conjugation L a))ᴴ * matrix (conjugation L a)) =
      matrix (conjugation L (modelEquiv.symm ((modelOp a).adjoint.comp (modelOp a)))) := by
    rw [← matrix_adjoint, model_adjoint_commutes U]
    change operatorMatrix _ * operatorMatrix _ = operatorMatrix _
    rw [← operatorMatrix_comp]
    exact congrArg operatorMatrix (conjugation_mul L (modelOp a).adjoint (modelOp a))
  rw [h, ← trace_matrix, conj_trace, trace_matrix]
  change ((1/2 : ℂ) * Matrix.trace (operatorMatrix ((modelOp a).adjoint.comp (modelOp a)))).re =
    ((1/2 : ℂ) * Matrix.trace ((operatorMatrix (modelOp a))ᴴ * operatorMatrix (modelOp a))).re
  rw [operatorMatrix_comp,show operatorMatrix (modelOp a).adjoint =
    (operatorMatrix (modelOp a))ᴴ from matrix_adjoint a]

private theorem model_retraction_commutes (U : SU2Model ≃ₗᵢ[ℂ] SU2Model) (a : ModelEnd) :
    project (conjugation U.toContinuousLinearEquiv a) =
      conjugation U.toContinuousLinearEquiv (project a) ∧
    retract (conjugation U.toContinuousLinearEquiv a) =
      conjugation U.toContinuousLinearEquiv (retract a) := by
  have hp : project (conjugation U.toContinuousLinearEquiv a) =
      conjugation U.toContinuousLinearEquiv (project a) := by
    simp only [project_formula, conj_trace, model_adjoint_commutes U, map_add, map_sub,
      map_smul, conjugation_real_smul, conj_identity]
  refine ⟨hp, ?_⟩
  simp only [retract, hp, model_norm_commutes U, conjugation_real_smul]

private theorem compare_unitary_frames {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] (e f : W ≃ₗᵢ[ℂ] SU2Model)
    (A : W →L[ℂ] W) (a b : ModelEnd)
    (ha : modelOp a = e.conjStarAlgEquiv A) (hb : modelOp b = f.conjStarAlgEquiv A) :
    b = conjugation (e.symm.trans f).toContinuousLinearEquiv a := by
  apply modelEquiv.injective
  change modelOp b = modelOp (conjugation (e.symm.trans f).toContinuousLinearEquiv a)
  rw [hb,conjugation_value]
  change f.conjStarAlgEquiv A = modelEquiv (modelEquiv.symm
    ((e.symm.trans f).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((modelOp a).comp (e.symm.trans f).symm.toContinuousLinearEquiv.toContinuousLinearMap)))
  rw [modelEquiv.apply_symm_apply,ha]
  apply ContinuousLinearMap.ext
  intro v
  change f (A (f.symm v)) =
    f (e.symm (e (A (e.symm (e (f.symm v))))))
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]

private def isometry_of_inner {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (e : W ≃L[ℂ] W)
    (h : ∀ v w : W, inner ℂ (e v) (e w) = inner ℂ v w) :
    W ≃ₗᵢ[ℂ] W where
  toLinearEquiv := e.toLinearEquiv
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖e v‖ ^ 2 = ‖v‖ ^ 2
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re (h v v)

private theorem inner_preserving_has_adjoint_inverse {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (A : W →L[ℂ] W)
    (h : ∀ v w : W, inner ℂ (A v) (A w) = inner ℂ v w) :
    Function.LeftInverse A.adjoint A ∧ Function.RightInverse A.adjoint A := by
  have hLeft (v : W) : A.adjoint (A v) = v := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,h]
  have hSurj : Function.Surjective A :=
    LinearMap.surjective_of_injective (f := A.toLinearMap)
      (Function.LeftInverse.injective hLeft)
  refine ⟨hLeft,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := hSurj v
  rw [hLeft]

private theorem alternating_pair_in_unitary_frame {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (e : W ≃ₗᵢ[ℂ] SU2Model)
    (D : W [⋀^Fin 2]→ₗ[ℂ] ℂ) :
    ∃ c : ℂ, ∀ v w : W, D ![v,w] = c * determinantPair (e v) (e w) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let B := b.map e.symm.toLinearEquiv
  refine ⟨D B,fun v w => ?_⟩
  conv_lhs => rw [D.eq_smul_basis_det B]
  change (D B) * B.det ![v,w] = _
  rw [Module.Basis.det_map]
  have hArgs : (e.symm.toLinearEquiv.symm ∘ ![v,w]) = ![e v,e w] := by
    funext i
    fin_cases i <;> rfl
  rw [hArgs,Module.Basis.det_apply,Matrix.det_fin_two]
  change (D B) * (e v 0 * e w 1 - e w 0 * e v 1) = _
  simp only [determinantPair,mul_comm (e w 0) (e v 1)]

private theorem deck_action_has_unitary_frame (ν ell : ℕ) (k : ℤ) :
    ∃ e : SU2Model ≃ₗᵢ[ℂ] SU2Model,
      (∀ v, e v = ASDAdjoint.deckUnitaryAction ν ell k v) ∧
      (∀ v, e.symm v = ASDAdjoint.deckUnitaryAction ν ell (-k) v) := by
  obtain ⟨e,he,heInv⟩ := originalDeckUnitaryAction_hasLiteralEquivalence ν ell k
  let U := KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.deckGauge
    ell (ASDAdjoint.deckCircle ν k)
  let A : Matrix (Fin 2) (Fin 2) ℂ := U
  let L := A.toEuclideanLin
  have hA : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property.1
  have hAct (v : SU2Model) : e v = L v := he v
  have hAdj (v : SU2Model) : L.adjoint (L v) = v := by
    change A.toEuclideanLin.adjoint (A.toEuclideanLin v) = v
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (Aᴴ *ᵥ (A *ᵥ (fun i => v i))) = v
    rw [Matrix.mulVec_mulVec,hA,Matrix.one_mulVec]
  have hInner (v w : SU2Model) : inner ℂ (e v) (e w) = inner ℂ v w := by
    rw [hAct v,hAct w,← LinearMap.adjoint_inner_right,hAdj]
  exact ⟨isometry_of_inner e hInner,he,heInv⟩

set_option linter.style.haveILetI false in
theorem the_same_end_frobenius_retraction_descends_to_the_original_smooth_gauge :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G M E H V X Y
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  letI : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  letI : ∀ q : M, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  letI : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  letI : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  intro op ofOp I adj trace skew removeTrace modelConj frame read
  have self (q : M) : q ∈ (frame q).baseSet := mem_baseSet_trivializationAt X Y q
  let nativeOp (q : M) := ASDAdjoint.FrobeniusEnd.toEnd (E.Fiber q)
  have readOp (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q) :
      op (read a q h t) = (H.unitaryFrame a q h).conjStarAlgEquiv (nativeOp q t) :=
    H.frame_conjugation a q h t
  have chartValue (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q) :
      (frame a ⟨q,t⟩).2 = read a q h t := by
    rw [← (frame a).continuousLinearMapAt_apply_of_mem ℝ h]
    exact (congrFun ((frame a).coe_continuousLinearEquivAt_eq (R := ℝ) h) t).symm
  let descend (F : X → X) (q : M) (t : Y q) : Y q :=
    (read q q (self q)).symm (F (read q q (self q) t))
  have at_self (F : X → X) (q : M) (t : Y q) :
      read q q (self q) (descend F q t) = F (read q q (self q) t) :=
    (read q q (self q)).apply_symm_apply _
  have frameChange (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q) :
      read a q h t =
        conjugation ((H.unitaryFrame q q (self q)).symm.trans (H.unitaryFrame a q h)).toContinuousLinearEquiv
          (read q q (self q) t) :=
    compare_unitary_frames (H.unitaryFrame q q (self q)) (H.unitaryFrame a q h)
      (nativeOp q t) _ _ (readOp q q (self q) t) (readOp a q h t)
  have descend_commutes (F : X → X)
      (hF : ∀ (U : V ≃ₗᵢ[ℂ] V) (t : X),
        F (conjugation U.toContinuousLinearEquiv t) = conjugation U.toContinuousLinearEquiv (F t))
      (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q) :
      read a q h (descend F q t) = F (read a q h t) := by
    rw [frameChange a q h (descend F q t),frameChange a q h t,at_self,hF]
  let proj := descend project
  let ret := descend retract
  have readProj (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q) :
      read a q h (proj q t) = project (read a q h t) :=
    descend_commutes project (fun U t => (model_retraction_commutes U t).1) a q h t
  have readRet (a q : M) (h : q ∈ (frame a).baseSet) (t : Y q) :
      read a q h (ret q t) = retract (read a q h t) :=
    descend_commutes retract (fun U t => (model_retraction_commutes U t).2) a q h t
  refine ⟨project,retract,proj,ret,project_formula,fun _ => rfl,retract_smooth,
    model_retraction_commutes,fun a q h t => ⟨readProj a q h t,readRet a q h t⟩,?_⟩
  intro T hT hNonzero
  let D : Set X := {x | project x ≠ 0}
  have hD : IsOpen D := isOpen_ne_fun project.continuous continuous_const
  have chart_nonzero (a q : M) (h : q ∈ (frame a).baseSet) :
      project (read a q h (T q)) ≠ 0 := by
    intro hz
    apply hNonzero q
    apply (read a q h).injective
    rw [readProj,hz,map_zero]
  let R : ASDWeightedGauge.EndSection E := fun q => ret q (T q)
  let forward (q : M) : E.Fiber q →L[ℂ] E.Fiber q := nativeOp q (R q)
  let Rinv : ASDWeightedGauge.EndSection E := fun q =>
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).symm (forward q).adjoint
  have inverse_val (q : M) : nativeOp q (Rinv q) = (forward q).adjoint :=
    (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).apply_symm_apply _
  have readInv (a q : M) (h : q ∈ (frame a).baseSet) :
      read a q h (Rinv q) = adjointEnd (retract (read a q h (T q))) := by
    apply modelEquiv.injective
    change op (read a q h (Rinv q)) = op (adjointEnd (retract (read a q h (T q))))
    calc
      _ = (H.unitaryFrame a q h).conjStarAlgEquiv (forward q).adjoint := by
        rw [readOp,inverse_val]
      _ = (op (read a q h (R q))).adjoint := by
        rw [readOp,adjoint_in_unitary_frame]
      _ = _ := by
        rw [show R q = ret q (T q) from rfl,readRet]
        exact (op_adjoint _).symm
  have smooth_from_reads (U : ASDWeightedGauge.EndSection E) (F : X → X)
      (hF : ContDiffOn ℝ ∞ F D)
      (hRead : ∀ a q (h : q ∈ (frame a).baseSet),
        read a q h (U q) = F (read a q h (T q))) :
      ASDWeightedGauge.SmoothEndSection E H U := by
    intro q
    let e := frame q
    let t (x : M) : X := (e ⟨x,T x⟩).2
    have hq : q ∈ e.baseSet := self q
    have ht : ContMDiffAt (𝓡 4) 𝓘(ℝ,X) ∞ t q :=
      (e.contMDiffAt_section_iff hq).mp (hT q)
    have hqD : t q ∈ D := by
      change project ((frame q ⟨q,T q⟩).2) ≠ 0
      rw [chartValue q q hq]
      exact chart_nonzero q q hq
    have hAt := (hF.contDiffAt (hD.mem_nhds hqD)).comp_contMDiffAt ht
    apply (e.contMDiffAt_section_iff hq).mpr
    apply hAt.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hq] with x hx
    change (frame q ⟨x,U x⟩).2 = F ((frame q ⟨x,T x⟩).2)
    rw [chartValue q x hx,chartValue q x hx,hRead q x hx]
  have hR : ASDWeightedGauge.SmoothEndSection E H R :=
    smooth_from_reads R retract retract_smooth (fun a q h => readRet a q h (T q))
  have hAdjoint : ContDiff ℝ ∞ (adjointEnd : X → X) :=
    adjointReal.toContinuousLinearMap.contDiff
  have hI : ASDWeightedGauge.SmoothEndSection E H Rinv :=
    smooth_from_reads Rinv (adjointEnd ∘ retract) (hAdjoint.comp_contDiffOn retract_smooth) readInv
  let selected (q : M) := H.unitaryFrame q q (self q)
  let selectedRead (q : M) := read q q (self q) (T q)
  have hModel (q : M) : OriginalSU2 (retract (selectedRead q)) :=
    retract_on_nonzero _ (chart_nonzero q q (self q))
  have hForward (q : M) (v : E.Fiber q) :
      selected q (forward q v) = op (retract (selectedRead q)) (selected q v) := by
    have h := readOp q q (self q) (R q)
    change op (read q q (self q) (ret q (T q))) = _ at h
    rw [readRet] at h
    have ht := congrArg (fun A : V →L[ℂ] V => A (selected q v)) h
    change op (retract (selectedRead q)) (selected q v) =
      selected q (forward q ((selected q).symm (selected q v))) at ht
    rw [LinearIsometryEquiv.symm_apply_apply] at ht
    exact ht.symm
  have hHermitian (q : M) (v w : E.Fiber q) :
      inner ℂ (forward q v) (forward q w) = inner ℂ v w := by
    calc
      _ = inner ℂ (selected q (forward q v)) (selected q (forward q w)) :=
        ((selected q).inner_map_map _ _).symm
      _ = inner ℂ (selected q v) (selected q w) := by
        rw [hForward,hForward]
        exact (hModel q).1 _ _
      _ = _ := (selected q).inner_map_map _ _
  have hDeterminant (q : M) (v w : E.Fiber q) :
      E.Determinant q (forward q v) (forward q w) = E.Determinant q v w := by
    let Dq := (E.bundle.determinant q.val).toAlternatingMap
    obtain ⟨c,hc⟩ := alternating_pair_in_unitary_frame (selected q) Dq
    change Dq ![forward q v,forward q w] = Dq ![v,w]
    calc
      _ = c * determinantPair (selected q (forward q v)) (selected q (forward q w)) :=
        hc (forward q v) (forward q w)
      _ = c * determinantPair (selected q v) (selected q w) := by
        rw [hForward,hForward]
        exact congrArg (fun y => c * y) ((hModel q).2 (selected q v) (selected q w))
      _ = _ := (hc v w).symm
  let map (q : M) : E.Fiber q ≃L[ℂ] E.Fiber q :=
    ContinuousLinearEquiv.equivOfInverse (forward q) (forward q).adjoint
      (inner_preserving_has_adjoint_inverse (forward q) (hHermitian q)).1
      (inner_preserving_has_adjoint_inverse (forward q) (hHermitian q)).2
  let HomModel := V →L[ℝ] V
  let Hom := fun q : M => E.Fiber q →L[ℝ] E.Fiber q
  have hForwardHom : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,HomModel)) ∞
      (fun q : M => (⟨q,(forward q).restrictScalars ℝ⟩ : TotalSpace HomModel Hom)) :=
    H.inclusion_smooth.comp hR
  have hInverseHom : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,HomModel)) ∞
      (fun q : M => (⟨q,(nativeOp q (Rinv q)).restrictScalars ℝ⟩ : TotalSpace HomModel Hom)) :=
    H.inclusion_smooth.comp hI
  have hAdjointHom : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,HomModel)) ∞
      (fun q : M => (⟨q,(forward q).adjoint.restrictScalars ℝ⟩ : TotalSpace HomModel Hom)) := by
    apply hInverseHom.congr
    intro q
    exact congrArg (fun L : E.Fiber q →L[ℂ] E.Fiber q =>
      (⟨q,L.restrictScalars ℝ⟩ : TotalSpace HomModel Hom)) (inverse_val q).symm
  have hp : ContMDiff ((𝓡 4).prod 𝓘(ℝ,V)) (𝓡 4) ∞ (π V E.Fiber) :=
    Bundle.contMDiff_proj E.Fiber
  let u : ASDConfiguration.SmoothGauge E :=
    { map := map
      hermitian := hHermitian
      determinant := hDeterminant
      smooth := (hForwardHom.comp hp).clm_bundle_apply contMDiff_id
      inverse_smooth := (hAdjointHom.comp hp).clm_bundle_apply contMDiff_id }
  refine ⟨u,fun _ => rfl,fun _ => rfl,?_⟩
  intro hOrb s
  let C := S.atlas.charts s
  obtain ⟨f,hf,hfRead,hfPos,hfDeck⟩ := hOrb s
  refine ⟨fun z => op (retract (f z)),?_,?_,?_,?_⟩
  · let L : X →L[ℝ] (V →L[ℂ] V) :=
      modelEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hOp : ContDiff ℝ ∞ (fun a : X => op a) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X) (F := V →L[ℂ] V) L
    exact hOp.comp_contDiffOn (retract_smooth.comp hf hfPos)
  · intro z v
    let q := ASDAdjoint.coverPoint ν C.chart z
    let e := C.unitaryFrame z
    let m := (selected q).symm.trans e
    have hF : op (f z.val) = e.conjStarAlgEquiv (nativeOp q (T q)) :=
      ContinuousLinearMap.ext (hfRead z)
    have hChange : f z.val = conjugation m.toContinuousLinearEquiv (selectedRead q) :=
      compare_unitary_frames (selected q) e (nativeOp q (T q)) _ _
        (readOp q q (self q) (T q)) hF
    let t : X := ofOp (e.conjStarAlgEquiv (forward q))
    have hTframe : op t = e.conjStarAlgEquiv (forward q) := op_ofOp _
    have hTchange : t = conjugation m.toContinuousLinearEquiv (retract (selectedRead q)) := by
      have h := compare_unitary_frames (selected q) e (forward q)
        (read q q (self q) (R q)) t (readOp q q (self q) (R q)) hTframe
      rw [show R q = ret q (T q) from rfl,readRet] at h
      exact h
    have heq : retract (f z.val) = t := by
      rw [hChange,(model_retraction_commutes m _).2,← hTchange]
    change op (retract (f z.val)) v = e (forward q (e.symm v))
    exact congrArg (fun L : V →L[ℂ] V => L v) ((congrArg op heq).trans hTframe)
  · intro z hz v w
    have hu := retract_on_nonzero (f z) (hfPos z hz)
    exact ⟨hu.1 v w,hu.2 v w⟩
  · intro k z hz v
    obtain ⟨e,he,heInv⟩ := deck_action_has_unitary_frame ν C.ell k
    have hConj : f (ASDAdjoint.deckCoordinates ν k z) =
        conjugation e.toContinuousLinearEquiv (f z) := by
      apply modelEquiv.injective
      change modelOp _ = modelOp _
      apply ContinuousLinearMap.ext
      intro w
      change op (f (ASDAdjoint.deckCoordinates ν k z)) w =
        e (op (f z) (e.symm w))
      rw [he,heInv]
      exact hfDeck k z hz w
    change op (retract (f (ASDAdjoint.deckCoordinates ν k z))) v = _
    rw [hConj,(model_retraction_commutes e _).2]
    change e (op (retract (f z)) (e.symm v)) = _
    rw [he,heInv]

end KnotHolonomy.ProofExecution20261113.OriginalASDEndRetractionGivesItsActualSmoothGauge
